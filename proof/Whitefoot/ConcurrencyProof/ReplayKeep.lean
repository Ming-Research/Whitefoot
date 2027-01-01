module

public import Whitefoot.ConcurrencyProof.ReplayRows
public import Whitefoot.ConcurrencyProof.ReplayEdits
public import Whitefoot.ConcurrencyProof.ReplayCleanup
public import Whitefoot.OwnProofs.RowNext
public import Whitefoot.OwnProofs.WalkOrder

/-! # The storage relation inside one paired step (#1615)

A row's step edits the two stores many times: the row's own accesses, then
the writes, the activation or the object its control makes. `Paired` is the
storage relation of the replay (`ReplayStorage`) between two stores inside
such a step, where `L` lists the accesses the child has made since the step
began. Each edit keeps it:

* `Paired.put`: the same value written at a place of the child's and at the
  place it stands for on the starter's stack (`MemberSite.onStack`);
* `Paired.look`: an access that changes nothing;
* `Paired.fresh`: roots both sides give the same contents, new to the step.

`Stage` pairs the two machines inside the step: it adds the events the child
has appended, and that the objects of the child's subtree have the same
record and walk on both sides. `Stage.start` opens a stage from
`ReplayStorage` and `Stage.close` gives `ReplayStorage` back at its end.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's replay.
-/

@[expose] public section


namespace Kernel
namespace ReplayKeep

open ReplayEdits ReplayRows
open StorePut (agrees_symm agrees_trans agreesPut apartAgrees)

variable {P : Type} {b : MemberSite P} {z : StrandId}

/-! ## The place a child's access stands for -/

/-- The site's dataflow condition on a place of the child's
(`CellPart.copyAccess`), at every part of the cells, where a place under a
copy is under the copy of a part in `uses`. -/
def OnSite (b : MemberSite P) (uses : CellPart → Prop) (z : StrandId) (p : Place) : Prop :=
  (∀ x : CellPart, x.In b.cells → x.copyAccess b.starter.reach z p = true) ∧
    ∀ i, i < b.cells.length → p.root = (copyPlace (z, 0) i).root →
      ∃ x, uses x ∧ x.index = i ∧ (x.copy (z, 0)).covers p = true

variable {uses : CellPart → Prop}

theorem OnSite.apart {p : Place} (site : OnSite b uses z p) {x : CellPart} (mem : x.In b.cells) :
    p.overlaps (b.starter.reached x.cell) = false := by
  have ok : (!p.overlaps (b.starter.reached x.cell) && _) = true := site.1 x mem
  have h := (Bool.and_eq_true_iff.mp ok).1
  simpa using h

theorem onStack_off (b : MemberSite P) (z : StrandId) {p : Place}
    (away : ∀ j, j < b.cells.length → p.root ≠ (copyPlace (z, 0) j).root) : b.onStack z p = p := by
  have none : ((List.range b.cells.length).zip b.cells).find?
      (fun (i, _) => p.root == (copyPlace (z, 0) i).root) = none := by
    rw [List.find?_eq_none]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := ReplayPlaces.mem_numbered.mp hx
    intro h
    exact away i hi (beq_iff_eq.mp h)
  unfold MemberSite.onStack
  rw [none]

/-- A place under the copy of a part, where the starter reaches what is under
the part's place under the target, stands for the same path below the target. -/
theorem onStack_part {x : CellPart} (mem : x.In b.cells) {rest : Path}
    (ok : x.copyAccess b.starter.reach z ⟨(x.copy (z, 0)).root, x.sub ++ rest⟩ = true) :
    b.onStack z ⟨(x.copy (z, 0)).root, x.sub ++ rest⟩ =
      ⟨(b.starter.reached x.cell).root, (b.starter.reached x.cell).path ++ rest⟩ := by
  have cover : (x.copy (z, 0)).covers ⟨(x.copy (z, 0)).root, x.sub ++ rest⟩ = true :=
    ov_covers_iff.mpr ⟨rfl, List.prefix_append _ _⟩
  have ok' : (!Place.overlaps _ _ && (!(x.copy (z, 0)).covers ⟨(x.copy (z, 0)).root, x.sub ++ rest⟩ ||
    _ == _)) = true := ok
  have h : (Place.mk x.cell.root (x.cell.path ++ (x.sub ++ rest).drop x.sub.length)).redirectBy
      b.starter.reach.redirect = ⟨(b.starter.reached x.cell).root,
        (b.starter.reached x.cell).path ++ (x.sub ++ rest).drop x.sub.length⟩ := by
    have h := (Bool.and_eq_true_iff.mp ok').2
    rw [cover, Bool.not_true, Bool.false_or, beq_iff_eq] at h
    exact h
  rw [List.drop_left] at h
  obtain ⟨cl, found, _, _, part⟩ := mem
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp found
  refine (ReplayPlaces.onStack_copy b z lt (x.sub ++ rest)).trans ?_
  rw [part.above]
  exact h

/-- A place of the child's is under the copy of a part, and stands for the
same path below the part's target, or stands for itself. -/
theorem placeCases (inside : ∀ x, uses x → x.In b.cells) {p : Place} (site : OnSite b uses z p) :
    (∃ x rest, uses x ∧ p = ⟨(x.copy (z, 0)).root, (x.copy (z, 0)).path ++ rest⟩ ∧
      b.onStack z p = ⟨(b.starter.reached x.cell).root, (b.starter.reached x.cell).path ++ rest⟩) ∨
    ((∀ j, j < b.cells.length → p.root ≠ (copyPlace (z, 0) j).root) ∧ b.onStack z p = p) := by
  by_cases h : ∃ i, i < b.cells.length ∧ p.root = (copyPlace (z, 0) i).root
  · obtain ⟨i, hi, root⟩ := h
    left
    obtain ⟨x, used, _, cover⟩ := site.2 i hi root
    obtain ⟨r, l⟩ := p
    obtain ⟨er, rest, path⟩ := ov_covers_iff.mp cover
    dsimp only at er path
    subst er path
    exact ⟨x, rest, used, rfl, onStack_part (inside x used) (site.1 x (inside x used))⟩
  · right
    have away : ∀ j, j < b.cells.length → p.root ≠ (copyPlace (z, 0) j).root :=
      fun j hj e => h ⟨j, hj, e⟩
    exact ⟨away, onStack_off b z away⟩

/-- Copies of two parts lie apart. -/
theorem copiesApart {x y : CellPart} (hx : x.In b.cells) (hy : y.In b.cells) (ne : x ≠ y) :
    (x.copy (z, 0)).overlaps (y.copy (z, 0)) = false := by
  cases h : (x.copy (z, 0)).overlaps (y.copy (z, 0)) with
  | false => rfl
  | true =>
    rcases Bool.or_eq_true_iff.mp h with over | over
    · exact absurd (Segments.copyPart_same hx hy over (ov_covers_refl _)) ne
    · exact absurd (Segments.copyPart_same hx hy (ov_covers_refl _) over) ne

/-- A root the child may write: no frozen value or word older than the
replay, and no state but that of an object of its subtree or in `holding`. -/
def Free (z : StrandId) (holding : List ObjId) (r : Root) : Prop :=
  ∀ o : ObjId, (r = .state o → z <+: o.1 ∨ o ∈ holding) ∧ (r = .frozen o ∨ r = .word o → z <+: o.1)

/-- A write other than a claim that is admitted reaches a free root. -/
theorem free_of_write {holding hs : List ObjId} {p : Place}
    (adm : ({ kind := .write, place := p } : Access).admitted hs = true)
    (sub : ∀ o ∈ hs, o ∈ holding) : Free z holding p.root := by
  intro o
  refine ⟨fun h => .inr (sub o ?_), fun h => ?_⟩
  · have adm' : (match p.root with
      | .binding _ _ => true
      | .state o => hs.contains o
      | .constant _ => false
      | .frozen _ => false
      | .word _ => false) = true := by
      revert adm
      cases hr : p.root <;> simp [Access.admitted, hr]
    rw [h] at adm'
    exact List.contains_iff_mem.mp adm'
  · rcases h with h | h <;> simp [Access.admitted, h] at adm

/-! ## Places apart -/

theorem overlaps_symm {x y : Place} (h : x.overlaps y = false) : y.overlaps x = false := by
  show (y.covers x || x.covers y) = false
  rw [Bool.or_comm]
  exact h

theorem overlaps_of_covers {x y : Place} (h : x.covers y = true) : x.overlaps y = true := by
  show (x.covers y || y.covers x) = true
  rw [h, Bool.true_or]

theorem covers_under (T : Place) (d : Path) : T.covers ⟨T.root, T.path ++ d⟩ = true :=
  ov_covers_iff.mpr ⟨rfl, List.prefix_append _ _⟩

/-- A write changes only the root it is under. -/
theorem put_root_other {s s' : Store} {x : Place} {h : Option Held} (put : s.put x h = some s')
    {r : Root} (ne : r ≠ x.root) : s'.root? r = s.root? r := by
  obtain ⟨w, eq, _⟩ := FrameStep.put_root put
  rw [eq]
  exact Store.root?_setRoot_other s w ne

theorem put_rootExists {s s' : Store} {x : Place} {h : Option Held} (put : s.put x h = some s')
    (r : Root) : s'.rootExists r = s.rootExists r :=
  rootExists_acts (FrameStep.put_acts put) r

/-! ## The relation between the stores -/

/-- The targets of the site's parts `uses`: apart from each other, each a
binding or the state of an object in `holding`. -/
structure Layout (b : MemberSite P) (uses : CellPart → Prop) (holding : List ObjId) : Prop where
  inside : ∀ x, uses x → x.In b.cells
  apart : ∀ x y, uses x → uses y → x ≠ y →
    (b.starter.reached x.cell).overlaps (b.starter.reached y.cell) = false
  roots : TargetRoots b uses holding

/-- What stays fixed over one step of the two runs. `entry` is the starter's
store at the child's turn and `began` the activations at the launch. `ahead`
holds of the child's later program accesses, those of this step among them,
`wrote` of its earlier program writes and `moved` of all its earlier writes.
`both` holds of the objects no side has recorded dead when the step begins,
`own` of those the starter has not. `uses` holds of the parts of the cells the
join may combine. -/
structure Setting where
  uses : CellPart → Prop
  entry : Store
  began : List ActId
  holding : List ObjId
  ahead : Access → Prop
  wrote : Access → Prop
  moved : Access → Prop
  both : ObjId → Prop
  own : ObjId → Prop

/-- The clauses of `ReplayStorage` between a store `s` of the child's and a
store `t` of the starter's inside one step, `L` the accesses the child has
made in it so far. -/
structure Paired (G : Setting) (b : MemberSite P) (z : StrandId) (L : List Access)
    (s t : Store) : Prop where
  copies : ∀ x, G.uses x → PlaceProjects t (b.starter.reached x.cell) s (x.copy (z, 0))
  ahead : ∀ x, G.ahead x → (∀ j, j < b.cells.length → x.place.root ≠ (copyPlace (z, 0) j).root) →
    ReplayCompared z G.holding G.both x.place.root → PlaceAgrees t s x.place
  untouched : ∀ p : Place, (∀ name, p.root ≠ .binding (z, 0) name) →
    (∀ x, G.uses x → p.overlaps (b.starter.reached x.cell) = false) →
    ReplayCompared z G.holding G.own p.root →
    (∀ x, G.moved x ∨ x ∈ L ∧ x.writes = true → x.place.overlaps p = false) →
    (∀ act name, p.root = .binding act name → (act ∈ G.began ↔ act ∈ s.acts)) →
    PlaceAgrees G.entry t p
  written : ∀ p : Place, (∀ name, p.root ≠ .binding (z, 0) name) →
    (∀ x, G.uses x → p.overlaps (b.starter.reached x.cell) = false) →
    ReplayCompared z G.holding G.both p.root →
    ∀ x, G.wrote x ∨ x ∈ L ∧ x.writes = true → x.place.covers p = true → PlaceAgrees s t p
  older : OlderRootsApart z G.holding s ∧ OlderRootsApart z G.holding t
  words : ∀ o : ObjId, ¬ z <+: o.1 → G.own o → t.root? (.word o) = G.entry.root? (.word o)
  observed : ∀ p : Place, OrdinaryRoot p.root → (∀ name, p.root ≠ .binding (z, 0) name) →
    (∀ x, G.uses x → (b.starter.reached x.cell).covers p = false) →
    ReplayCompared z G.holding (fun _ => True) p.root →
    (∀ x, G.moved x ∨ x ∈ L ∧ x.writes = true → x.place.covers p = false) →
    (∀ act name, p.root = .binding act name → (act ∈ G.began ↔ act ∈ s.acts)) →
    G.entry.observe p = t.observe p

variable {G : Setting} {L : List Access} {s t s' t' : Store}

theorem grown {x y : Access} {L : List Access} {A : Prop} (h : A ∨ y ∈ L ∧ y.writes = true) :
    A ∨ y ∈ L ++ [x] ∧ y.writes = true :=
  h.imp id fun k => ⟨List.mem_append_left _ k.1, k.2⟩

/-- The child's write at `x` and the starter's of the same value at the
place `x` stands for. -/
theorem Paired.put (lay : Layout b G.uses G.holding) (sites : ∀ x, G.ahead x → OnSite b G.uses z x.place)
    (S : Paired G b z L s t) {x : Access} {h : Option Held} (site : OnSite b G.uses z x.place)
    (free : Free z G.holding x.place.root) (es : s.placeExists x.place = true)
    (et : t.placeExists (b.onStack z x.place) = true) (writes : x.writes = true)
    (ps : s.put x.place h = some s') (pt : t.put (b.onStack z x.place) h = some t') :
    Paired G b z (L ++ [x]) s' t' := by
  have acts : s'.acts = s.acts := FrameStep.put_acts ps
  have here : x ∈ L ++ [x] := List.mem_append_right _ (List.mem_singleton_self _)
  rcases placeCases lay.inside site with ⟨X, rest, hX, at', stands⟩ | ⟨off, stands⟩
  · -- Under the child's copy of `X`, and below its target on the starter.
    rw [stands] at pt et
    have rootX : x.place.root = .binding (z, 0) (copyName X.index) := by rw [at']; rfl
    have keepS : ∀ {r : Root}, (∀ name, r ≠ .binding (z, 0) name) →
        s'.root? r = s.root? r ∧ s'.rootExists r = s.rootExists r := fun ne =>
      ⟨put_root_other ps (by rw [rootX]; exact ne _), put_rootExists ps _⟩
    have keepT : ∀ {p : Place}, p.overlaps (b.starter.reached X.cell) = false → PlaceAgrees t t' p :=
      fun apart => apartAgrees pt (ov_apart_of_covers (overlaps_symm apart) (covers_under _ _)
        (ov_covers_refl _))
    have targetRoot : ∀ {r : Root} {o : ObjId}, o ∉ G.holding ∨ (∀ k, r ≠ .state k) →
        (r = .state o ∨ r = .frozen o ∨ r = .word o) → t'.root? r = t.root? r := by
      intro r o out root
      refine put_root_other pt fun e => ?_
      have e : r = (b.starter.reached X.cell).root := e
      rcases lay.roots X hX with ⟨a, name, hr⟩ | ⟨o', ho', hr⟩
      · rw [hr] at e
        rw [e] at root
        rcases root with k | k | k <;> cases k
      · rw [hr] at e
        rcases out with out | out
        · rw [e] at root
          rcases root with k | k | k <;> cases k
          exact out ho'
        · exact out _ e
    refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro Y hY
      by_cases same : X = Y
      · subst same
        rw [at'] at ps
        exact projectPut (C := X.copy (z, 0)) (S.copies X hX) ps pt
      · obtain ⟨ex, get⟩ := apartTop (p := b.starter.reached Y.cell) pt
          (ov_apart_of_covers (lay.apart X Y hX hY same) (covers_under _ _) (ov_covers_refl _))
        rw [at'] at ps
        obtain ⟨ex', get'⟩ := apartTop (p := Y.copy (z, 0)) ps
          (ov_apart_of_covers (copiesApart (lay.inside X hX) (lay.inside Y hY) same) (covers_under _ _)
            (ov_covers_refl _))
        exact projectKeep (S.copies Y hY) ex' get' ex get
    · intro y hy away cmp
      have ne : y.place.root ≠ x.place.root := by
        rw [at']
        exact away X.index (lay.inside X hX).bound
      exact agrees_right (put_root_other ps ne) (put_rootExists ps _)
        (agrees_trans (agrees_symm (keepT ((sites y hy).apart (lay.inside X hX)))) (S.ahead y hy away cmp))
    · intro p names apart cmp over live
      exact agrees_trans (S.untouched p names apart cmp (fun y hy => over y (grown hy))
        (fun act name hr => by rw [← acts]; exact live act name hr)) (keepT (apart X hX))
    · intro p names apart cmp y hy cov
      refine agrees_trans (agrees_left (keepS names).1 (keepS names).2
        (S.written p names apart cmp y ?_ cov)) (keepT (apart X hX))
      rcases hy with old | ⟨mem, w⟩
      · exact .inl old
      · rcases List.mem_append.mp mem with mem | new
        · exact .inr ⟨mem, w⟩
        · obtain rfl := List.mem_singleton.mp new
          exact absurd ((ov_covers_iff.mp cov).1.trans rootX) (names _)
    · intro o k r w old out root stored
      have ne : ∀ name, r ≠ .binding (z, 0) name := by
        rcases root with rfl | rfl | rfl <;> intro name e <;> cases e
      rw [(keepS ne).1] at stored
      exact S.older.1 o k r w old out root stored
    · intro o k r w old out root stored
      rw [targetRoot (.inl out) root] at stored
      exact S.older.2 o k r w old out root stored
    · intro o old own
      rw [targetRoot (o := o) (.inr fun k e => by cases e) (.inr (.inr rfl))]
      exact S.words o old own
    · intro p ord names apart cmp over live
      refine (S.observed p ord names apart cmp (fun y hy => over y (grown hy))
        (fun act name hr => by rw [← acts]; exact live act name hr)).trans
        (PlaceFrame.put_observe pt ?_)
      cases hc : (Place.mk (b.starter.reached X.cell).root
          ((b.starter.reached X.cell).path ++ rest)).covers p with
      | false => rfl
      | true =>
        have top := ov_covers_trans (covers_under (b.starter.reached X.cell) rest) hc
        rw [apart X hX] at top
        cases top
  · -- At a place that stands for itself, apart from every target.
    rw [stands] at pt et
    have away : ∀ {r : Root} {o : ObjId}, ¬ z <+: o.1 → o ∉ G.holding ∨ (∀ k, r ≠ .state k) →
        (r = .state o ∨ r = .frozen o ∨ r = .word o) → r ≠ x.place.root := by
      intro r o old out root e
      rcases root with rfl | rfl | rfl
      · rcases (free o).1 e.symm with k | k
        · exact old k
        · rcases out with out | out
          · exact out k
          · exact out _ rfl
      · exact old ((free o).2 (.inl e.symm))
      · exact old ((free o).2 (.inr e.symm))
    refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro Y hY
      have ne : (Y.copy (z, 0)).root ≠ x.place.root :=
        fun e => off Y.index (lay.inside Y hY).bound e.symm
      obtain ⟨ex, get⟩ := apartTop (p := b.starter.reached Y.cell) pt (site.apart (lay.inside Y hY))
      exact projectKeep (projects_right (put_root_other ps ne) (put_rootExists ps _) (S.copies Y hY))
        rfl rfl ex get
    · intro y hy away cmp
      exact agreesPut (S.ahead y hy away cmp) pt ps et es
    · intro p names apart cmp over live
      exact agrees_trans (S.untouched p names apart cmp (fun y hy => over y (grown hy))
        (fun act name hr => by rw [← acts]; exact live act name hr))
        (apartAgrees pt (over x (.inr ⟨here, writes⟩)))
    · intro p names apart cmp y hy cov
      have old : G.wrote y ∨ y ∈ L ∧ y.writes = true → PlaceAgrees s' t' p := fun k =>
        agreesPut (S.written p names apart cmp y k cov) ps pt es et
      rcases hy with k | ⟨mem, w⟩
      · exact old (.inl k)
      · rcases List.mem_append.mp mem with mem | new
        · exact old (.inr ⟨mem, w⟩)
        · obtain rfl := List.mem_singleton.mp new
          exact agreesWritten ps pt es et cov
    · intro o k r w old out root stored
      rw [put_root_other ps (away old (.inl out) root)] at stored
      exact S.older.1 o k r w old out root stored
    · intro o k r w old out root stored
      rw [put_root_other pt (away old (.inl out) root)] at stored
      exact S.older.2 o k r w old out root stored
    · intro o old own
      rw [put_root_other pt (away old (.inr fun k e => by cases e) (.inr (.inr rfl)))]
      exact S.words o old own
    · intro p ord names apart cmp over live
      exact (S.observed p ord names apart cmp (fun y hy => over y (grown hy))
        (fun act name hr => by rw [← acts]; exact live act name hr)).trans
        (PlaceFrame.put_observe pt (over x (.inr ⟨here, writes⟩)))

/-- An access that changes neither store. -/
theorem Paired.look (S : Paired G b z L s t) {x : Access} (hx : G.ahead x) :
    Paired G b z (L ++ [x]) s t := by
  refine ⟨S.copies, S.ahead, ?_, ?_, S.older, S.words, ?_⟩
  · intro p names apart cmp over live
    exact S.untouched p names apart cmp (fun y hy => over y (grown hy)) live
  · intro p names apart cmp y hy cov
    rcases hy with old | ⟨mem, w⟩
    · exact S.written p names apart cmp y (.inl old) cov
    · rcases List.mem_append.mp mem with mem | new
      · exact S.written p names apart cmp y (.inr ⟨mem, w⟩) cov
      · obtain rfl := List.mem_singleton.mp new
        have root := (ov_covers_iff.mp cov).1
        have h := S.ahead y hx (fun j _ e => names _ (root.trans e)) (by rw [← root]; exact cmp)
        exact PlaceFrame.agrees_below (agrees_symm h) cov
  · intro p ord names apart cmp over live
    exact S.observed p ord names apart cmp (fun y hy => over y (grown hy)) live

/-- Roots `X` that both sides give the same contents, new to this step: a
binding of an activation the launch did not have, or a root the accesses `D`
write whole. -/
theorem Paired.fresh (S : Paired G b z L s t) {X : Root → Prop} {D : List Access}
    (keepS : ∀ r, ¬ X r → s'.root? r = s.root? r ∧ s'.rootExists r = s.rootExists r)
    (keepT : ∀ r, ¬ X r → t'.root? r = t.root? r ∧ t'.rootExists r = t.rootExists r)
    (same : ∀ r, X r → s'.root? r = t'.root? r ∧ s'.rootExists r = t'.rootExists r)
    (offCopies : ∀ name, ¬ X (.binding (z, 0) name))
    (offTargets : ∀ x, G.uses x → ¬ X (b.starter.reached x.cell).root)
    (young : ∀ r (o : ObjId), X r → (r = .state o ∨ r = .frozen o ∨ r = .word o) → z <+: o.1)
    (seen : ∀ r, X r → (∃ act name, r = .binding act name ∧ act ∉ G.began ∧ act ∈ s'.acts) ∨
      ∃ x ∈ D, x.writes = true ∧ x.place = ⟨r, []⟩)
    (only : ∀ x ∈ D, X x.place.root) : Paired G b z (L ++ D) s' t' := by
  have actsS : ∀ {r : Root}, ¬ X r → ∀ act name, r = .binding act name →
      (act ∈ s'.acts ↔ act ∈ s.acts) := by
    intro r hr act name e
    subst e
    have h : s'.acts.contains act = s.acts.contains act := (keepS _ hr).2
    rw [← List.contains_iff_mem, ← List.contains_iff_mem, h]
  have old : ∀ {A : Prop} {y : Access}, A ∨ y ∈ L ∧ y.writes = true →
      A ∨ y ∈ L ++ D ∧ y.writes = true :=
    fun h => h.imp id fun k => ⟨List.mem_append_left _ k.1, k.2⟩
  have whole : ∀ (r : Root) (path : Path), (Place.mk r []).covers ⟨r, path⟩ = true :=
    fun r path => ov_covers_iff.mpr ⟨rfl, List.nil_prefix⟩
  -- A root in `X` is in the footprint of the step.
  have touched : ∀ p : Place, X p.root →
      (∀ act name, p.root = .binding act name → (act ∈ G.began ↔ act ∈ s'.acts)) →
      ∃ x, x ∈ L ++ D ∧ x.writes = true ∧ x.place.covers p = true := by
    intro p hp live
    rcases seen _ hp with ⟨act, name, e, notIn, mem⟩ | ⟨x, mem, w, e⟩
    · exact absurd ((live act name e).mpr mem) notIn
    · exact ⟨x, List.mem_append_right _ mem, w, by rw [e]; exact whole p.root p.path⟩
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro Y hY
    have ks := keepS (Y.copy (z, 0)).root (offCopies _)
    have kt := keepT _ (offTargets Y hY)
    exact projects_right ks.1 ks.2 (projects_left kt.1 kt.2 (S.copies Y hY))
  · intro y hy away cmp
    by_cases hx : X y.place.root
    · obtain ⟨r, e⟩ := same _ hx
      exact agrees_of_root r.symm e.symm
    · have ks := keepS _ hx
      have kt := keepT _ hx
      exact agrees_right ks.1 ks.2 (agrees_left kt.1 kt.2 (S.ahead y hy away cmp))
  · intro p names apart cmp over live
    by_cases hx : X p.root
    · obtain ⟨x, mem, w, cov⟩ := touched p hx live
      have no := over x (.inr ⟨mem, w⟩)
      rw [overlaps_of_covers cov] at no
      cases no
    · have kt := keepT _ hx
      exact agrees_right kt.1 kt.2 (S.untouched p names apart cmp (fun y hy => over y (old hy))
        (fun act name hr => (live act name hr).trans (actsS hx act name hr)))
  · intro p names apart cmp y hy cov
    by_cases hx : X p.root
    · obtain ⟨r, e⟩ := same _ hx
      exact agrees_of_root r e
    · have ks := keepS _ hx
      have kt := keepT _ hx
      refine agrees_left ks.1 ks.2 (agrees_right kt.1 kt.2 (S.written p names apart cmp y ?_ cov))
      rcases hy with k | ⟨mem, w⟩
      · exact .inl k
      · rcases List.mem_append.mp mem with mem | new
        · exact .inr ⟨mem, w⟩
        · exact absurd (by rw [(ov_covers_iff.mp cov).1]; exact only y new) hx
  · intro o k r w older out root stored pre
    have hx : ¬ X r := fun hx => older (young r o hx root)
    rw [(keepS r hx).1] at stored
    exact S.older.1 o k r w older out root stored pre
  · intro o k r w older out root stored pre
    have hx : ¬ X r := fun hx => older (young r o hx root)
    rw [(keepT r hx).1] at stored
    exact S.older.2 o k r w older out root stored pre
  · intro o older own
    have hx : ¬ X (.word o) := fun hx => older (young _ o hx (.inr (.inr rfl)))
    rw [(keepT _ hx).1]
    exact S.words o older own
  · intro p ord names apart cmp over live
    by_cases hx : X p.root
    · obtain ⟨x, mem, w, cov⟩ := touched p hx live
      have no := over x (.inr ⟨mem, w⟩)
      rw [cov] at no
      cases no
    · have kt := keepT _ hx
      exact (S.observed p ord names apart cmp (fun y hy => over y (old hy))
        (fun act name hr => (live act name hr).trans (actsS hx act name hr))).trans
        (observe_of_root kt.1 kt.2).symm

/-! ## The claims a row counts -/

/-- Counting one access's claim changes the record of the cell it claims. -/
theorem claim_obj (m : Machine P) (x : Access) (k : ObjId) :
    (m.noteClaims [x]).obj? k = (m.obj? k).map fun ob =>
      if x.claim = true ∧ x.place.root = .word k then { ob with claims := ob.claims + 1 } else ob := by
  have skip : ¬ (x.claim = true ∧ x.place.root = .word k) → m.obj? k = (m.obj? k).map fun ob =>
      if x.claim = true ∧ x.place.root = .word k then { ob with claims := ob.claims + 1 } else ob := by
    intro h
    cases m.obj? k <;> simp [h]
  unfold Machine.noteClaims
  simp only [List.foldl_cons, List.foldl_nil]
  split
  · rename_i w h1 h2
    split
    · rename_i ob found
      rw [ReplayOwed.obj_set]
      by_cases hk : k = w
      · subst hk
        rw [found]
        simp [h1, h2]
      · rw [← skip (fun h => hk (by rw [h2] at h; exact (Root.word.inj h.2).symm))]
        cases m.obj? k <;> simp [hk]
    · rename_i found
      by_cases hk : k = w
      · subst hk
        rw [found]
        rfl
      · exact skip (fun h => hk (by rw [h2] at h; exact (Root.word.inj h.2).symm))
  · rename_i no
    exact skip (fun h => no k h.1 h.2)

/-- Claims at the places the child's stand for count alike for the objects
two machines record alike. -/
theorem claims_same {σ : Place → Place} {Z : ObjId → Prop} :
    ∀ (xs : List Access) (m n : Machine P), (∀ k, Z k → n.obj? k = m.obj? k) →
      (∀ x ∈ xs, ∀ w, (σ x.place).root = .word w ↔ x.place.root = .word w) →
      ∀ k, Z k → (n.noteClaims (xs.map (onto σ))).obj? k = (m.noteClaims xs).obj? k
  | [], _, _, same, _ => same
  | x :: xs, m, n, same, words => by
    rw [List.map_cons, FrameStep.noteClaims_cons, FrameStep.noteClaims_cons m]
    refine claims_same xs _ _ ?_ (fun y hy => words y (List.mem_cons_of_mem _ hy))
    intro k hk
    have e : ((onto σ x).claim = true ∧ (onto σ x).place.root = .word k) =
        (x.claim = true ∧ x.place.root = .word k) :=
      propext (and_congr Iff.rfl (words x List.mem_cons_self k))
    rw [claim_obj, claim_obj, same k hk]
    simp only [e]

/-- Counting claims ends no object's life. -/
theorem claims_life : ∀ (xs : List Access) (m : Machine P) (k : ObjId),
    ((m.noteClaims xs).obj? k).map (fun ob => (ob.kind, ob.handles, ob.live)) =
      (m.obj? k).map fun ob => (ob.kind, ob.handles, ob.live)
  | [], _, _ => rfl
  | x :: xs, m, k => by
    rw [FrameStep.noteClaims_cons, claims_life xs, claim_obj, Option.map_map]
    congr 1
    funext ob
    simp only [Function.comp]
    split <;> rfl

theorem progress_of {x y : Option Obj}
    (h : y.map (fun ob => (ob.kind, ob.handles, ob.live)) = x.map fun ob => (ob.kind, ob.handles, ob.live)) :
    OtherStep.Progress x y := by
  cases x with
  | none =>
    cases y with
    | none => trivial
    | some b => cases h
  | some a =>
    cases y with
    | none => cases h
    | some b =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      exact ⟨h1, fun e => h2.trans e, fun e => h3.trans e, fun e => .inl (h3.symm.trans e)⟩

/-! ## The two machines inside the step -/

variable {C : Type} [Code C P] {c : C} {env : Env} {v q : Machine P} {current : Strand P} {u w m n m' n' : Machine P}

/-- What the step that begins at `u` and `w` keeps fixed (`Setting`). -/
def settingOf (c : C) (env : Env) (b : MemberSite P) (v q : Machine P) (current : Strand P) (u w : Machine P) :
    Setting where
  uses := b.Uses c env
  entry := q.store
  began := b.start.store.acts
  holding := current.reach.holding
  ahead := fun x => ∃ i e, u.trace.size ≤ i ∧ v.trace[i]? = some e ∧ e.kind = .access x ∧
    v.objectReleaseAt i = false
  wrote := fun x => ∃ i e, b.start.trace.size ≤ i ∧ u.trace[i]? = some e ∧ e.kind = .access x ∧
    u.objectReleaseAt i = false ∧ x.writes = true
  moved := fun x => ∃ i e, b.start.trace.size ≤ i ∧ u.trace[i]? = some e ∧ e.kind = .access x ∧
    x.writes = true
  both := fun o => (u.obj? o).all Obj.live = true ∧ (w.obj? o).all Obj.live = true
  own := fun o => (w.obj? o).all Obj.live = true

/-- The machines `m` of the child's and `n` of the starter's inside a step
that began at `u` and `w`. -/
structure Stage (c : C) (env : Env) (b : MemberSite P) (z : StrandId) (v q : Machine P) (current : Strand P)
    (u w m n : Machine P) : Prop where
  record : m.record = true
  runs : ∃ (es : List Event) (L : List Access), m.trace.toList = u.trace.toList ++ es ∧
    (∀ x, x ∈ L ↔ ∃ e ∈ es, e.kind = .access x) ∧
    Paired (settingOf c env b v q current u w) b z L m.store n.store
  fresh : ∀ o : ObjId, z <+: o.1 → n.obj? o = m.obj? o ∧ n.walk? o = m.walk? o

theorem index_of_drop {a : Machine P} {base : Nat} {e : Event} (h : e ∈ a.trace.toList.drop base) :
    ∃ i, base ≤ i ∧ a.trace[i]? = some e := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h
  rw [List.getElem?_drop] at hj
  exact ⟨base + j, Nat.le_add_right _ _, by rw [← Array.getElem?_toList]; exact hj⟩

theorem drop_of_index {a : Machine P} {base i : Nat} {e : Event} (le : base ≤ i)
    (h : a.trace[i]? = some e) : e ∈ a.trace.toList.drop base := by
  rw [← Array.getElem?_toList] at h
  refine List.mem_iff_getElem?.mpr ⟨i - base, ?_⟩
  rw [List.getElem?_drop, Nat.add_sub_cancel' le]
  exact h

theorem Stage.start (S : ReplayStorage c env b z v q current u w) (record : u.record = true) :
    Stage c env b z v q current u w u w := by
  refine ⟨record, ⟨[], [], by simp, by simp, ?_⟩, S.fresh⟩
  refine ⟨S.copies, ?_, ?_, ?_, S.older, S.words, ?_⟩
  · rintro x ⟨i, e, le, found, kind, rel⟩ away cmp
    exact S.ahead i e x le found kind rel away cmp
  · intro p names apart cmp over live
    refine S.untouched p names apart cmp fun foot => ?_
    rcases foot with ⟨e, he, x, kind, wr, ov⟩ | ⟨act, name, root, differ⟩
    · obtain ⟨i, le, found⟩ := index_of_drop he
      have no := over x (.inl ⟨i, e, le, found, kind, wr⟩)
      rw [ov] at no
      cases no
    · exact differ (live act name root)
  · intro p names apart cmp x hx cov
    rcases hx with ⟨i, e, le, found, kind, rel, wr⟩ | ⟨mem, _⟩
    · exact S.written p names apart cmp i e x le found kind rel wr cov
    · cases mem
  · intro p ord names apart cmp over live
    exact S.observed p ord names apart cmp
      (fun i e x le found kind wr => over x (.inl ⟨i, e, le, found, kind, wr⟩)) live

/-- The end of a stage: no object's life ended but what `Life` allows, so
each comparison at the end covers no more than at the start. -/
theorem Stage.close (S : Stage c env b z v q current u w m n) (le : b.start.trace.size ≤ u.trace.size)
    (lifeU : OtherStep.Life u m) (lifeW : OtherStep.Life w n) : ReplayStorage c env b z v q current m n := by
  obtain ⟨es, L, trace, log, R⟩ := S.runs
  have size : u.trace.size ≤ m.trace.size := by
    have h := congrArg List.length trace
    simp only [Array.length_toList, List.length_append] at h
    omega
  have both : ∀ o, (m.obj? o).all Obj.live = true ∧ (n.obj? o).all Obj.live = true →
      (u.obj? o).all Obj.live = true ∧ (w.obj? o).all Obj.live = true :=
    fun o h => ⟨lifeU.alive h.1, lifeW.alive h.2⟩
  have event : ∀ x, x ∈ L → x.writes = true → ∃ i e, b.start.trace.size ≤ i ∧ m.trace[i]? = some e ∧
      e.kind = .access x := by
    intro x mem _
    obtain ⟨e, he, kind⟩ := (log x).mp mem
    have h : e ∈ m.trace.toList.drop u.trace.size := by
      rw [trace, ← Array.length_toList, List.drop_left]
      exact he
    obtain ⟨i, li, found⟩ := index_of_drop h
    exact ⟨i, e, Nat.le_trans le li, found, kind⟩
  have foot : ∀ p, ¬ InFootprint b.start m p → ∀ x,
      (settingOf c env b v q current u w).moved x ∨ x ∈ L ∧ x.writes = true → x.place.overlaps p = false := by
    intro p out x hx
    have all : ∀ i e, b.start.trace.size ≤ i → m.trace[i]? = some e → e.kind = .access x →
        x.writes = true → x.place.overlaps p = false := by
      intro i e li found kind wr
      cases ho : x.place.overlaps p with
      | false => rfl
      | true => exact absurd (.inl ⟨e, drop_of_index li found, x, kind, wr, ho⟩) out
    rcases hx with ⟨i, e, li, found, kind, wr⟩ | ⟨mem, wr⟩
    · exact all i e li (trace_old trace found) kind wr
    · obtain ⟨i, e, li, found, kind⟩ := event x mem wr
      exact all i e li found kind wr
  refine ⟨R.copies, ?_, ?_, ?_, S.fresh, R.older, ?_, ?_⟩
  · intro i e x li found kind rel away cmp
    exact R.ahead x ⟨i, e, Nat.le_trans size li, found, kind, rel⟩ away (compared_mono cmp both)
  · intro p names apart cmp out
    refine R.untouched p names apart (compared_mono cmp fun o h => lifeW.alive h) (foot p out) ?_
    intro act name root
    exact Classical.byContradiction fun differ => out (.inr ⟨act, name, root, differ⟩)
  · intro p names apart cmp i e x li found kind rel wr cov
    refine R.written p names apart (compared_mono cmp both) x ?_ cov
    rcases ReplaySides.traceAt trace found with ⟨_, old⟩ | ⟨_, new⟩
    · refine .inl ⟨i, e, li, old, kind, ?_, wr⟩
      cases h : u.objectReleaseAt i with
      | false => rfl
      | true =>
        rw [ReplayCleanup.releaseAt_kept lifeU trace i h] at rel
        cases rel
    · exact .inr ⟨(log x).mpr ⟨e, new, kind⟩, wr⟩
  · intro o old live
    exact R.words o old (lifeW.alive live)
  · intro p ord names apart cmp over live
    refine R.observed p ord names apart cmp (fun x hx => ?_) live
    rcases hx with ⟨i, e, li, found, kind, wr⟩ | ⟨mem, wr⟩
    · exact over i e x li (trace_old trace found) kind wr
    · obtain ⟨i, e, li, found, kind⟩ := event x mem wr
      exact over i e x li found kind wr

/-- One edit inside a stage: the child appends the events `ks`, whose
accesses are `D`, and the stores and the subtree's objects stay paired. -/
theorem Stage.next (S : Stage c env b z v q current u w m n) {ks : List EvKind} {sid o : StrandId}
    {D : List Access} (record : m'.record = true)
    (trace : m'.trace.toList = m.trace.toList ++
      ks.map fun k => ({ strand := sid, kind := k, origin := o } : Event))
    (log : ∀ x, x ∈ D ↔ EvKind.access x ∈ ks)
    (stores : ∀ L, Paired (settingOf c env b v q current u w) b z L m.store n.store →
      Paired (settingOf c env b v q current u w) b z (L ++ D) m'.store n'.store)
    (fresh : ∀ o : ObjId, z <+: o.1 → n'.obj? o = m'.obj? o ∧ n'.walk? o = m'.walk? o) :
    Stage c env b z v q current u w m' n' := by
  obtain ⟨es, L, tr, lg, R⟩ := S.runs
  refine ⟨record, ⟨_, L ++ D, by rw [trace, tr, List.append_assoc], ?_, stores L R⟩, fresh⟩
  intro x
  constructor
  · intro mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨e, he, kind⟩ := (lg x).mp mem
      exact ⟨e, List.mem_append_left _ he, kind⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨_, (log x).mp mem, rfl⟩), rfl⟩
  · rintro ⟨e, he, kind⟩
    rcases List.mem_append.mp he with he | he
    · exact List.mem_append_left _ ((lg x).mpr ⟨e, he, kind⟩)
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
      exact List.mem_append_right _ ((log x).mpr (by rw [← show k = .access x from kind]; exact hk))

/-- A change of neither side's store, trace or objects. -/
theorem Stage.same (S : Stage c env b z v q current u w m n) (record : m'.record = m.record)
    (trace : m'.trace = m.trace) (storeM : m'.store = m.store) (storeN : n'.store = n.store)
    (objM : m'.objects = m.objects) (objN : n'.objects = n.objects)
    (walkM : m'.walks = m.walks) (walkN : n'.walks = n.walks) :
    Stage c env b z v q current u w m' n' := by
  obtain ⟨es, L, tr, lg, R⟩ := S.runs
  refine ⟨record.trans S.record, ⟨es, L, by rw [trace]; exact tr, lg, by rw [storeM, storeN]; exact R⟩, ?_⟩
  intro o pre
  unfold Machine.obj? Machine.walk?
  rw [objM, objN, walkM, walkN]
  exact S.fresh o pre

/-- Events of both sides that access nothing. -/
theorem Stage.note (S : Stage c env b z v q current u w m n) (s s₂ : StrandId) {ks ks₂ : List EvKind}
    (silent : ∀ k ∈ ks, ChildEvents.NonAcc k) : Stage c env b z v q current u w (m.emit s ks) (n.emit s₂ ks₂) := by
  refine S.next (D := []) (by rw [Machine.emit_record]; exact S.record)
    (ChildEvents.emit_trace m s ks S.record) ?_ ?_ ?_
  · intro x
    exact ⟨nofun, fun h => absurd rfl (silent _ h x)⟩
  · intro L R
    rw [List.append_nil, FrameStep.emit_store, FrameStep.emit_store]
    exact R
  · intro o pre
    rw [ReplayOwed.emit_obj, ReplayOwed.emit_obj, ReplayOwed.emit_walk, ReplayOwed.emit_walk]
    exact S.fresh o pre

/-- What a stage's writes rest on: the targets' layout, and that each access
the child's run makes after the launch satisfies the site's condition. -/
structure View (b : MemberSite P) (uses : CellPart → Prop) (z : StrandId) (v : Machine P) (current : Strand P)
    (u : Machine P) : Prop where
  layout : Layout b uses current.reach.holding
  after : b.start.trace.size ≤ u.trace.size
  seen : ∀ e ∈ v.trace.toList.drop b.start.trace.size, ∀ x, e.kind = .access x →
    OnSite b uses z x.place

theorem View.ahead (V : View b uses z v current u) :
    ∀ x, (settingOf c env b v q current u w).ahead x → OnSite b uses z x.place := by
  rintro x ⟨i, e, le, found, kind, _⟩
  exact V.seen e (drop_of_index (Nat.le_trans V.after le) found) x kind

/-- An access a stage's machine has in its trace beyond the start of the
step is on the site, where the child's run extends that trace. -/
theorem View.site (V : View b uses z v current u) {a : Machine P} {es : List Event}
    (old : a.trace.toList = u.trace.toList ++ es) (later : a.trace.toList <+: v.trace.toList)
    {e : Event} (mem : e ∈ es) {x : Access} (kind : e.kind = .access x) : OnSite b uses z x.place := by
  refine V.seen e ?_ x kind
  obtain ⟨rest, h⟩ := later
  rw [← h, old, List.append_assoc, List.drop_append_of_le_length (by simpa using V.after)]
  exact List.mem_append_right _ (List.mem_append_left _ mem)

theorem log_ofWrite (a : Access) (p : Place) (h : Held) (x : Access) :
    x ∈ [a] ↔ EvKind.access x ∈ EvKind.ofWrite a p h := by
  constructor
  · intro mem
    obtain rfl := List.mem_singleton.mp mem
    exact FrameStep.access_mem_ofWrite x p h
  · intro mem
    unfold EvKind.ofWrite at mem
    obtain ⟨re, hre, eq⟩ := List.mem_map.mp mem
    unfold RowEvent.ofWrite at hre
    split at hre
    · rcases List.mem_cons.mp hre with rfl | hre
      · cases eq
        exact List.mem_singleton_self _
      · obtain rfl := List.mem_singleton.mp hre
        cases eq
    · obtain rfl := List.mem_singleton.mp hre
      cases eq
      exact List.mem_singleton_self _

/-- A lifecycle write, by its parts. -/
theorem lifecycle_parts {s : StrandId} {hs : List ObjId} {p : Place} {h : Held}
    (ok : lifecycleWrite m s hs p h = .ok m') :
    ({ kind := .write, place := p } : Access).defined m.store hs = true ∧
      ∃ store, m.store.put p (some h) = some store ∧
        m' = ({ m with store } : Machine P).emit s
          (EvKind.ofWrite { kind := .write, place := p } p h) := by
  simp only [lifecycleWrite] at ok
  split at ok
  · rename_i store hd hp
    cases ok
    exact ⟨hd, store, hp, rfl⟩
  · cases ok

/-- The same value written by a lifecycle step at a place of the child's and
at the place it stands for. -/
theorem Stage.write (S : Stage c env b z v q current u w m n) (V : View b (b.Uses c env) z v current u) {s s₂ : StrandId}
    {hs hs₂ : List ObjId} {p : Place} {h : Held} (sub : ∀ o ∈ hs, o ∈ current.reach.holding)
    (okM : lifecycleWrite m s hs p h = .ok m')
    (okN : lifecycleWrite n s₂ hs₂ (b.onStack z p) h = .ok n')
    (later : m'.trace.toList <+: v.trace.toList) : Stage c env b z v q current u w m' n' := by
  obtain ⟨dm, store, pm, rfl⟩ := lifecycle_parts okM
  obtain ⟨dn, store₂, pn, rfl⟩ := lifecycle_parts okN
  have tr := ChildEvents.emit_trace ({ m with store } : Machine P) s
    (EvKind.ofWrite { kind := .write, place := p } p h) S.record
  obtain ⟨es, L, old, _, _⟩ := S.runs
  have site : OnSite b (b.Uses c env) z p := by
    refine V.site (x := { kind := .write, place := p }) (tr.trans (by rw [← List.append_assoc, ← old])) later
      (List.mem_append_right es (List.mem_map.mpr ⟨_, FrameStep.access_mem_ofWrite _ p h, rfl⟩)) rfl
  refine S.next (D := [{ kind := .write, place := p }]) (by rw [Machine.emit_record]; exact S.record) tr
    (log_ofWrite _ p h) ?_ ?_
  · intro L' R
    rw [FrameStep.emit_store, FrameStep.emit_store]
    exact R.put V.layout V.ahead site (free_of_write (ChildWrites.defined_admitted dm) sub)
      (defined_exists dm) (defined_exists dn) rfl pm pn
  · intro o pre
    rw [ReplayOwed.emit_obj, ReplayOwed.emit_obj, ReplayOwed.emit_walk, ReplayOwed.emit_walk]
    exact S.fresh o pre

theorem lifecycle_extends {s : StrandId} {hs : List ObjId} {p : Place} {h : Held}
    (ok : lifecycleWrite m s hs p h = .ok m') : m.trace.toList <+: m'.trace.toList := by
  obtain ⟨es, tr, _⟩ := (ReplaySides.Adds.refl (R := fun _ => True) m).write ok
    (fun _ _ => trivial) (fun _ => trivial)
  exact ⟨es, tr.symm⟩

theorem writes_extends {s : StrandId} {hs : List ObjId} {pairs : List (Place × Held)}
    (ok : writePairs m s hs pairs = .ok m') : m.trace.toList <+: m'.trace.toList := by
  obtain ⟨es, tr, _⟩ := (ReplaySides.Adds.refl (R := fun _ => True) m).writes ok
    (fun _ _ => trivial) (fun _ _ _ => trivial)
  exact ⟨es, tr.symm⟩

theorem Stage.writes (V : View b (b.Uses c env) z v current u) {s s₂ : StrandId} {hs hs₂ : List ObjId}
    (sub : ∀ o ∈ hs, o ∈ current.reach.holding) :
    ∀ (pairs : List (Place × Held)) {m n : Machine P}, Stage c env b z v q current u w m n →
      writePairs m s hs pairs = .ok m' →
      writePairs n s₂ hs₂ (pairs.map fun x => (b.onStack z x.1, x.2)) = .ok n' →
      m'.trace.toList <+: v.trace.toList → Stage c env b z v q current u w m' n'
  | [], m, n, S, okM, okN, _ => by
    simp only [writePairs, List.map_nil] at okM okN
    cases okM
    cases okN
    exact S
  | (p, h) :: rest, m, n, S, okM, okN, later => by
    simp only [writePairs, List.map_cons] at okM okN
    split at okM
    · rename_i m₁ h₁
      split at okN
      · rename_i n₁ h₂
        exact Stage.writes V sub rest (S.write V sub h₁ h₂ ((writes_extends okM).trans later)) okM okN later
      · cases okN
    · cases okM

/-! ## A new activation -/

/-- Binding the parameters of an activation gives two stores that hold the
same at its bindings the same there. -/
theorem bind_same (act : ActId) (args : List (String × Held)) {s t : Store}
    (same : ∀ name, s.root? (.binding act name) = t.root? (.binding act name)) (name : String) :
    (bindArgs s act args).root? (.binding act name) = (bindArgs t act args).root? (.binding act name) := by
  unfold bindArgs
  have start : ∀ name, (s.beginActivation act).root? (.binding act name) =
      (t.beginActivation act).root? (.binding act name) := same
  revert start
  generalize s.beginActivation act = s₀
  generalize t.beginActivation act = t₀
  intro start
  induction args generalizing s₀ t₀ with
  | nil => exact start name
  | cons a rest ih =>
    rw [List.foldl_cons, List.foldl_cons]
    refine ih _ _ fun name' => ?_
    by_cases e : Root.binding act name' = .binding act a.1
    · rw [e, Store.root?_setRoot_self, Store.root?_setRoot_self]
    · rw [Store.root?_setRoot_other _ _ e, Store.root?_setRoot_other _ _ e]
      exact start name'

theorem bind_exists (t : Store) (act : ActId) (args : List (String × Held)) {r : Root}
    (h : ∀ n, r ≠ .binding act n) : (bindArgs t act args).rootExists r = t.rootExists r := by
  cases r with
  | binding a name =>
    have ne : a ≠ act := fun e => h name (by rw [e])
    have mem : a ∈ (bindArgs t act args).acts ↔ a ∈ t.acts := by
      rw [(FrameStep.bindArgs_roots t act args).1, List.mem_cons]
      exact ⟨fun k => k.resolve_left ne, .inr⟩
    show (bindArgs t act args).acts.contains a = t.acts.contains a
    cases h1 : t.acts.contains a with
    | true => exact List.contains_iff_mem.mpr (mem.mpr (List.contains_iff_mem.mp h1))
    | false =>
      cases h2 : (bindArgs t act args).acts.contains a with
      | false => rfl
      | true =>
        rw [List.contains_iff_mem.mpr (mem.mp (List.contains_iff_mem.mp h2))] at h1
        cases h1
  | _ => rfl

/-- What makes an activation new to both sides of the step. -/
structure Young (b : MemberSite P) (uses : CellPart → Prop) (z : StrandId) (act : ActId) : Prop where
  first : act ≠ (z, 0)
  launch : act ∉ b.start.store.acts
  targets : ∀ x, uses x → ∀ name, (b.starter.reached x.cell).root ≠ .binding act name

/-- The same activation begun on both sides with the same arguments, where
neither store has a binding of it. -/
theorem Stage.begin (S : Stage c env b z v q current u w m n) {act : ActId} {args : List (String × Held)}
    (young : Young b (b.Uses c env) z act) (noneM : ∀ name, m.store.root? (.binding act name) = none)
    (noneN : ∀ name, n.store.root? (.binding act name) = none)
    (record : m'.record = m.record) (trace : m'.trace = m.trace)
    (storeM : m'.store = bindArgs m.store act args) (storeN : n'.store = bindArgs n.store act args)
    (objM : m'.objects = m.objects) (objN : n'.objects = n.objects)
    (walkM : m'.walks = m.walks) (walkN : n'.walks = n.walks) :
    Stage c env b z v q current u w m' n' := by
  refine S.next (ks := []) (sid := []) (o := []) (D := []) (record.trans S.record) (by rw [trace]; simp)
    (fun x => ⟨nofun, nofun⟩) ?_ ?_
  · intro L R
    have off : ∀ {r : Root}, ¬ (∃ name, r = .binding act name) → ∀ name, r ≠ .binding act name :=
      fun h name e => h ⟨name, e⟩
    rw [storeM, storeN]
    refine R.fresh (X := fun r => ∃ name, r = .binding act name) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun x h => by cases h)
    · exact fun r h => ⟨(FrameStep.bindArgs_roots _ _ _).2 r (off h), bind_exists _ _ _ (off h)⟩
    · exact fun r h => ⟨(FrameStep.bindArgs_roots _ _ _).2 r (off h), bind_exists _ _ _ (off h)⟩
    · rintro r ⟨name, rfl⟩
      refine ⟨bind_same act args (fun name => (noneM name).trans (noneN name).symm) name, ?_⟩
      show (bindArgs m.store act args).acts.contains act = (bindArgs n.store act args).acts.contains act
      rw [(FrameStep.bindArgs_roots _ _ _).1, (FrameStep.bindArgs_roots _ _ _).1]
      simp
    · rintro name ⟨name', e⟩
      exact young.first (Root.binding.inj e).1.symm
    · rintro x used ⟨name, e⟩
      exact young.targets x used name e
    · rintro r o ⟨name, rfl⟩ root
      rcases root with k | k | k <;> cases k
    · rintro r ⟨name, rfl⟩
      refine .inl ⟨act, name, rfl, young.launch, ?_⟩
      rw [(FrameStep.bindArgs_roots _ _ _).1]
      exact List.mem_cons_self
  · intro o pre
    unfold Machine.obj? Machine.walk?
    rw [objM, objN, walkM, walkN]
    exact S.fresh o pre

/-! ## A new object and a further handle -/

theorem find_append {α : Type} {l l' : List (ObjId × α)} (x : ObjId × α) (k : ObjId)
    (h : (l'.find? (·.1 == k)).map (·.2) = (l.find? (·.1 == k)).map (·.2)) :
    ((l' ++ [x]).find? (·.1 == k)).map (·.2) = ((l ++ [x]).find? (·.1 == k)).map (·.2) := by
  rw [List.find?_append, List.find?_append]
  cases h1 : l.find? (·.1 == k) <;> cases h2 : l'.find? (·.1 == k) <;> rw [h1, h2] at h
  · cases h
  · cases h
  · simpa using h

theorem kindRoot_exists (s : Store) (k : ObjKind) (o : ObjId) : s.rootExists (k.root o) = true := by
  cases k <;> rfl

theorem kindRoot_inj {k : ObjKind} {o o' : ObjId}
    (h : k.root o = .state o' ∨ k.root o = .frozen o' ∨ k.root o = .word o') : o = o' := by
  cases k <;> rcases h with h | h | h <;> cases h <;> rfl

/-- The same object of the child's subtree created on both sides, its handle
written at a place of the child's and at the place it stands for. -/
theorem Stage.create (S : Stage c env b z v q current u w m n) (V : View b (b.Uses c env) z v current u)
    {s s₂ : StrandId} {hs hs₂ : List ObjId} {o : ObjId} {kind : ObjKind} {walk : Owned → List ObjId}
    {value : Owned} {p : Place} (pre : z <+: o.1) (out : o ∉ current.reach.holding)
    (sub : ∀ o ∈ hs, o ∈ current.reach.holding)
    (okM : Kernel.create m s hs o kind walk value p = .ok m')
    (okN : Kernel.create n s₂ hs₂ o kind walk value (b.onStack z p) = .ok n')
    (later : m'.trace.toList <+: v.trace.toList) : Stage c env b z v q current u w m' n' := by
  unfold Kernel.create at okM okN
  refine Stage.write ?_ V sub okM okN later
  refine S.next (D := [{ kind := .write, place := ⟨kind.root o, []⟩ }])
    (by rw [Machine.emit_record]; exact S.record) (ChildEvents.emit_trace _ _ _ S.record) ?_ ?_ ?_
  · intro x
    simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, EvKind.access.injEq]
  · intro L R
    rw [FrameStep.emit_store, FrameStep.emit_store]
    refine R.fresh (X := fun r => r = kind.root o) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun r h => ⟨Store.root?_setRoot_other _ _ h, FrameStep.rootExists_setRoot _ _ _ _⟩
    · exact fun r h => ⟨Store.root?_setRoot_other _ _ h, FrameStep.rootExists_setRoot _ _ _ _⟩
    · rintro r rfl
      exact ⟨(Store.root?_setRoot_self _ _ _).trans (Store.root?_setRoot_self _ _ _).symm,
        (kindRoot_exists _ _ _).trans (kindRoot_exists _ _ _).symm⟩
    · exact fun name h => FrameStep.root_not_binding kind o _ _ h.symm
    · intro x used h
      rcases V.layout.roots x used with ⟨a, name, hr⟩ | ⟨o', ho', hr⟩
      · exact FrameStep.root_not_binding kind o _ _ (h.symm.trans hr)
      · exact out (by rw [kindRoot_inj (.inl (h.symm.trans hr))]; exact ho')
    · rintro r o' rfl root
      rw [← kindRoot_inj root]
      exact pre
    · rintro r rfl
      exact .inr ⟨_, List.mem_singleton_self _, rfl, rfl⟩
    · intro x hx
      obtain rfl := List.mem_singleton.mp hx
      rfl
  · intro k hk
    rw [ReplayOwed.emit_obj, ReplayOwed.emit_obj, ReplayOwed.emit_walk, ReplayOwed.emit_walk]
    obtain ⟨ho, hw⟩ := S.fresh k hk
    exact ⟨find_append (o, ({ kind, handles := 1 } : Obj)) k ho, find_append (o, walk) k hw⟩

/-- A further handle of the same object, written at a place of the child's
and at the place it stands for. -/
theorem Stage.share (S : Stage c env b z v q current u w m n) (V : View b (b.Uses c env) z v current u)
    {s s₂ : StrandId} {hs hs₂ : List ObjId} {o : ObjId} {p : Place}
    (sub : ∀ o ∈ hs, o ∈ current.reach.holding)
    (okM : Kernel.share m s hs o p = .ok m') (okN : Kernel.share n s₂ hs₂ o (b.onStack z p) = .ok n')
    (later : m'.trace.toList <+: v.trace.toList) : Stage c env b z v q current u w m' n' := by
  unfold Kernel.share at okM okN
  split at okM
  case h_2 => cases okM
  rename_i ob foundM
  split at okN
  case h_2 => cases okN
  rename_i ob₂ foundN
  split at okM
  case isFalse => cases okM
  split at okN
  case isFalse => cases okN
  refine Stage.write (Stage.note (ks := [.share o]) (ks₂ := [.share o]) ?_ s s₂ ?_) V sub okM okN later
  · refine S.next (ks := []) (sid := []) (o := []) (D := []) S.record (by simp [Machine.setObj])
      (fun x => ⟨nofun, nofun⟩) (fun L R => by rw [List.append_nil]; exact R) ?_
    intro k hk
    obtain ⟨ho, hw⟩ := S.fresh k hk
    refine ⟨?_, hw⟩
    rw [ReplayOwed.obj_set, ReplayOwed.obj_set, ho]
    by_cases e : k = o
    · subst e
      rw [foundM] at ho
      obtain rfl := Option.some.inj (foundN.symm.trans ho)
      rfl
    · simp only [e, ite_false]
  · intro k hk x e
    obtain rfl := List.mem_singleton.mp hk
    cases e

/-! ## A row on both sides -/

theorem log_row (evs : List RowEvent) (x : Access) :
    x ∈ RowEvent.accesses evs ↔ EvKind.access x ∈ evs.map RowEvent.toEvKind := by
  unfold RowEvent.accesses
  rw [List.mem_filterMap, List.mem_map]
  constructor
  · rintro ⟨e, mem, eq⟩
    cases e with
    | access a val => cases eq; exact ⟨_, mem, rfl⟩
    | refBind r ts base => cases eq
  · rintro ⟨e, mem, eq⟩
    cases e with
    | access a val => cases eq; exact ⟨_, mem, rfl⟩
    | refBind r ts base => cases eq

/-- The machines two paired rows leave before their controls. -/
theorem Stage.row (S : Stage c env b z v q current u w u w) {s s₂ : StrandId} {store store₂ : Store}
    {evs evs₂ : List RowEvent} (stamp other : WindowStamp)
    (stores : Paired (settingOf c env b v q current u w) b z ((RowEvent.accesses evs).map stamp.access) store store₂)
    (accesses : RowEvent.accesses evs₂ = (RowEvent.accesses evs).map (onto (b.onStack z)))
    (words : ∀ x ∈ RowEvent.accesses evs, ∀ o, (b.onStack z x.place).root = .word o ↔
      x.place.root = .word o) :
    Stage c env b z v q current u w (u.afterStampedRow s store evs stamp)
      (w.afterStampedRow s₂ store₂ evs₂ other) := by
  refine ⟨?_, ⟨(stamp.kinds evs).map fun k =>
    ({ strand := s, kind := k, origin := ({ u with store } : Machine P).originOf s } : Event),
    (RowEvent.accesses evs).map stamp.access, ?_, ?_, ?_⟩, ?_⟩
  · simp only [Machine.afterStampedRow_eq]
    rw [Machine.noteClaims_record, Machine.emit_record]
    exact S.record
  · simp only [Machine.afterStampedRow_eq]
    rw [PlaceFrame.trace_note]
    exact ChildEvents.emit_trace ({ u with store } : Machine P) s (stamp.kinds evs) S.record
  · intro x
    rw [List.mem_map, ← stamp.mem]
    constructor
    · exact fun h => ⟨_, List.mem_map.mpr ⟨_, h, rfl⟩, rfl⟩
    · rintro ⟨e, he, kind⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
      rw [← show k = .access x from kind]
      exact hk
  · rw [ReplaySteps.stamped_store, ReplaySteps.stamped_store]
    exact stores
  · intro k hk
    simp only [Machine.afterStampedRow_eq]
    rw [accesses]
    constructor
    · refine claims_same (Z := fun k => z <+: k.1) _ _ _ ?_ words k hk
      intro k hk
      rw [ReplayOwed.emit_obj, ReplayOwed.emit_obj]
      exact (S.fresh k hk).1
    · unfold Machine.walk?
      rw [WalkOrder.claims_walks, WalkOrder.claims_walks, ReplayOwed.emit_walks, ReplayOwed.emit_walks]
      exact (S.fresh k hk).2

/-- A row ends no object's life. -/
theorem row_life (x : Machine P) (s : StrandId) (store : Store) (evs : List RowEvent) (stamp : WindowStamp) :
    OtherStep.Life x (x.afterStampedRow s store evs stamp) := by
  intro k
  refine progress_of ?_
  simp only [Machine.afterStampedRow_eq]
  rw [claims_life, ReplayOwed.emit_obj]
  rfl

end ReplayKeep
end Kernel

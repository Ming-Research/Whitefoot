module

public import Whitefoot.CallProof.OutsideKept
public import Whitefoot.ConcurrencyProof.SerialJoins
public import Whitefoot.ConcurrencyProof.SerialMemberStart
public import Whitefoot.DescribeStatements
public import Whitefoot.EntryReturnStatements
public import Whitefoot.OwnProofs.FirstAccess
public import Whitefoot.OwnProofs.StrandLocal

/-!
# Replaying a body call beside a vacated destination [OP-12]

The store of the caller retains the old value of a destination until the
result is installed. The callee runs with that destination empty. Replay
each write in the former store. Clearing the destinations afterwards gives
the same root as in the machine. The argument compares shapes at every
path, so a write to a sibling of a vacated field is allowed.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open CallProof
open FrameStep (Edits)
open WritesUnder (Under)

variable {a b t u : Store} {r : Root} {p q : Place} {ps : List Place} {w : Option Held}

/-- Emptying can fail to find a part only if there is no value there. -/
private theorem cleared (a : Store) (p : Place) : ((a.put p none).getD a).get? p = none := by
  cases put : a.put p none with
  | some t => exact StateProof.get?_put_self put
  | none =>
    change a.get? p = none
    cases get : a.get? p with
    | none => rfl
    | some x =>
      obtain ⟨_, h⟩ := FirstAccess.put_none (s := a) (q := p) (by simp [Store.holds, get])
      rw [put] at h
      cases h

theorem shape_emptied (q : Place) : ∀ (ps : List Place) (a : Store),
    ((a.emptied ps).get? q).map Held.shape =
      if ps.any (fun d => d.covers q) then none else (a.get? q).map Held.shape
  | [], _ => rfl
  | p :: ps, a => by
    let t := (a.put p none).getD a
    rw [show a.emptied (p :: ps) = t.emptied ps from rfl, shape_emptied, List.any_cons]
    cases hit : p.covers q with
    | true =>
      obtain ⟨root, d, path⟩ := ov_covers_iff.mp hit
      have eq : q = ⟨p.root, p.path ++ d⟩ := by rw [path, ← root]
      have empty : t.get? q = none := by
        rw [eq, StorePut.get?_append, show t.get? p = none from cleared _ _]
        cases d <;> rfl
      simp [empty]
    | false =>
      have same : (t.get? q).map Held.shape = (a.get? q).map Held.shape := by
        unfold t
        cases put : a.put p none with
        | none => rfl
        | some b => exact PlaceFrame.put_held put (by rw [hit]; decide)
      simp only [same, Bool.false_or]

private theorem emptied_root (same : a.root? r = b.root? r) (ps : List Place) :
    (a.emptied ps).root? r = (b.emptied ps).root? r := by
  change (a.emptied ps).get? ⟨r, []⟩ = (b.emptied ps).get? ⟨r, []⟩
  apply PlaceFrame.lookup_of_shapes
  intro q below
  have root : q.root = r := (ov_covers_iff.mp below).1
  rw [shape_emptied, shape_emptied, FrameStep.get?_of_root (q := q) (t := b) (t' := a) (by rw [root, same])]

private theorem emptied_acts : ∀ (ps : List Place) (a : Store), (a.emptied ps).acts = a.acts
  | [], _ => rfl
  | p :: ps, a => by
    change (((a.put p none).getD a).emptied ps).acts = a.acts
    rw [emptied_acts]
    cases put : a.put p none with
    | none => rfl
    | some b => exact FrameStep.put_acts put

/-- On entry to the body the machine has already taken the old values
of the destinations in `ps`. Comparing shapes includes their strict
ancestors. Every descendant of an empty destination is absent. -/
theorem emptied_same {Z : Root → Prop}
    (empty : ∀ d ∈ ps, t.get? d = none)
    (shapes : ∀ q : Place, Z q.root → (∀ d ∈ ps, d.covers q = false) →
      (a.get? q).map Held.shape = (t.get? q).map Held.shape)
    (acts : ∀ x n, Z (.binding x n) → (x ∈ a.acts ↔ x ∈ t.acts)) :
    StrandLocal.SameOn Z t (a.emptied ps) := by
  constructor
  · intro r hr
    change (a.emptied ps).get? ⟨r, []⟩ = t.get? ⟨r, []⟩
    apply PlaceFrame.lookup_of_shapes
    intro q below
    rw [shape_emptied]
    split
    · rename_i hit
      obtain ⟨d, hd, covers⟩ := List.any_eq_true.mp hit
      obtain ⟨root, path, eq⟩ := ov_covers_iff.mp covers
      have at_ : q = ⟨d.root, d.path ++ path⟩ := by rw [eq, ← root]
      rw [at_, StorePut.get?_append, empty d hd]
      cases path <;> rfl
    · rename_i miss
      have root : q.root = r := (ov_covers_iff.mp below).1
      exact shapes q (root.symm ▸ hr) fun d hd =>
        Bool.eq_false_iff.mpr fun hit => miss (List.any_eq_true.mpr ⟨d, hd, hit⟩)
  · intro x n hn
    rw [emptied_acts]
    exact acts x n hn

/-- Beginning the activation adds precisely the bindings excluded by
`KeptRoot`. The comparison starts from the caller's argument arrival. -/
theorem after_arguments {s : StrandId} {held : List ObjId} {act : ActId}
    {P : Type} {entry resume : P} {args : List (String × Held)} {dests : List Place}
    (shapes : ∀ q : Place, (∀ d ∈ dests, t.get? d = none → d.covers q = false) →
      (a.get? q).map Held.shape = (t.get? q).map Held.shape)
    (acts : ∀ x, x ∈ a.acts ↔ x ∈ t.acts) :
    StrandLocal.SameOn (KeptRoot s held act) (bindArgs t act args)
      (a.emptied ((Control.call entry args dests resume).vacated t)) := by
  have same := emptied_same (a := a) (t := t) (Z := KeptRoot s held act)
    (ps := (Control.call entry args dests resume).vacated t)
    (fun d hd => Option.isNone_iff_eq_none.mp (List.mem_filter.mp hd).2)
    (fun q _ free => shapes q fun d hd gone => free d (List.mem_filter.mpr ⟨hd, by rw [gone]; rfl⟩))
    (fun x _ _ => acts x)
  obtain ⟨active, roots⟩ := FrameStep.bindArgs_roots t act args
  refine ⟨fun r hr => (same.root r hr).trans (roots r hr.2).symm, ?_⟩
  intro x n hn
  have ne : x ≠ act := fun eq => hn.2 n (congrArg (fun y => Root.binding y n) eq)
  rw [active, List.mem_cons, same.act x n hn, or_iff_right ne]

private theorem beside (q : Place) : ∀ (ps : List Place) (a : Store), (∀ p ∈ ps, p.overlaps q = false) →
    StorePut.Agrees a (a.emptied ps) q
  | [], a, _ => StorePut.Agrees.refl a q
  | p :: ps, a, apart => by
    let t := (a.put p none).getD a
    have step : StorePut.Agrees a t q := by
      unfold t
      cases put : a.put p none with
      | none => exact StorePut.Agrees.refl a q
      | some b => exact StorePut.Agrees.apart put (apart p List.mem_cons_self)
    exact step.compose (beside q ps t fun d hd => apart d (List.mem_cons_of_mem _ hd))

/-- A write beside all the empty places gives the same root whichever
order it and the emptying take. -/
private theorem replay_put (live : a.rootExists p.root = true)
    (apart : ∀ d ∈ ps, d.overlaps p = false) (put : (a.emptied ps).put p w = some u) :
    ∃ b, a.put p w = some b ∧ (b.emptied ps).root? p.root = u.root? p.root := by
  have exists_ := SerialMemberStart.exists_of_put
    ((ReplayEdits.rootExists_acts (emptied_acts ps a) p.root).trans live) put
  obtain ⟨b, written⟩ := (beside p ps a apart).putDefined exists_ put
  refine ⟨b, written, ?_⟩
  change (b.emptied ps).get? ⟨p.root, []⟩ = u.get? ⟨p.root, []⟩
  apply PlaceFrame.lookup_of_shapes
  intro q _
  by_cases hit : p.covers q = true
  · obtain ⟨root, d, path⟩ := ov_covers_iff.mp hit
    have eq : q = ⟨p.root, p.path ++ d⟩ := by rw [path, ← root]
    have same := StorePut.below_of ((StateProof.get?_put_self written).trans
      (StateProof.get?_put_self put).symm) d
    rw [← eq] at same
    rw [← (beside p ps b apart).1.2 q hit, same]
  · rw [PlaceFrame.put_held put hit, shape_emptied, shape_emptied, PlaceFrame.put_held written hit]

/-- Lift the machine's edits at one root through the clearing of the
destinations. The intermediate stores in `Edits` constrain just this root. -/
theorem replay_edits {D : Place → Prop} (away : ∀ d, D d → ∀ x ∈ ps, x.overlaps d = false)
    (edits : Edits (Under D) r (a.emptied ps) t) :
    ∃ b, Edits (Under D) r a b ∧ (b.emptied ps).root? r = t.root? r := by
  induction edits with
  | refl => exact ⟨a, .refl, rfl⟩
  | same _ eq ih =>
    obtain ⟨b, h, same⟩ := ih
    exact ⟨b, h, same.trans eq.symm⟩
  | @put t u p w _ allowed root put ih =>
    obtain ⟨b, h, same⟩ := ih
    obtain ⟨d, hd, covers⟩ := allowed
    -- The lists of active frames in the intermediate stores are immaterial
    -- to a put. Supply the binding's activation for the place-existence test.
    let b' : Store := { b with acts := match p.root with | .binding act _ => [act] | _ => [] }
    have live : b'.rootExists p.root = true := by
      unfold b'
      cases p.root <;> simp [Store.rootExists]
    have eq : (b'.emptied ps).root? p.root = t.root? p.root := by
      rw [root]
      exact (emptied_root (a := b') (b := b) (r := r) rfl ps).trans same
    obtain ⟨v, rfl, put'⟩ := SerialJoins.put_like eq put
    obtain ⟨c, wrote, after⟩ := replay_put live (fun x hx =>
      ov_apart_of_covers (away d hd x hx) (ov_covers_refl x) covers) put'
    refine ⟨c, .put (.same h (t := b) (u := b') rfl) ⟨d, hd, covers⟩ root wrote, ?_⟩
    rw [← root, after, Store.root?_setRoot_self, Store.root?_setRoot_self]

variable {D : Place → Prop} {Z : Root → Prop}

private theorem replay_roots (away : ∀ d, D d → ∀ x ∈ ps, x.overlaps d = false)
    (edits : KeptOutside Z D (a.emptied ps) t) (rs : List Root) :
    ∃ b, KeptOutside (fun _ => True) D a b ∧ b.acts = t.acts ∧
      (∀ r ∈ rs, Z r → (b.emptied ps).root? r = t.root? r) ∧ ∀ r, r ∉ rs → b.root? r = a.root? r := by
  induction rs with
  | nil =>
    exact ⟨{ a with acts := t.acts }, fun _ _ => .same .refl rfl, rfl,
      fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl⟩
  | cons r rs ih =>
    obtain ⟨b, all, acts, kept, rest⟩ := ih
    by_cases hz : Z r
    · obtain ⟨v, replayed, after⟩ := replay_edits away (edits r hz)
      let b' := b.setRoot r (v.root? r)
      have here : b'.root? r = v.root? r := Store.root?_setRoot_self _ _ _
      have other : ∀ q, q ≠ r → b'.root? q = b.root? q := fun _ ne => Store.root?_setRoot_other _ _ ne
      refine ⟨b', ?_, (FrameStep.setRoot_acts _ _ _).trans acts, ?_, ?_⟩
      · intro q _
        by_cases eq : q = r
        · subst q
          exact .same replayed here
        · exact .same (all q trivial) (other q eq)
      · intro q mem hq
        by_cases eq : q = r
        · subst q
          exact (emptied_root here ps).trans after
        · exact (emptied_root (other q eq) ps).trans (kept q ((List.mem_cons.mp mem).resolve_left eq) hq)
      · intro q out
        have ne : q ≠ r := fun eq => out (List.mem_cons.mpr (.inl eq))
        exact (other q ne).trans (rest q fun hq => out (List.mem_cons_of_mem r hq))
    · refine ⟨b, all, acts, ?_, fun q out => rest q fun hq => out (List.mem_cons_of_mem r hq)⟩
      intro q mem hq
      exact kept q ((List.mem_cons.mp mem).resolve_left fun eq => hz (eq ▸ hq)) hq

/-- Reconstruct the caller's store on all readable roots at once. At other
roots, including the callee's bindings, retain the caller's original values. -/
theorem restore (away : ∀ d, D d → ∀ x ∈ ps, x.overlaps d = false)
    (edits : KeptOutside Z D (a.emptied ps) t) :
    ∃ b, KeptOutside (fun _ => True) D a b ∧ StrandLocal.SameOn Z t (b.emptied ps) := by
  let rs := (a.emptied ps).roots.map Prod.fst ++ t.roots.map Prod.fst
  obtain ⟨b, all, acts, kept, rest⟩ := replay_roots away edits rs
  refine ⟨b, all, ?_, ?_⟩
  · intro r hz
    by_cases mem : r ∈ rs
    · exact kept r mem hz
    rw [emptied_root (rest r mem) ps]
    have absent : ∀ s : Store, (∀ v, (r, v) ∈ s.roots → r ∈ rs) → s.root? r = none := by
      intro s inside
      cases get : s.root? r with
      | none => rfl
      | some x => exact (mem (inside x (StrandLocal.mem_of_root? get))).elim
    exact (absent (a.emptied ps) fun v hv => List.mem_append_left _ (List.mem_map.mpr ⟨(r, v), hv, rfl⟩)).trans
      (absent t fun v hv => List.mem_append_right _ (List.mem_map.mpr ⟨(r, v), hv, rfl⟩)).symm
  · intro act name _
    rw [emptied_acts, acts]

/-- The reconstructed store can serve all valuations of the caller. If
a second cover accounts for the same execution, replaying under that
cover gives the same content at each readable root. -/
theorem restore_cover {B : Place → Prop} (away : ∀ d, D d → ∀ x ∈ ps, x.overlaps d = false)
    (replayed : KeptOutside (fun _ => True) D a b) (kept : StrandLocal.SameOn Z t (b.emptied ps))
    (inside : ∀ d, D d → Z d.root) (off : ∀ d, B d → ∀ x ∈ ps, x.overlaps d = false)
    (edits : KeptOutside Z B (a.emptied ps) t) : KeptOutside (fun _ => True) B a b := by
  intro r _
  by_cases hz : Z r
  · obtain ⟨v, ev, same⟩ := replay_edits off (edits r hz)
    refine .same ev ?_
    change b.get? ⟨r, []⟩ = v.get? ⟨r, []⟩
    apply PlaceFrame.lookup_of_shapes
    intro q below
    have root : q.root = r := (ov_covers_iff.mp below).1
    cases hit : ps.any (fun x => x.covers q) with
    | true =>
      obtain ⟨x, hx, over⟩ := List.any_eq_true.mp hit
      have untouched : ∀ {F : Place → Prop} {s : Store},
          (∀ d, F d → ∀ y ∈ ps, y.overlaps d = false) → Edits (Under F) r a s → s.get? q = a.get? q := by
        intro F s clear writes
        apply Classical.byContradiction
        intro ne
        obtain ⟨p, _, ⟨d, hd, cover⟩, meet⟩ := writes.changes root ne
        have apart := ov_apart_of_covers (clear d hd x hx) over cover
        have reverse : p.overlaps q = false := by
          rw [Place.overlaps, Bool.or_comm]
          exact apart
        exact Bool.false_ne_true (reverse.symm.trans meet)
      rw [untouched away (replayed r trivial), untouched off ev]
    | false =>
      have eq := FrameStep.get?_of_root (q := q) (t := v.emptied ps) (t' := b.emptied ps)
        (by rw [root, kept.root r hz, same])
      have shape := congrArg (Option.map Held.shape) eq
      simpa only [shape_emptied, hit, Bool.false_eq_true, ↓reduceIte] using shape
  · refine .same .refl ?_
    apply Classical.byContradiction
    intro ne
    have changed : b.get? ⟨r, []⟩ ≠ a.get? ⟨r, []⟩ := ne
    obtain ⟨p, _, ⟨d, hd, over⟩, meet⟩ := (replayed r trivial).changes rfl changed
    have eq : p.root = r := Classical.byContradiction fun other =>
      Bool.false_ne_true ((ov_overlaps_of_root (x := p) (y := ⟨r, []⟩) other).symm.trans meet)
    exact hz (((ov_covers_iff.mp over).1.symm.trans eq) ▸ inside d hd)

end Kernel.DescribeProof.Returns

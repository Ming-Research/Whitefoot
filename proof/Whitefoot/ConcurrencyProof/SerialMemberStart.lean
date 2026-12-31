module

public import Whitefoot.ConcurrencyProof.SerialMember
public import Whitefoot.ConcurrencyProof.SerialFirst
public import Whitefoot.ConcurrencyProof.SerialBeside
public import Whitefoot.ConcurrencyProof.JoinAvailable
public import Whitefoot.ConcurrencyProof.JoinStorage
public import Whitefoot.ConcurrencyProof.JoinCopies

/-!
# Where a step of the running member starts

`act_kept`: an activation of an origin above a member that has not completed,
on the member's side of each context, is there as long as the member runs, for
the strand that runs in that origin waits under the member. So each cell of an
open site exists (`cell_live`), and the starter's store lies beside that of the
run `LevelSite.varied` before the member's step (`beside_start`), from which
each edit of the step keeps it (`SerialBeside`).
-/

@[expose] public section


namespace Kernel.SerialMemberStart

open SerialSites SerialMember Lineage

section kept
variable {C P : Type} [Code C P] {c : C} {env : Env} {last u : Machine P} {t v : Strand P}

/-- Between a strand that takes a step and one below it that has not completed
there is a context. -/
theorem guarded (h : Lineage.State c env last u) (gt : u.strand? t.id = some t)
    (clear : ∀ js cells next, t.mode = .joining js cells next → t.pending = [] → Clear u js)
    (gv : u.strand? v.id = some v) (lv : v.completed = false) :
    t.id <+: v.id → t.id ≠ v.id → ∃ z, IsContext u z ∧ z <+: v.id ∧ ¬ z <+: t.id := by
  refine h.climb (fun v => t.id <+: v.id → t.id ≠ v.id →
    ∃ z, IsContext u z ∧ z <+: v.id ∧ ¬ z <+: t.id) ?_ ?_ v gv lv
  · intro v hv _ ctx pre ne
    exact ⟨v.id, ⟨v, hv, ctx⟩, self _, fun back => ne (equal pre (lengthLe back))⟩
  · intro v hv live _ b p js _ _ wait ih pre ne
    have ok := h.get wait.lookup
    have up := ((wait.edge ok).parent ok.owner ⟨_, gt⟩ pre).resolve_right ne
    by_cases same : t.id = p.id
    · have here := wait.atParent
      rw [← same, gt] at here
      cases Option.some.inj here
      exact absurd ⟨v, hv, live⟩ (clear _ _ _ wait.mode wait.pending _ wait.listed)
    · obtain ⟨z, ctx, sub, off⟩ := ih up same
      exact ⟨z, ctx, chain sub (wait.above ok).1, off⟩

/-- A strand above one that has not completed, on its side of each context, has
not completed either. -/
theorem above_active (h : Lineage.State c env last u) {b : StrandId} (present : Present u b)
    (gv : u.strand? v.id = some v) (lv : v.completed = false) :
    b <+: v.id → (∀ z, IsContext u z → z <+: v.id → z <+: b) → Active u b := by
  refine h.climb (fun v => b <+: v.id → (∀ z, IsContext u z → z <+: v.id → z <+: b) → Active u b) ?_ ?_ v gv lv
  · intro v hv live ctx pre side
    have eq : b = v.id := equal pre (lengthLe (side _ ⟨v, hv, ctx⟩ (self _)))
    rw [eq]
    exact ⟨v, hv, live⟩
  · intro v hv live _ _ p js _ _ wait ih pre side
    have ok := h.get wait.lookup
    rcases (wait.edge ok).parent ok.owner present pre with up | eq
    · exact ih up fun z hz sub => side z hz (chain sub (wait.above ok).1)
    · rw [eq]
      exact ⟨v, hv, live⟩

/-- An activation of an origin above a strand that has not completed, on its
side of each context, stays as long as the strand runs. -/
theorem act_kept (steps : Preserves c env last) {y : StrandId} {a : ActId} (under : a.1 <+: y)
    (short : a.1.length < y.length) : ∀ {u n : Machine P}, Reaches c env u n →
      Reaches c env (Machine.start c) u → Reaches c env n last → Active n y →
      (∀ z, IsContext n z → z <+: y → z <+: a.1) → Present u y → a ∈ u.store.acts → a ∈ n.store.acts := by
  intro u n path
  induction path with
  | refl => exact fun _ _ _ _ _ h => h
  | step u v n src move rest ih =>
    intro before after active side present here
    have tail := append rest after
    have state := steps.state ⟨before, .step _ _ _ src move tail⟩
    have adv := steps u v src before move tail state
    have span := (steps.interval (before.tail move) adv.state rest after).2
    have whole : Span u n := adv.toProgress.thenSpan span
    obtain ⟨t, ht⟩ := present
    have lt : t.completed = false := whole.live ht active
    have tid : t.id = y := foundId ht
    obtain ⟨t', ht', _⟩ := adv.strand _ _ ht
    have side' : ∀ z, IsContext u z → z <+: t.id → z <+: a.1 := by
      rintro z ⟨d, hd, free⟩ sub
      obtain ⟨e, he, keep⟩ := whole.strand z d hd
      exact side z ⟨e, he, keep.member.trans free⟩ (tid ▸ sub)
    refine ih (before.tail move) after active side ⟨t', ht'⟩ ?_
    obtain ⟨ids, _, changes, kids, clear⟩ := adv.locality
    rcases changes a with same | org | joined | ⟨len, fresh⟩
    · exact same.mp here
    · exfalso
      obtain ⟨w, hw, _, waits⟩ := adv.stepping
      have wid : w.id = src.concerns := foundId hw
      have own := (state.get hw).owner
      have eq : u.originOf src.concerns = w.origin := by simp [Machine.originOf, hw]
      rw [eq] at org
      have pre : w.id <+: t.id := by
        rw [tid]
        exact chain own.under (org ▸ under)
      have ne : w.id ≠ t.id := by
        intro e
        have le := lengthLe own.under
        rw [e, tid, ← org] at le
        omega
      obtain ⟨z, ctx, sub, off⟩ := guarded state (lookupSelf hw) waits (lookupSelf ht) lt pre ne
      have ⟨d, hd, _⟩ := ctx
      exact off (own.longest z ⟨d, hd⟩ (org ▸ side' z ctx sub))
    · exact absurd (above_active state (kids _ joined).1 (lookupSelf ht) lt (tid.symm ▸ under) side')
        (clear _ joined)
    · have used : Reserved u a.1 := ((FrameStep.inv_reaches before (FrameStep.inv_start c)).acts a here).2
      exact absurd (self a.1) (used.excludes fresh)

/-! ## The launch keeps the activations -/

theorem started_keeps {s o : StrandId} {site : Nat} {cells : List Cell} {r : StrandReach} {a : ActId} :
    ∀ (es : List (P × List (String × Held))) (m : Machine P) (k : Nat), a ∈ m.store.acts →
      a ∈ (startMembers m s o site cells r k es).1.store.acts
  | [], _, _, h => h
  | (e, args) :: rest, m, k, h => by
    rw [startMembers_cons]
    exact started_keeps rest _ _ (by
      rw [StrandOrigins.startNext_acts]
      exact List.mem_cons_of_mem _ h)

theorem launch_keeps {b : MemberSite P} {n : Machine P} (occ : b.Occurs c env n) {a : ActId}
    (h : a ∈ b.store.acts) : a ∈ b.start.store.acts := by
  obtain ⟨base, store, _, _, _, _, eq, _⟩ := JoinProtection.launchStep occ
  rw [eq]
  exact started_keeps _ _ _ (by rw [store]; exact h)

end kept

/-! ## Writes of the cells -/

section fill
variable {s s' t : Store} {p : Place} {h : Option Held}

/-- A place takes the value it holds. -/
theorem held_takes {w : Owned} (get : s.get? p = some (.owned w)) : s.takesAt p w = true := by
  obtain ⟨r, path⟩ := p
  rcases rel_nil_or_snoc path with h | ⟨q, i, h⟩
  · subst path
    simp [Store.takesAt, Store.selectsEntry]
  · subst path
    by_cases keyed : ∃ e, s.get? ⟨r, q⟩ = some (.owned (.keyed e))
    case neg =>
      have none : keyedRead (s.get? ⟨r, q⟩) = none := by
        unfold keyedRead
        split
        · exact (keyed ⟨_, by assumption⟩).elim
        · rfl
      simp [Store.takesAt, Store.selectsEntry, none]
    obtain ⟨entries, parent⟩ := keyed
    obtain ⟨old, root, above⟩ := rel_get?_owned parent
    obtain ⟨old', root', here⟩ := rel_get?_owned get
    obtain rfl : old = old' := by simpa using root.symm.trans root'
    rw [PlaceFrame.at?_append, above] at here
    have read : entries.get i = some w := by
      have part : (Owned.keyed entries).at? [i] = some w := here
      simp only [Owned.at?] at part
      split at part
      · rename_i w' eq
        rw [eq, part]
      · cases part
    have packs : (Sparse.pack entries.numbers i (some w)).isSome = true := by
      rw [← read, Sparse.get, Sparse.pack_unpack]
      rfl
    simp [Store.takesAt, Store.selectsEntry, parent, keyedRead, packs]

/-- What one store holds at a place can be put there in another, where the
place exists and both tell alike whether it is a map's entry. -/
theorem put_held (live : s.placeExists p = true) (entry : s.selectsEntry p = t.selectsEntry p) :
    (s.put p (t.get? p)).isSome = true := by
  obtain ⟨r, l⟩ := p
  cases l with
  | nil =>
    rw [Store.put_root]
    rfl
  | cons i l =>
    obtain ⟨y, get⟩ : ∃ y : Option Owned, t.get? ⟨r, i :: l⟩ = y.map Held.owned := by
      cases root : t.root? r with
      | none => exact ⟨none, by simp [Store.get?, root]⟩
      | some hd =>
        cases hd with
        | owned v => exact ⟨v.at? (i :: l), by simp [Store.get?, root]⟩
        | _ => exact ⟨none, by simp [Store.get?, root]⟩
    rw [get]
    obtain ⟨_, put⟩ := StorePut.putDefined (x := y) live fun w here => by
      rw [here] at get
      simp only [Store.takesAt, entry]
      exact held_takes get
    rw [put]
    rfl

/-- What a write left at a place can be written there again. -/
theorem put_again (live : s.placeExists p = true) (put : s.put p h = some s') : (s'.put p h).isSome = true := by
  have again := put_held (s := s') (t := s') (p := p)
    ((PlaceFrame.put_exists_of_not_above put fun _ => Nat.le_refl _).trans live) rfl
  rwa [StateProof.get?_put_self put] at again

/-- A place a write succeeds at exists, where its root does. -/
theorem exists_of_put (live : s.rootExists p.root = true) (put : s.put p h = some s') :
    s.placeExists p = true := by
  obtain ⟨r, l⟩ := p
  rcases rel_nil_or_snoc l with rfl | ⟨q, i, rfl⟩
  · rw [JoinStorage.exists_root]
    exact live
  · obtain ⟨j, k, eq⟩ : ∃ j k, q ++ [i] = j :: k := by cases q <;> exact ⟨_, _, rfl⟩
    rw [eq] at put
    obtain ⟨v, v', y, hv, _, edit, _⟩ := StorePut.putPart put
    rw [← eq] at edit
    obtain ⟨c, at', part⟩ := (StateProof.setAt_isSome q v i y).mp (by rw [edit]; rfl)
    have get : s.get? ⟨r, q⟩ = some (.owned c) := by
      rw [PlaceFrame.get?_root_owned hv, at']
      rfl
    cases c with
    | agg heap tag ps =>
      exact StorePut.slotExists live get (by simpa [Owned.setAt, StateProof.set?_isSome] using part)
    | keyed e => exact StorePut.keyExists live get
    | _ => simp [Owned.setAt] at part

variable {α : Type} {to : α → Place} {v : α → Option Held}

/-- A place apart from another covers no place under it. -/
theorem uncovered {x q p : Place} (apart : x.overlaps q = false) (cover : q.covers p = true) :
    x.covers p = false := by
  cases hit : x.covers p with
  | false => rfl
  | true =>
    have off := ov_apart_of_covers apart (ov_covers_refl _) cover
    rw [ReplayKeep.overlaps_of_covers hit] at off
    cases off

/-- Writes apart from a place leave it as it was. -/
theorem fold_apart (l : List α) (s : Store) (off : ∀ c ∈ l, (to c).overlaps p = false) :
    PlaceAgrees s (l.foldl (fun s c => putAt s (to c) (v c)) s) p :=
  PlaceFrame.observe_agrees _ _ _ fun _ cover =>
    (fold_observe (to := to) (v := v) l s fun c hc => uncovered (off c hc) cover).symm

/-- Writes of a list at the same place or at places apart, each of which
succeeds alone, leave each place with what was written there. -/
theorem fold_filled : ∀ (l : List α) (s : Store),
    (∀ c ∈ l, ∀ d ∈ l, c ≠ d → (to c).overlaps (to d) = false) →
    (∀ c ∈ l, (s.put (to c) (v c)).isSome = true ∧ s.placeExists (to c) = true) →
    ∀ c ∈ l, (l.foldl (fun s c => putAt s (to c) (v c)) s).placeExists (to c) = true ∧
      (l.foldl (fun s c => putAt s (to c) (v c)) s).get? (to c) = v c
  | [], _, _, _, _, h => by cases h
  | c :: l, s, apart, puts, d, hd => by
    obtain ⟨some_, live⟩ := puts c List.mem_cons_self
    obtain ⟨t, put⟩ := Option.isSome_iff_exists.mp some_
    have first : putAt s (to c) (v c) = t := by
      unfold putAt
      rw [put]
      rfl
    rw [List.foldl_cons, first]
    by_cases more : d ∈ l
    case neg =>
      obtain rfl : d = c := (List.mem_cons.mp hd).resolve_right more
      have keep := fold_apart (v := v) (p := to d) l t fun e he => apart e (List.mem_cons_of_mem _ he) d hd
        fun eq => more (eq ▸ he)
      rw [← keep.1, ← keep.2 _ (ov_covers_refl _), StateProof.get?_put_self put]
      exact ⟨(PlaceFrame.put_exists_of_not_above put fun _ => Nat.le_refl _).trans live, rfl⟩
    case pos =>
      refine fold_filled l t (fun a ha b hb => apart a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
        (fun e he => ?_) d more
      by_cases eq : e = c
      · rw [eq]
        exact ⟨put_again live put, (PlaceFrame.put_exists_of_not_above put fun _ => Nat.le_refl _).trans live⟩
      obtain ⟨some_, live⟩ := puts e (List.mem_cons_of_mem _ he)
      obtain ⟨_, put'⟩ := Option.isSome_iff_exists.mp some_
      have same := StorePut.Agrees.apart put (apart c List.mem_cons_self e (List.mem_cons_of_mem _ he) (Ne.symm eq))
      obtain ⟨_, put''⟩ := StorePut.Agrees.putDefined (s := t) (t := s)
        ⟨StorePut.agrees_symm same.1, same.2.symm⟩ live put'
      exact ⟨by rw [put'']; rfl, same.1.1.symm.trans live⟩

end fill

/-! ## The start of the member's step -/

section start
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : CellDomain} {L : Nat}
  {m n : Machine P} {os : List (LevelSite P)} {o : LevelSite P} {x y st : Strand P} {later : List (Strand P)}
  {k : MemberKey}

theorem state (h : Runner c env J T L n os o x st k) :
    Lineage.State c (env.below (L + 1)) n n :=
  h.stage.all.state h.stage.reach h.stage.live

/-- The binding of a part the site is compared at is of an origin above the
starter's. -/
theorem cell_above (h : Runner c env J T L n os o x st k) {cl : CellPart} (hc : cl ∈ o.parts)
    {a : ActId} {name : String} (root : (o.site.starter.reached cl.cell).root = .binding a name) :
    a.1 <+: st.origin := by
  have ok := (state h).get h.waiter.look
  obtain ⟨d, hd, _, part⟩ := (h.waiter.inside cl hc).mem
  have base : Lineage.Local st.origin d.places.toPlace := (ok.joining _ _ _ h.waiter.mode).2 d hd
  refine ((base.part part).redirect ok.safe) a name ?_
  show (cl.cell.redirectBy st.reach.redirect).root = _
  rw [h.waiter.redirect]
  exact root

/-- No cell is in a binding below a member of the site. -/
theorem cell_off (h : Runner c env J T L n os o x st k) {cl : CellPart} (hc : cl ∈ o.parts)
    {a : ActId} {name : String} (root : (o.site.starter.reached cl.cell).root = .binding a name)
    {z : StrandId} (hz : z ∈ o.ids) : ¬ z <+: a.1 := by
  intro pre
  obtain ⟨i, eq⟩ := h.waiter.members z hz
  have le := lengthLe (chain pre (cell_above h hc root))
  rw [eq, List.length_append, List.length_singleton] at le
  omega

theorem facts (h : Runner c env J T L n os o x st k) :
    ∃ (V : Views Q) (den : Denotes Q), MemberFacts c (env.below (L + 1)) J V den T n :=
  h.stage.all n h.stage.reach

theorem near (h : Runner c env J T L n os o x st k) :
    SerialBeside.Near o.site o.parts x.id (· ∈ x.activations) where
  inside := h.waiter.inside
  apart := by
    obtain ⟨_, _, facts⟩ := facts h
    exact fun X hX Y hY => (facts.sites o.site h.site.launch).1.1 X Y (h.site.used X hX) (h.site.used Y hY)
  cells := fun _ hc _ _ root => cell_off h hc root h.listed
  under := fun a ha => h.known.own x.id h.listed x h.look a ha

/-- A store the member `z` starts from alone where each of the chosen parts
holds in its copy what `s` holds at the part: the launch's with other copies of
`z`'s. -/
structure StartFrom (T : CellDomain) (b : MemberSite P) (parts : List CellPart) (z : StrandId)
    (s t : Store) : Prop where
  legal : b.CopyStarts T z t
  values : ∀ X ∈ parts, t.get? (X.copy (z, 0)) = s.get? (b.starter.reached X.cell)
  others : ∀ r, (∀ j, r ≠ (copyPlace (z, 0) j).root) → t.root? r = b.start.store.root? r

/-- A member has such a start, where the chosen parts hold what a copy may start
from: every other element of a family starts as at the launch. -/
theorem start_from {b : MemberSite P} {V : Views Q} {den : Denotes Q} {z : StrandId} {k : MemberKey}
    (facts : MemberFacts c env J V den T n) (occ : b.Occurs c env n) (starts : b.Starts z k)
    {parts : List CellPart} (inside : ∀ X ∈ parts, X.In b.cells)
    (whole : ∀ X : CellPart, X.In b.cells → X.sub = [] → X ∈ parts) {s : Store}
    (values : ∀ X ∈ parts, X.family.Starts (T X) (s.get? (b.starter.reached X.cell)) ∧
      (s.get? (b.starter.reached X.cell) = none ∨
        ∃ w, s.get? (b.starter.reached X.cell) = some (.owned w) ∧ T X w)) :
    ∃ t, StartFrom T b parts z s t := by
  have chosen : ∀ X : CellPart, X.In b.cells → X.sub = [] ∨ X ∈ parts → X ∈ parts := fun X hX how =>
    how.elim (whole X hX) id
  obtain ⟨init, copies⟩ := Segments.vary (z := z) (used := parts)
    (value := fun X => s.get? (b.starter.reached X.cell))
    (fun i cl at_ => JoinProtection.copyRoot facts.faithful.names occ starts at_)
    ((facts.sites b occ).2 z k starts.2.2.2.2.2.2 starts.2.2.2.2.2.1).1 inside
    fun X hX how => (values X (chosen X hX how)).2.imp id fun ⟨v, eq, _⟩ => ⟨v, eq⟩
  refine ⟨_, ⟨.inr ⟨init, rfl⟩, fun X hX => ?_⟩, fun X hX => (copies X (inside X hX)).1 (.inr hX),
    fun r off => Segments.copyStore_root_other fun j _ => off j⟩
  suffices ok : Segments.Legal (T X) X.family
      ((Segments.copyStore b.start.store z init b.cells.length).get? (X.copy (z, 0))) from
    ⟨ok.1, ok.2, (copies X hX).2.2.imp id fun there => there (List.contains_iff_mem.mpr (born occ starts).2)⟩
  by_cases how : X.sub = [] ∨ X ∈ parts
  · rw [(copies X hX).1 how]
    exact values X (chosen X hX how)
  · obtain ⟨family, free⟩ := not_or.mp how
    rw [(copies X hX).2.1 family free]
    exact Segments.legal_initial (JoinProtection.partLawful facts occ X hX).1

/-- The activation that holds a cell exists while the member runs. -/
theorem cell_live (h : Runner c env J T L n os o x st k) {cl : CellPart} (hc : cl ∈ o.parts)
    {a : ActId} {name : String} (root : (o.site.starter.reached cl.cell).root = .binding a name) :
    a ∈ n.store.acts := by
  obtain ⟨_, _, facts⟩ := facts h
  have occ := h.site.launch
  have target := ((facts.sites o.site occ).1.2 cl (h.site.used cl hc)).2
    { kind := .write, place := cl.cell.redirectBy o.site.starter.reach.redirect }
    (by unfold CellPart.reductionAccesses; dsimp only; cases cl.family <;> simp)
  have place : o.site.store.placeExists (o.site.starter.reached cl.cell) = true :=
    ReplayRows.defined_exists target.2.1
  have live : o.site.store.rootExists (o.site.starter.reached cl.cell).root = true :=
    ((PlaceFrame.exists_iff _ _).mp place).1
  rw [root] at live
  have there : a ∈ o.site.store.acts := List.contains_iff_mem.mp live
  have h' := state h
  have ord := h.stage.all.ordinary h.stage.reach h.stage.live
  obtain ⟨i, eq⟩ := h.waiter.members x.id h.listed
  have up := cell_above h hc root
  refine act_kept (h.stage.all.preserves h.stage.reach h.stage.live) (y := x.id)
    (by rw [eq]; exact chain up ⟨[i], rfl⟩) (by rw [eq]; have := lengthLe up; simp; omega)
    occ.2.2.2.2.2.2.2.2 (occ.1.tail (s := .strand o.site.starter.id) occ.2.2.2.2.2.2.2.1) (.refl _)
    ⟨x, h.look, h.live⟩ ?_ ?_ (launch_keeps occ there)
  · intro z ctx sub
    exact (h.waiter.side h' ord ctx (a := a) (.inr ⟨name, cl, hc, root⟩)).mp
      ((h.waiter.side h' ord ctx (a := (x.id, 0)) (.inl ⟨x.id, h.listed, self _⟩)).mpr sub)
  · obtain ⟨⟨t, ht, _⟩, _⟩ := born occ h.starts
    exact ⟨t, ht⟩

/-- `n` and the run from the launch agree on a binding of the member. -/
theorem own_agrees (h : Runner c env J T L n os o x st k) {a : ActId} (own : x.id <+: a.1)
    (name : String) : PlaceAgrees n.store o.actual.store (Place.binding a name) := by
  obtain ⟨_, _, facts⟩ := facts h
  obtain ⟨t, _, _, agree⟩ := h.position.control
  have hist := memberLineage C P Q c _ J _ _ T n facts x.id k x o.site.start h.taken.1 h.taken.2
    h.stage.live h.look h.live h.position.birth
  exact agree _ trivial (hist.bindingOutside memberPlaceFrame own name)

theorem own_acts (h : Runner c env J T L n os o x st k) {a : ActId} (own : x.id <+: a.1) :
    a ∈ n.store.acts ↔ a ∈ o.varied.store.acts := by
  have same := (own_agrees h own "").1
  rw [show Place.binding a "" = ⟨.binding a "", []⟩ from rfl, JoinStorage.exists_root,
    JoinStorage.exists_root] at same
  have same : n.store.acts.contains a = o.actual.store.acts.contains a := same
  rw [h.twin.acts, ← List.contains_iff_mem, ← List.contains_iff_mem, same]

theorem first_live (h : Runner c env J T L n os o x st k) : (x.id, 0) ∈ n.store.acts := by
  obtain ⟨_, _, facts⟩ := facts h
  exact SerialFirst.first_live facts h.stage.live h.look ((state h).member h.look h.taken) h.live

theorem activations_held (x : Strand P) : x.activations = StrandOrigins.heldOf x.frames x.pending := by
  unfold Strand.activations StrandOrigins.heldOf
  congr 1
  induction x.pending with
  | nil => rfl
  | cons p ps ih => cases p <;> simp [StrandOrigins.dropsOf, ih]

/-- The activations of the members that completed are not the running
member's. -/
theorem not_ended (h : Runner c env J T L n os o x st k) {a : ActId} (own : x.id <+: a.1) :
    a ∉ ended o n := by
  intro mem
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp mem
  have over : w.completed = true := by
    rw [split_eq] at hw
    exact List.all_eq_true.mp List.all_takeWhile w hw
  obtain ⟨hz, look⟩ := split_mem (.inl hw)
  obtain ⟨i, e⟩ := h.waiter.members _ hz
  obtain ⟨j, e'⟩ := h.waiter.members _ h.listed
  have same : x.id = w.id := equal own (by rw [e, e']; simp)
  rw [← same, h.look] at look
  cases look
  rw [h.live] at over
  cases over

/-- The parts of the site put back at the running member. -/
theorem lowered (b : Between c env J T L m n n os) (mem : o ∈ os)
    (first : (o.split n).2 = x :: later) : ∃ q, o.reduced n = some q ∧
      (∀ r, o.region r → m.store.root? r = (o.inPlace x q.store).root? r) ∧
      (∀ a, o.actRegion a → (a ∈ m.store.acts ↔ a ∈ q.store.acts)) := by
  obtain ⟨r, low, roots, acts, _⟩ := b.holds.sites o mem
  obtain ⟨_, q, _, red, rfl⟩ := lower_some.mp low
  refine ⟨q, red, fun x hx => ?_, fun a ha => ?_⟩
  · have := roots x hx
    rw [first] at this
    exact this
  · have := acts a ha
    rw [first] at this
    have eq : (placed o q.store (x :: later)).acts = q.store.acts := placed_acts _ _ _
    exact this.trans (by
      show a ∈ (placed o q.store (x :: later)).acts ↔ _
      rw [eq])

/-- The reductions keep each activation but the first ones of the members that
completed. -/
theorem reduced_acts {q : Machine P} (red : o.reduced n = some q) {a : ActId} :
    a ∈ q.store.acts ↔ a ∈ n.store.acts ∧ a ∉ ended o n := by
  obtain ⟨_, q', _, cells, rfl⟩ := reduced_some.mp red
  rw [StrandOrigins.mem_dropAll, (SerialJoins.changed_cells cells).acts]

/-- A root off the member's bindings was not put back from the run. -/
theorem own_free (h : Runner c env J T L n os o x st k) {r : Root}
    (off : ∀ a name, r = .binding a name → ¬ x.id <+: a.1) : SerialSites.ownRoot x r = false := by
  cases test : SerialSites.ownRoot x r with
  | false => rfl
  | true =>
    exfalso
    cases r with
    | binding a name =>
      exact off a name rfl (h.known.own _ h.listed _ h.look a (List.contains_iff_mem.mp
        (show x.activations.contains a = true from test)))
    | _ => exact absurd test Bool.false_ne_true

/-- A root in no member's first activation is no copy. -/
theorem copy_free {r : Root} (off : ∀ z ∈ o.ids, ∀ name, r ≠ .binding (z, 0) name) : copyRoot o r = false := by
  cases test : copyRoot o r with
  | false => rfl
  | true =>
    exfalso
    cases r with
    | binding a name =>
      obtain ⟨z, i⟩ := a
      cases i with
      | zero =>
        have test : (o.ids.contains z && name.startsWith copyPrefix) = true := test
        exact off z (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp test).1) name rfl
      | succ _ => exact absurd test Bool.false_ne_true
    | _ => exact absurd test Bool.false_ne_true

theorem not_copy (h : Runner c env J T L n os o x st k) {cl : CellPart} (hc : cl ∈ o.parts) :
    copyRoot o (o.site.starter.reached cl.cell).root = false ∧
      SerialSites.ownRoot x (o.site.starter.reached cl.cell).root = false :=
  ⟨copy_free fun _ hz _ root => cell_off h hc root hz (self _),
    own_free h fun _ _ root => cell_off h hc root h.listed⟩

/-- A root of the region that is neither a copy nor the member's holds below
what filling the cells leaves there. -/
theorem lowered_root {q : Machine P} {r : Root}
    (roots : ∀ r, o.region r → m.store.root? r = (o.inPlace x q.store).root? r)
    (acts : ∀ a, o.actRegion a → (a ∈ m.store.acts ↔ a ∈ q.store.acts)) (reg : o.region r)
    (copy : copyRoot o r = false) (own : SerialSites.ownRoot x r = false) :
    m.store.root? r = (filled o x q.store).root? r ∧
      m.store.rootExists r = (filled o x q.store).rootExists r := by
  refine ⟨?_, exists_like fun a name root => ?_⟩
  · rw [roots _ reg, inPlace_root, copy, own]
    simp
  · rw [filled_acts]
    refine acts a ?_
    rw [root] at reg
    exact reg

/-- The root of a cell exists after the reductions. -/
theorem cell_root (h : Runner c env J T L n os o x st k) {q : Machine P} (red : o.reduced n = some q) {cl : CellPart}
    (hc : cl ∈ o.parts) : q.store.rootExists (o.site.starter.reached cl.cell).root = true := by
  cases root : (o.site.starter.reached cl.cell).root with
  | binding a name =>
    refine List.contains_iff_mem.mpr ((reduced_acts red).mpr ⟨cell_live h hc root, fun gone => ?_⟩)
    obtain ⟨z, hz, rfl⟩ := ended_mem gone
    exact cell_off h hc root hz (self _)
  | _ => rfl

/-- The place of each part of the site's cells in the member's copy exists in
the run `varied`. -/
theorem copy_live (h : Runner c env J T L n os o x st k) (first : (o.split n).2 = x :: later) {X : CellPart}
    (hX : X.In o.site.cells) : o.varied.store.placeExists (X.copy (x.id, 0)) = true := by
  obtain ⟨_, _, _, _, legal, _, _, alone, _⟩ := h.site.running x later first
  obtain ⟨_, _, facts⟩ := facts h
  have occ := h.site.launch
  exact Segments.partExists occ (facts.sites o.site occ).2 h.starts (born occ h.starts).2 legal alone hX
    ((own_acts h (a := (x.id, 0)) (self _)).mp (first_live h))

/-- Filling the cells leaves at each part what the run `varied` holds in its
copy. -/
theorem filled_cell (h : Runner c env J T L n os o x st k) (first : (o.split n).2 = x :: later) {q : Machine P}
    (red : o.reduced n = some q) {X : CellPart} (hX : X ∈ o.parts) :
    PlaceProjects (filled o x q.store) (o.site.starter.reached X.cell) o.varied.store (X.copy (x.id, 0)) := by
  obtain ⟨_, _, _, r, _, red', _, _, _, _, puts⟩ := h.site.running x later first
  obtain rfl : q = r := Option.some.inj (red.symm.trans red')
  obtain ⟨there, value⟩ := fold_filled (to := fun X : CellPart => o.site.starter.reached X.cell)
    (v := fun X : CellPart => o.varied.store.get? (X.copy (x.id, 0))) o.parts q.store (near h).apart
    (fun Y hY => by
      have put := puts Y hY
      obtain ⟨_, put'⟩ := Option.isSome_iff_exists.mp put
      exact ⟨put, exists_of_put (cell_root h red hY) put'⟩) X hX
  exact ReplayRows.projects_iff.mpr ⟨there.trans (copy_live h first (h.waiter.inside X hX)).symm, value⟩

/-- Before the member's step the starter's store lies beside that of the run
`varied`. -/
theorem beside_start (h : Runner c env J T L n os o x st k) (b : Between c env J T L m n n os) (mem : o ∈ os)
    (first : (o.split n).2 = x :: later) :
    o.site.Beside o.parts x.id m.store (· ∈ x.activations) [] (fun _ => False) m.store o.varied.store := by
  obtain ⟨q, red, roots, acts⟩ := lowered b mem first
  refine ⟨?_, ?_, ?_, fun _ hx => (List.not_mem_nil hx).elim, fun _ _ _ _ => rfl, fun _ _ => Iff.rfl⟩
  · intro cl hc
    obtain ⟨notCopy, notOwn⟩ := not_copy h hc
    obtain ⟨root, live⟩ := lowered_root roots acts (region_targets ⟨cl, hc, rfl⟩) notCopy notOwn
    exact ReplayEdits.projects_left root live (filled_cell h first red hc)
  · intro a ha
    have own : x.id <+: a.1 := (near h).under a ha
    have there : a ∈ n.store.acts :=
      (StrandOrigins.everyone h.stage.reach x.id x h.look).live a (by rw [← activations_held]; exact ha)
    refine ⟨⟨fun _ => (own_acts h own).mp there, fun _ => (acts a (.inl ⟨x.id, h.listed, own⟩)).mpr
      ((reduced_acts red).mpr ⟨there, not_ended h own⟩)⟩, fun name plain => ?_⟩
    have notCopy : copyRoot o (.binding a name) = false := by
      cases test : copyRoot o (.binding a name) with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨z, i⟩ := a
        cases i with
        | succ _ => cases test
        | zero =>
          have test : (o.ids.contains z && name.startsWith copyPrefix) = true := test
          obtain ⟨hz, pre⟩ := Bool.and_eq_true_iff.mp test
          obtain ⟨i, e⟩ := h.waiter.members _ (List.contains_iff_mem.mp hz)
          obtain ⟨j, e'⟩ := h.waiter.members _ h.listed
          have same : x.id = z := equal own (by rw [e, e']; simp)
          exact plain ⟨by rw [same], pre⟩
    have mine : SerialSites.ownRoot x (.binding a name) = true := List.contains_iff_mem.mpr ha
    rw [roots _ (region_member h.listed own name), inPlace_root, notCopy, mine]
    simp
  · intro r copy
    have test : copyRoot o r = true := by
      cases r with
      | binding a name =>
        obtain ⟨rfl, pre⟩ := copy
        exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr h.listed, pre⟩
      | _ => exact copy.elim
    rw [roots r (region_copy test), inPlace_root, test]
    rfl

end start

end Kernel.SerialMemberStart

module

public import Whitefoot.DescribeProof.Forms.Following
public import Whitefoot.DescribeProof.Forms.Leaving
public import Whitefoot.DescribeProof.Since
public import Whitefoot.RowActsStatements.Forms

/-!
# What a row's end leaves for its edge (part L8, #2025)

A row went on by an edge (`Going`): the edge's first acts lead to an arrival,
and the roots that leave scope end it. The machine after the row holds more and
less than that arrival: the row fills hidden bindings and keeps what only acts
name nowhere (`RowLeaves.beside`), and its strand still owes the release of what
the ended bindings held. The state after the whole edge has none of these roots.
So the two stores agree at every root it is read under (`end_same`), and its
versions follow the machine's (`end_follows`). The state before the roots leave has at each ordinary
root what the moment's store holds (`end_holds`), and the validity of its trace
(`end_valid`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open StateProof StrandLocal DescribeProof OtherSteps

/-! ## Emptied places -/

/-- Stores that agree on roots agree on fewer. -/
theorem sameOn_fewer {Z Z' : Root → Prop} {s t : Store} (h : SameOn Z s t) (fewer : ∀ r, Z' r → Z r) : SameOn Z' s t :=
  ⟨fun r hr => h.root r (fewer r hr), fun a n hn => h.act a n (fewer _ hn)⟩

section Emptied

variable {Z : Root → Prop} {s t : Store}

theorem sameOn_setRoot (h : SameOn Z s t) (r : Root) (w : Option Held) :
    SameOn Z (s.setRoot r w) (t.setRoot r w) := by
  refine ⟨fun q hq => ?_, fun a n hn => ?_⟩
  · by_cases e : q = r
    · rw [e, Store.root?_setRoot_self, Store.root?_setRoot_self]
    · rw [Store.root?_setRoot_other _ _ e, Store.root?_setRoot_other _ _ e]
      exact h.root q hq
  · have acts : ∀ u : Store, (u.setRoot r w).acts = u.acts := fun u => by cases w <;> rfl
    rw [acts, acts]
    exact h.act a n hn

/-- A place under a root `Z` does not name can be emptied. -/
theorem sameOn_empty_off {p : Place} (off : ¬ Z p.root) : SameOn Z s ((s.put p none).getD s) := by
  rw [put_eq]
  cases leftAt (s.root? p.root) p.path none with
  | none => exact .refl s
  | some w =>
    show SameOn Z s (s.setRoot p.root w)
    refine ⟨fun q hq => Store.root?_setRoot_other _ _ fun e => off (e ▸ hq), fun a n _ => ?_⟩
    have acts : (s.setRoot p.root w).acts = s.acts := by cases w <;> rfl
    rw [acts]

theorem sameOn_empty (h : SameOn Z s t) (p : Place) :
    SameOn Z ((s.put p none).getD s) ((t.put p none).getD t) := by
  by_cases on : Z p.root
  · rw [put_eq, put_eq, h.root p.root on]
    cases leftAt (s.root? p.root) p.path none with
    | none => exact h
    | some w => exact sameOn_setRoot h p.root w
  · have back : SameOn Z ((s.put p none).getD s) s :=
      ⟨fun r hr => ((sameOn_empty_off on).root r hr).symm, fun a n hn => ((sameOn_empty_off on).act a n hn).symm⟩
    exact (back.trans h).trans (sameOn_empty_off on)

/-- Of the places to empty, those under roots `Z` does not name can be left. -/
theorem sameOn_emptied {α : Type} (f : α → Place) (keep : α → Bool) : ∀ (l : List α) {s t : Store}, SameOn Z s t →
    (∀ x ∈ l, keep x = false → ¬ Z (f x).root) →
      SameOn Z (s.emptied ((l.filter keep).map f)) (t.emptied (l.map f))
  | [], _, _, h, _ => h
  | x :: l, s, t, h, off => by
    have rest : ∀ y ∈ l, keep y = false → ¬ Z (f y).root := fun y hy => off y (List.mem_cons_of_mem x hy)
    cases kept : keep x with
    | true =>
      rw [List.filter_cons_of_pos kept]
      exact sameOn_emptied f keep l (sameOn_empty h (f x)) rest
    | false =>
      rw [List.filter_cons_of_neg (by rw [kept]; exact Bool.false_ne_true)]
      exact sameOn_emptied f keep l (h.trans (sameOn_empty_off (off x List.mem_cons_self kept))) rest

/-- The places of the consumptions a strand owes. -/
theorem owed_at (r : StrandReach) (gone : List Root) (rel : List (Place × (Owned → List ObjId))) :
    (RowEvent.accesses (owedConsumes r gone rel)).map (·.place) =
      (rel.filter fun x => !gone.contains x.1.root).map fun x => x.1.redirectBy r.redirect := by
  unfold owedConsumes
  generalize (rel.filter fun x => !gone.contains x.1.root) = l
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg (x.1.redirectBy r.redirect :: ·) ih

/-- A store with only the owed consumptions made, and one with every release
made, hold the same but at the bindings that ended. -/
theorem owed_beside {r : StrandReach} (plain : r.redirect = []) {act : ActId} {names : List String} {gone : List Root}
    {rel : List (Place × (Owned → List ObjId))} (ended : ∀ x ∈ gone, x ∈ names.map (Root.binding act)) (t : Store) :
    Beside act names (t.emptied ((RowEvent.accesses (owedConsumes r gone rel)).map (·.place)))
      (t.emptied (rel.map (·.1))) := by
  rw [owed_at, plain]
  refine sameOn_emptied (·.1) _ rel (.refl t) fun x _ out on => ?_
  have there : gone.contains x.1.root = true := by simpa using out
  obtain ⟨n, hn, eq⟩ := List.mem_map.1 (ended _ (List.contains_iff_mem.1 there))
  exact on n hn eq.symm

end Emptied

/-! ## Roots leave the state -/

section Left

variable {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {v : SValuation}

theorem leaves_cover : ∀ (gone : List String) {st : State σ}, CoversUnder σ st a v →
    CoversUnder σ (st.applyAll (gone.map Act.leave)) a v
  | [], _, h => h
  | r :: gone, _, h => leaves_cover gone (leave_covers_at r h)

/-- A root of the function's own is one still after another has left. -/
theorem leave_own {root r : String} (own : st.formal? r = none) : (st.leave root).formal? r = none := by
  by_cases same : r = root
  · rw [formal?_eq, same]
    have known : (st.leave root).known.lookup root = none := RelSubst.lookup_filter_self root st.known
    rw [known, ite_self]
  · rw [leave_formal? same, own]

theorem leaves_follow : ∀ (gone : List String) {st : State σ}, (∀ x ∈ gone, st.formal? x = none) →
    versionsFollow σ st v a = true → versionsFollow σ (st.applyAll (gone.map Act.leave)) v a = true
  | [], _, _, h => h
  | r :: gone, _, own, h =>
    leaves_follow gone (fun x mem => leave_own (own x (List.mem_cons_of_mem r mem)))
      (versions_leave (own r List.mem_cons_self) h)

end Left

/-! ## The arrival and the machine after the row -/

section End

variable {P : Type} {σ : StateSetting} {m : Machine P} {s : StrandId} {act : ActId} {acc owed : List RowEvent}
  {t : Store} {st : State σ} {a : ArrivalAt σ} {extra aside : List String} {v : SValuation}

variable (st act a) in
/-- No root of the state is placed at the binding of another name: a root of the
function's own is at its own binding or an object's state, and what a reference
parameter refers to is outside the activation. -/
def OwnPlaces : Prop :=
  ∀ r ∈ st.roots, ∀ p, a.place r.1 = some p → ∀ x, p.root = .binding act x → r.1 = x

/-- The arrival has at each ordinary root what the row's store holds with the
owed consumptions made, where that store holds nothing at a root only acts have
(`empty`) and no valid reference in it selects a place of a hidden binding
(`away`). -/
theorem end_holds (left : RowLeaves m s act acc t st a extra aside owed) (places : OwnPlaces act st a)
    (empty : ∀ x ∈ aside, x ∈ extra →
      (t.emptied ((RowEvent.accesses owed).map (·.place))).root? (.binding act x) = none)
    (away : ∀ p h, (t.emptied ((RowEvent.accesses owed).map (·.place))).get? p = some h →
      σ.refValid a.history p.root = true → ∀ q ∈ heldPlaces h, ∀ x ∈ aside, q.root ≠ .binding act x) :
    Reader.holdsAt st (t.emptied ((RowEvent.accesses owed).map (·.place))) a = true := by
  have beside := left.beside
  revert empty away beside
  generalize t.emptied ((RowEvent.accesses owed).map (·.place)) = T
  intro empty away beside
  have same : ∀ q : Place, (∀ x ∈ aside, q.root ≠ .binding act x) → a.store.get? q = T.get? q := fun q off =>
    (beside.get? q.path off).symm
  simp only [Reader.holdsAt, List.all_eq_true, Bool.or_eq_true, Option.all_eq_true, Bool.and_eq_true]
  intro r mem
  refine .inr fun p at_ h found => ?_
  have off : ∀ x ∈ aside, p.root ≠ .binding act x := by
    intro x hx e
    rcases left.apart x hx with ⟨_, only⟩ | ⟨_, none_⟩
    · have none_ : T.root? p.root = none := by
        rw [e]
        exact empty x hx only
      rw [FrameStep.get?_of_root?_none none_] at found
      cases found
    · exact none_ r mem (places r mem p at_ x e)
  refine ⟨by rw [same p off, found]; exact held_itself _, ?_⟩
  by_cases valid : σ.refValid a.history p.root = true
  · exact .inr fun q sel => by
      rw [same q (away p h found valid q sel)]
      exact held_itself _
  · exact .inl (by simpa using valid)

/-- The roots the state has after the edge are placed at none of the bindings
where the stores can differ: those of `aside`, and `names`, which it has no
more. -/
theorem end_placed {gone names : List String} (sub : ∀ x ∈ extra, x ∈ gone)
    (apart : ∀ x ∈ aside, (ActsOnly x ∧ x ∈ extra) ∨ ¬ OpenName x ∧ ∀ r ∈ st.roots, r.1 ≠ x)
    (ended : ∀ x ∈ names, ∀ y ∈ (st.applyAll (gone.map Act.leave)).roots, y.1 ≠ x) (places : OwnPlaces act st a) :
    ∀ r ∈ (st.applyAll (gone.map Act.leave)).roots, ∀ p, a.place r.1 = some p →
      ∀ x ∈ aside ++ names, p.root ≠ .binding act x := by
  intro r there p at_ x hx e
  obtain ⟨mem, off⟩ := left_roots (done := []) there
  have it := places r mem p at_ x e
  rcases List.mem_append.1 hx with hx | hx
  · rcases apart x hx with ⟨_, hx⟩ | ⟨_, none_⟩
    · exact off (it ▸ sub x hx)
    · exact none_ r mem it
  · exact ended x hx r there it

variable {gone names : List String} {store : Store}

/-- The arrival's store and the machine's with its releases done hold the same at
each root the state after the edge is read under. -/
theorem end_same (kept : Beside act (aside ++ names) a.store store) (sub : ∀ x ∈ extra, x ∈ gone)
    (apart : ∀ x ∈ aside, (ActsOnly x ∧ x ∈ extra) ∨ ¬ OpenName x ∧ ∀ r ∈ st.roots, r.1 ≠ x)
    (ended : ∀ x ∈ names, ∀ y ∈ (st.applyAll (gone.map Act.leave)).roots, y.1 ≠ x) (places : OwnPlaces act st a) :
    SameOn (ReadUnder (st.applyAll (gone.map Act.leave)) a) a.store store := by
  refine sameOn_fewer kept fun x under n mem => ?_
  rcases under with ⟨k, rfl⟩ | ⟨r, there, p, at_, rfl⟩
  · exact fun e => nomatch e
  · exact end_placed sub apart ended places r there p at_ n mem

/-- The versions follow the machine's store after the edge. -/
theorem end_follows (cover : CoversUnder σ st a v) (follows : versionsFollow σ st v a = true)
    (kept : Beside act (aside ++ names) a.store store) (sub : ∀ x ∈ extra, x ∈ gone)
    (apart : ∀ x ∈ aside, (ActsOnly x ∧ x ∈ extra) ∨ ¬ OpenName x ∧ ∀ r ∈ st.roots, r.1 ≠ x)
    (ended : ∀ x ∈ names, ∀ y ∈ (st.applyAll (gone.map Act.leave)).roots, y.1 ≠ x) (places : OwnPlaces act st a)
    (formal : ∀ x ∈ gone, st.formal? x = none) :
    versionsFollow σ (st.applyAll (gone.map Act.leave)) v { a with store } = true := by
  have covers := leaves_cover gone cover
  have placed := end_placed sub apart ended places
  rw [Others.versionsFollow_same (Z := fun r => ∀ x ∈ aside ++ names, r ≠ .binding act x) (a := a)
    (a' := { a with store }) rfl rfl kept covers placed]
  exact leaves_follow _ formal follows

end End

/-! ## The step that ends the row -/

section Step

/-- The records of a row are the last events of the machine after it. -/
theorem afterRow_events {P : Type} (m : Machine P) (s : StrandId) (t : Store) (events : List RowEvent) :
    (m.afterRow s t events).trace = (m.emit s (events.map RowEvent.toEvKind)).trace := by
  unfold Machine.afterRow
  rw [ExitSeparate.noteClaims_trace]
  simp only [Machine.emit]
  split <;> rfl

/-- Where nothing refers into the bindings that ended already, the arrival counts
references as valid as the row's trace does, with the consumptions its strand
owes of owners the state still has. -/
theorem end_valid {P : Type} {σ : StateSetting} {m : Machine P} {s : StrandId} {act : ActId} {acc owed : List RowEvent}
    {t t' : Store} {st : State σ} {a : ArrivalAt σ} {extra aside : List String} {ends : List Root}
    (left : RowLeaves m s act acc t st a extra aside owed)
    (away : ∀ x ∈ endedIn st act ends, Unreferred (m.afterRow s t' (acc ++ owed)).trace x) :
    Reader.validAt st act (m.afterRow s t' (acc ++ owed)).trace ends a = true :=
  leaves_first (fun r mem => by rw [afterRow_events]; exact left.valid r mem) away

/-- A reference a store holds with places emptied it held before. -/
theorem emptied_reference {r : Root} {h : Held} (refers : h.targets.isNone = false) : ∀ (ps : List Place) {t : Store},
    (t.emptied ps).root? r = some h → t.root? r = some h
  | [], _, there => there
  | p :: ps, t, there => by
    have there := emptied_reference refers ps (t := (t.put p none).getD t) there
    cases put : t.put p none with
    | none =>
      rw [put] at there
      exact there
    | some t' =>
      rw [put] at there
      have there : t'.root? r = some h := there
      rcases put_alike put r with ⟨_, none_⟩ | same | ⟨_, v, owned⟩
      · rw [none_] at there
        cases there
      · rw [same]
        exact there
      · rw [owned] at there
        cases there
        cases refers

/-- The consumptions a strand owes put no reference anywhere. -/
theorem owed_unbound {P : Type} {σ : StateSetting} (r : StrandReach) (st : State σ) (act : ActId) (c : Control P) :
    ∀ ev ∈ leftOwed r st act c, ∃ b, ev = .access b none := by
  intro ev mem
  unfold leftOwed at mem
  split at mem
  · obtain ⟨x, _, rfl⟩ := List.mem_map.1 mem
    exact ⟨_, rfl⟩
  · cases mem

/-- A reference the arrival holds at a root of the state is the last one the
row's trace puts there: the row's store holds it too, and records it (`logged`).
At a root only acts have the arrival's store holds an owned value (`owned`). -/
theorem end_refs {P : Type} {σ : StateSetting} {m : Machine P} {s : StrandId} {act : ActId} {acc owed : List RowEvent}
    {t t' : Store} {st : State σ} {a : ArrivalAt σ} {extra aside : List String} (recording : m.record = true)
    (logged : ExitHistory.Logged t (m.afterRow s t acc).trace) (left : RowLeaves m s act acc t st a extra aside owed)
    (quiet : ∀ ev ∈ owed, ∃ b, ev = .access b none)
    (whole : ∀ r ∈ st.roots, ∀ q, a.place r.1 = some q → ∀ held, a.store.get? q = some held →
      held.targets.isNone = false → q = .binding act r.1) :
    RefsLast st act (m.afterRow s t' (acc ++ owed)).trace a := by
  intro r mem q at_ held there refers
  obtain rfl := whole r mem q at_ held there refers
  refine ⟨rfl, fun _ => ?_⟩
  have look : a.store.root? (.binding act r.1) = some held := by simpa [Store.get?, Place.binding] using there
  have off : ∀ x ∈ aside, r.1 ≠ x := by
    intro x hx e
    rcases left.apart x hx with ⟨_, only⟩ | ⟨_, none_⟩
    · rw [left.owned x hx only held (e ▸ look)] at refers
      cases refers
    · exact none_ r mem e
  have look := emptied_reference refers _
    ((left.beside.root (.binding act r.1) fun x hx e => off x hx (Root.binding.inj e).2).trans look)
  cases targets : held.targets with
  | none =>
    rw [targets] at refers
    cases refers
  | some ts =>
    obtain ⟨i, _, last, _⟩ := logged _ held ts look targets
    refine ⟨i, ?_⟩
    rw [afterRow_events, ← afterRow_events m s t, afterRow_more recording]
    refine (last_quiet _ _ fun e he => ?_).trans last
    obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 he
    obtain ⟨b, rfl⟩ := quiet ev hev
    intro _ _ _ kind
    cases kind

theorem release_places (rel : List (Place × (Owned → List ObjId))) :
    ((rel.map fun x => Pending.release (x.1.redirectBy []) x.2).filterMap fun
      | .release p _ => some p
      | _ => none) = rel.map (·.1) := by
  induction rel with
  | nil => rfl
  | cons x rel ih => exact congrArg (x.1 :: ·) ih

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m m1 : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs out : SValuation → Prop}
  {strand : Strand SourcePt} {e : SymEdge (R.setting src)} {t : Store} {events : List RowEvent} {c : Control SourcePt}
  {made : List (Act (R.setting src))} {own extra roots aside : List String} {a : ArrivalAt (R.setting src)}

variable (st0 e own roots) in
/-- The bindings the row ended that the state after the edge has no more. -/
def goneNames : List String :=
  (own ++ roots).filter fun x => (st0.applyAll e.acts).roots.all fun y => y.1 != x

theorem mem_gone {x : String} :
    x ∈ goneNames st0 e own roots ↔ x ∈ own ++ roots ∧ ∀ y ∈ (st0.applyAll e.acts).roots, y.1 ≠ x := by
  unfold goneNames
  rw [List.mem_filter, List.all_eq_true]
  simp only [bne_iff_ne]

/-- After the step of a row that went on by an edge the strand goes on at the
point the edge goes to, at once or when the contexts it joins have ended. With
the releases it owes made, the machine's store holds what the arrival's does,
but at the hidden bindings, those only acts have and those that left scope. -/
theorem end_step {origin : Option (ArrivalAt (R.setting src))}
    (recording : m.record = true) (bare : m.unrecorded = m) (ready : Ready m s f) (running : m.strand? s = some strand)
    (plain : strand.reach.redirect = [])
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c)
    (step : stepBy (R.started src entryStart received) env m s = some m1)
    (going : GoingFrom R src m prior s f st0 inputs origin strand.reach e t events c made own extra roots aside a out) :
    ∃ st1 g, m1.strand? s = some st1 ∧ st1.goesOn = some g ∧ g.point = e.dst ∧ g.act = f.act ∧
      Beside f.readAct (aside ++ goneNames st0 e own roots) a.store (m1.store.emptied st1.owedPlaces) := by
  have beside := going.left.beside
  rcases going.leads with ⟨rfl | rfl, _⟩ | ⟨rel, rfl⟩
  · obtain ⟨st1, callers, found, mode, frames, pending, store, _⟩ := goto_step ready running row step
    refine ⟨st1, { f with point := e.dst }, found, by unfold Strand.goesOn; rw [mode, frames]; rfl, rfl, rfl, ?_⟩
    have owes : st1.owedPlaces = [] := by
      unfold Strand.owedPlaces
      rw [pending]
      rfl
    rw [owes, store]
    exact sameOn_fewer beside fun r off x mem => off x (List.mem_append_left _ mem)
  · obtain ⟨st1, callers, found, mode, frames, pending, store, _⟩ := join_step ready running row step
    refine ⟨st1, { f with point := e.dst, children := [] }, found,
      by unfold Strand.goesOn; rw [mode, frames]; rfl, rfl, rfl, ?_⟩
    have owes : st1.owedPlaces = [] := by
      unfold Strand.owedPlaces
      rw [pending]
      rfl
    rw [owes, store]
    exact sameOn_fewer beside fun r off x mem => off x (List.mem_append_left _ mem)
  · obtain ⟨st1, callers, found, mode, frames, pending, store, _⟩ := exit_step recording bare ready running row step
    refine ⟨st1, { f with point := e.dst }, found, by unfold Strand.goesOn; rw [mode, frames]; rfl, rfl, rfl, ?_⟩
    have owes : st1.owedPlaces = rel.map (·.1) := by
      unfold Strand.owedPlaces
      rw [pending, plain]
      exact release_places rel
    have ended : ∀ x ∈ endedIn (st0.applyAll e.acts) f.readAct ((own ++ roots).map (Root.binding f.readAct)),
        x ∈ (goneNames st0 e own roots).map (Root.binding f.readAct) := by
      intro x there
      obtain ⟨mem, off⟩ := mem_ended.1 there
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 mem
      exact List.mem_map_of_mem (mem_gone.2 ⟨hn, fun y hy same => off y hy (by rw [same])⟩)
    rw [owes, store]
    exact (sameOn_fewer beside fun r off x mem => off x (List.mem_append_left _ mem)).trans
      (sameOn_fewer (owed_beside plain ended t) fun r off x mem => off x (List.mem_append_right _ mem))

end Step

end FormsProof

end Kernel

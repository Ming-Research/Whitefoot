module

public import Whitefoot.DescribeProof.Forms.Acts
public import Whitefoot.DescribeProof.Forms.Routes
public import Whitefoot.RowActsStatements.Forms

/-!
# The leavings of an edge along its way (part L8, #2026)

An edge's acts are those that lead to an arrival and then the leavings of roots
(`Reader.EdgeTakenBy`). The way of the code takes the first at one transfer and
spreads the rest over several, in an order of its own (`Legs`, `route_legs`).
A state on the way can have fewer roots than the acts leave: a join keeps those
its inputs share. `Narrows` is that relation of states. What an arrival agrees
with a moment on, it agrees on at the narrower state (`placed_down`,
`valid_down`, `holds_down`), and the leavings are taken from there too
(`leaves_taken`).
-/

@[expose] public section


namespace Kernel

namespace DescribeProof.Formed

open StateProof FormsProof

variable {σ : StateSetting}

/-! ## The acts of an edge over its transfers -/

/-- The code's way from `p` to `d` along which its first transfer takes the acts
`made`, and the transfers together the leavings `gone`, in this order (`Route`). -/
inductive Legs (c : SrcCode σ) (H : Prop) :
    (List (String × Nat) → Prop) → SPt → List (Act σ) → List (Act σ) → SPt → Prop
  | last {End : List (String × Nat) → Prop} (p : SPt) (made gone : List (Act σ)) (d : SPt) (used : Option (String × Nat)) :
      TransfersInto c p (made ++ gone) d →
      (∀ e eacts h, SymCode.into c d = .header e eacts h → H) → TakesInput c p (made ++ gone) d used → End used.toList →
      Legs c H End p made gone d
  | via {End : List (String × Nat) → Prop} (p : SPt) (made now later : List (Act σ)) (q d : SPt)
      (used : Option (String × Nat)) : TransfersInto c p (made ++ now) q →
      (∀ e eacts h, SymCode.into c q = .header e eacts h → H) → TakesInput c p (made ++ now) q used →
      q.tag ≠ "" →
      (later = [] ∨ used.isSome ∨ ∃ inv site, SymCode.into c q = .invariant p (made ++ now) inv site) →
      Legs c H (fun xs => End (used.toList ++ xs)) q [] later d → Legs c H End p made (now ++ later) d

/-- A way whose acts are `made` and then `gone` takes `made` at its first
transfer, where none of `made` is the leaving of a root in scope before a
statement, and `gone` in some order. -/
theorem route_legs {c : SrcCode σ} {f : SourceFn} {H : Prop} {End : List (String × Nat) → Prop} {p d : SPt}
    {all : List (Act σ)} (way : Route c f H End p all d) :
    ∀ made gone : List (Act σ), all = made ++ gone →
      (∀ root, .leave root ∈ made → ∀ pos, root ∉ rootsBefore f pos) →
      ∃ gone' : List (Act σ), gone'.Perm gone ∧ Legs c H End p made gone' d := by
  induction way with
  | last p acts d used enters headed takes ends =>
    intro made gone parts _
    subst parts
    exact ⟨gone, .refl _, .last _ _ _ _ used enters headed takes ends⟩
  | via p all now later q d used enters headed plain tagged spread left _ ih =>
    intro made gone parts first
    obtain ⟨keep, named, taken, rest⟩ := spread
    have none' : ∀ a ∈ made, keep a = false := by
      intro a mem
      cases kept : keep a with
      | false => rfl
      | true =>
        obtain ⟨r, pos, rfl, inScope⟩ := named a kept
        exact absurd inScope (first r mem pos)
    have whole : made.filter (fun a => !keep a) = made :=
      List.filter_eq_self.2 fun a mem => by simp [none' a mem]
    have empty : made.filter keep = [] :=
      List.filter_eq_nil_iff.2 fun a mem => by simp [none' a mem]
    have takes : now = made ++ gone.filter (fun a => !keep a) := by
      rw [taken, parts, List.filter_append, whole]
    have leaves : later = gone.filter keep := by
      rw [rest, parts, List.filter_append, empty, List.nil_append]
    obtain ⟨gone', perm, legs⟩ := ih [] later rfl fun _ mem => absurd mem List.not_mem_nil
    refine ⟨gone.filter (fun a => !keep a) ++ gone', ?_, .via _ _ _ _ q _ used (takes ▸ enters) headed (takes ▸ plain) tagged ?_ legs⟩
    · rw [leaves] at perm
      have both := List.filter_append_perm (fun a => !keep a) gone
      simp only [Bool.not_not] at both
      exact (List.Perm.append_left _ perm).trans both
    · rcases left with none'' | joined | ⟨inv, site, at_⟩
      · refine .inl ?_
        rw [none''] at perm
        exact perm.eq_nil
      · exact .inr (.inl joined)
      · exact .inr (.inr ⟨inv, site, by rw [at_, takes]⟩)

/-! ## A state with fewer roots -/

/-- The state `T` has no root that `S` lacks, and the same reference
parameters. -/
structure Narrows (S T : State σ) : Prop where
  roots : ∀ x ∈ T.roots, ∃ ver, (x.1, ver) ∈ S.roots
  formal : ∀ r, T.formal? r = S.formal? r

theorem Narrows.refl (S : State σ) : Narrows S S := ⟨fun x mem => ⟨x.2, mem⟩, fun _ => rfl⟩

theorem Narrows.trans {S T U : State σ} (h : Narrows S T) (g : Narrows T U) : Narrows S U :=
  ⟨fun x mem => (g.roots x mem).elim fun ver mem => h.roots (x.1, ver) mem, fun r => (g.formal r).trans (h.formal r)⟩

/-- A root that has left scope is no reference parameter's. -/
theorem left_formal? (st : State σ) (root : String) : (st.leave root).formal? root = none := by
  rw [formal?_eq]
  have known : (st.leave root).known.lookup root = none := by
    show (st.known.filter (·.1 != root)).lookup root = none
    generalize st.known = l
    induction l with
    | nil => rfl
    | cons x l ih =>
      obtain ⟨k, d⟩ := x
      by_cases same : k = root
      · rw [List.filter_cons_of_neg (by simp [same])]
        exact ih
      · rw [List.filter_cons_of_pos (by simp [same]), List.lookup_cons,
          beq_eq_false_iff_ne.2 fun e => same e.symm]
        exact ih
  rw [known, ite_self]

theorem Narrows.leave {S T : State σ} (h : Narrows S T) (root : String) : Narrows (S.leave root) (T.leave root) := by
  refine ⟨fun x mem => ?_, fun r => ?_⟩
  · obtain ⟨here, other⟩ := List.mem_filter.1 (show x ∈ T.roots.filter (·.1 != root) from mem)
    obtain ⟨ver, there⟩ := h.roots x here
    exact ⟨ver, List.mem_filter.2 ⟨there, other⟩⟩
  · by_cases same : r = root
    · rw [same, left_formal?, left_formal?]
    · rw [leave_formal? same, leave_formal? same, h.formal r]

/-- What a test of an optional value says where it holds. -/
theorem option_all {α : Type} {p : α → Bool} {o : Option α} : o.all p = true ↔ ∀ x, o = some x → p x = true := by
  cases o <;> simp

/-! ## What an arrival agrees on, at fewer roots -/

theorem placed_down {S T : State σ} (h : Narrows S T) {act : ActId} {a : ArrivalAt σ}
    (placed : Reader.bindingsPlaced S act a = true) : Reader.bindingsPlaced T act a = true :=
  List.all_eq_true.2 fun x mem => (h.roots x mem).elim fun ver there => List.all_eq_true.1 placed (x.1, ver) there

theorem holds_down {S T : State σ} (h : Narrows S T) {s : Store} {a : ArrivalAt σ}
    (holds : Reader.holdsAt S s a = true) : Reader.holdsAt T s a = true := by
  refine List.all_eq_true.2 fun x mem => ?_
  obtain ⟨ver, there⟩ := h.roots x mem
  have now := List.all_eq_true.1 holds _ there
  show ((T.formal? x.1).isSome || _) = true
  rw [h.formal x.1]
  exact now

/-- The ends that count at a state are those that count at one with fewer
roots, where none of the ended bindings is among the roots lost. -/
theorem ended_down {S T : State σ} (h : Narrows S T) {act : ActId} {ends : List Root}
    (kept : ∀ x ∈ S.roots, Root.binding act x.1 ∈ ends → ∃ ver, (x.1, ver) ∈ T.roots) :
    endedIn T act ends = endedIn S act ends := by
  unfold endedIn
  refine List.filter_congr fun e mem => ?_
  show (T.roots.all fun x => e != Root.binding act x.1) = S.roots.all fun x => e != Root.binding act x.1
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro all x here
    show (e != Root.binding act x.1) = true
    cases same : e != Root.binding act x.1 with
    | true => rfl
    | false =>
      have same : e = .binding act x.1 := by simpa using same
      obtain ⟨ver, there⟩ := kept x here (same ▸ mem)
      have := all _ there
      rw [same] at this
      simp at this
  · intro all x there
    exact (h.roots x there).elim fun ver here => all (x.1, ver) here

theorem valid_down {S T : State σ} (h : Narrows S T) {act : ActId} {t : Array Event} {ends : List Root}
    {a : ArrivalAt σ} (kept : ∀ x ∈ S.roots, Root.binding act x.1 ∈ ends → ∃ ver, (x.1, ver) ∈ T.roots)
    (valid : Reader.validAt S act t ends a = true) : Reader.validAt T act t ends a = true := by
  unfold Reader.validAt at valid ⊢
  rw [ended_down h kept]
  exact List.all_eq_true.2 fun x mem => (h.roots x mem).elim fun ver there => List.all_eq_true.1 valid (x.1, ver) there

/-! ## The leavings -/

theorem leavesIn_first {act : ActId} {t : Array Event} {ends : List Root} {S : State σ} {gone : List (Act σ)}
    {a b : ArrivalAt σ} (h : LeavesIn act t ends S gone a b) : Reader.validAt S act t ends a = true := by
  cases h with
  | nil _ _ valid => exact valid
  | cons _ _ _ _ _ _ valid _ _ => exact valid

theorem leavesIn_last {act : ActId} {t : Array Event} {ends : List Root} {S : State σ} {gone : List (Act σ)}
    {a b : ArrivalAt σ} (h : LeavesIn act t ends S gone a b) :
    Reader.validAt (S.applyAll gone) act t ends b = true := by
  induction h with
  | nil _ _ valid => exact valid
  | cons _ _ _ _ _ _ _ _ _ ih => exact ih

/-- The leavings change the history of an arrival alone. -/
theorem leavesIn_same {act : ActId} {t : Array Event} {ends : List Root} {S : State σ} {gone : List (Act σ)}
    {a b : ArrivalAt σ} (h : LeavesIn act t ends S gone a b) : b = { a with history := b.history } := by
  induction h with
  | nil _ _ _ => rfl
  | cons _ _ _ _ _ _ _ _ _ ih => exact ih

/-- Two runs of leavings, one after the other, meet at an arrival. -/
theorem leavesIn_split {act : ActId} {t : Array Event} {ends : List Root} {later : List (Act σ)} {b : ArrivalAt σ} :
    ∀ {now : List (Act σ)} {S : State σ} {a : ArrivalAt σ}, LeavesIn act t ends S (now ++ later) a b →
      ∃ c, LeavesIn act t ends S now a c ∧ LeavesIn act t ends (S.applyAll now) later c b
  | [], S, a, h => ⟨a, .nil S a (leavesIn_first h), h⟩
  | x :: now, S, a, h => by
    rw [List.cons_append] at h
    cases h with
    | cons _ root _ _ hist _ valid left rest =>
      obtain ⟨c, first, second⟩ := leavesIn_split rest
      exact ⟨c, .cons S root now a hist c valid left first, second⟩

theorem historyLeft_down {S T : State σ} (h : Narrows S T) {a b : ArrivalAt σ} {root : String}
    (left : historyLeft S a b root = true) : historyLeft T a b root = true := by
  refine List.all_eq_true.2 ?_
  rintro ⟨r, e⟩ mem
  obtain ⟨ver, there⟩ := h.roots _ mem
  exact List.all_eq_true.1 left _ there

/-- The leavings are taken from a state with fewer roots, whatever valuations
are admitted there. -/
theorem leaves_taken {act : ActId} {t : Array Event} {ends : List Root} {S : State σ} {gone : List (Act σ)}
    {a b : ArrivalAt σ} (h : LeavesIn act t ends S gone a b) :
    ∀ {T : State σ}, Narrows S T → ∀ prior : SValuation → Prop, ∃ out, ActsTaken σ T gone a b prior out := by
  induction h with
  | nil S a _ =>
    intro T _ prior
    exact ⟨prior, .nil T a prior⟩
  | cons S root gone a hist b _ left _ ih =>
    intro T narrow prior
    obtain ⟨out, rest⟩ := ih (T := T.perform (.leave root)) (narrow.leave root)
      (FromAct T (.leave root) a { a with history := hist } prior)
    refine ⟨out, .cons T (.leave root) gone a _ b prior out (permit := .ordinary trivial) (fun v _ _ => ⟨[], fun _ _ => rfl, ?_⟩) rest⟩
    refine ⟨rfl, fun n mem gone => ?_, historyLeft_down narrow left⟩
    have known : T.has n.name = true := has_of_mem (show n ∈ T.nodes from mem)
    rw [known] at gone
    cases gone

/-- What a store holds at the ordinary roots of a state it holds there still
after a root has left: the leaving makes no reference valid. -/
theorem holds_leave {S : State σ} {root : String} {s : Store} {a : ArrivalAt σ} {hist : σ.History}
    (left : historyLeft S a { a with history := hist } root = true) (holds : Reader.holdsAt S s a = true) :
    Reader.holdsAt (S.leave root) s { a with history := hist } = true := by
  refine List.all_eq_true.2 ?_
  rintro ⟨r, e⟩ mem
  obtain ⟨here, other⟩ := List.mem_filter.1 (show (r, e) ∈ S.roots.filter (·.1 != root) from mem)
  have apart : r ≠ root := by simpa using other
  have before := List.all_eq_true.1 holds _ here
  have hist' := List.all_eq_true.1 left _ here
  dsimp only at before hist' ⊢
  rw [leave_formal? apart]
  cases formal : (S.formal? r).isSome with
  | true => rfl
  | false =>
    rw [formal, Bool.false_or] at before
    rw [Bool.false_or]
    refine option_all.2 fun p at_ => option_all.2 fun h found => ?_
    have before := option_all.1 (option_all.1 before p at_) h found
    have hist' := option_all.1 hist' p at_
    rw [Bool.and_eq_true] at before
    refine Bool.and_eq_true_iff.2 ⟨before.1, ?_⟩
    have same : a.store.get? p = some h := sameHeld_eq before.1
    rw [same, Option.all_some, beq_eq_false_iff_ne.2 apart, Bool.false_or, Bool.or_eq_true] at hist'
    rcases hist' with owned | kept
    · have nothing : heldPlaces h = [] := by
        cases h with
        | owned _ => rfl
        | ref _ _ => exact absurd owned (by simp [Held.targets])
        | range _ _ _ => exact absurd owned (by simp [Held.targets])
      rw [nothing]
      simp
    · have kept := beq_iff_eq.1 kept
      rw [Bool.or_eq_true] at before ⊢
      rcases before.2 with ended | same
      · refine .inl ?_
        rw [Bool.not_eq_true'] at ended ⊢
        rw [kept, ended, Bool.false_and]
      · exact .inr same

theorem leavesIn_holds {act : ActId} {t : Array Event} {ends : List Root} {S : State σ} {gone : List (Act σ)}
    {a b : ArrivalAt σ} (h : LeavesIn act t ends S gone a b) {s : Store}
    (holds : Reader.holdsAt S s a = true) : Reader.holdsAt (S.applyAll gone) s b = true := by
  induction h with
  | nil _ _ _ => exact holds
  | cons _ _ _ _ _ _ _ left _ ih => exact ih (holds_leave left holds)

end DescribeProof.Formed

end Kernel

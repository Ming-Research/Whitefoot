module

public import Whitefoot.DescribeProof.AfterReturn
public import Whitefoot.DescribeProof.BodyKept
public import Whitefoot.ConcurrencyProof.FrameStep
public import Whitefoot.DescribeProof.JoinDeclaration
public import Whitefoot.OwnProofs.OwedRetire

/-!
# The caller's store after returning to bindings (part L8, #2187)

A result can overwrite a binding that the caller had left empty. Compare
stores outside the pending destinations, adding each back when written.
This works for a single declaration, the fields of a tuple and the slots
of a later row, including the case of no destinations.
-/

@[expose] public section


namespace Kernel.DescribeProof

open StrandLocal

variable {s : StrandId} {holding : List ObjId} {callee : ActId} {u v t : Store}

/-- Dropping the callee leaves the roots compared at its return. -/
theorem drop_kept (same : SameOn (KeptRoot s holding callee) u v) :
    SameOn (KeptRoot s holding callee) v (u.dropActivation callee) := by
  constructor
  · intro r hr
    exact (FrameStep.root?_drop_other u callee hr.2).trans (same.root r hr).symm
  · intro a x hx
    have ne : a ≠ callee := fun eq => hx.2 x (by rw [eq])
    rw [FrameStep.mem_drop, and_iff_left ne]
    exact (same.act a x hx).symm

theorem emptied_acts : ∀ (ps : List Place) (u : Store), (u.emptied ps).acts = u.acts
  | [], _ => rfl
  | p :: ps, u => by
    change (((u.put p none).getD u).emptied ps).acts = _
    rw [emptied_acts ps]
    cases put : u.put p none with
    | none => rfl
    | some _ => exact FrameStep.put_acts put

/-- Write the components in their return order. -/
def putBindings (u : Store) (ds : List Place) (rs : List Owned) : Store :=
  (ds.zip rs).foldl (fun w x => w.setRoot x.1.root (some (.owned x.2))) u

/-- The writes leave every root that is not theirs. -/
theorem putBindings_other {r : Root} : ∀ (ds : List Place) (rs : List Owned) (u : Store),
    (∀ d ∈ ds, r ≠ d.root) → (putBindings u ds rs).root? r = u.root? r
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | d :: ds, x :: xs, u, off =>
    (putBindings_other ds xs (u.setRoot d.root (some (.owned x))) fun p hp => off p (List.mem_cons_of_mem _ hp)).trans
      (Store.root?_setRoot_other _ _ (off d List.mem_cons_self))

theorem putBindings_acts : ∀ (ds : List Place) (rs : List Owned) (u : Store), (putBindings u ds rs).acts = u.acts
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | d :: ds, x :: xs, u => putBindings_acts ds xs (u.setRoot d.root (some (.owned x)))

/-- What two stores hold alike before the writes they hold alike after. -/
theorem putBindings_alike {r : Root} : ∀ (ds : List Place) (rs : List Owned) {u v : Store}, u.root? r = v.root? r →
    (putBindings u ds rs).root? r = (putBindings v ds rs).root? r
  | [], _, _, _, same => same
  | _ :: _, [], _, _, same => same
  | d :: ds, x :: xs, u, v, same => by
    show (putBindings (u.setRoot d.root (some (.owned x))) ds xs).root? r =
      (putBindings (v.setRoot d.root (some (.owned x))) ds xs).root? r
    refine putBindings_alike ds xs ?_
    by_cases e : r = d.root
    · rw [e, Store.root?_setRoot_self, Store.root?_setRoot_self]
    · rw [Store.root?_setRoot_other _ _ e, Store.root?_setRoot_other _ _ e]
      exact same

/-- The events of the writes, by their kinds. -/
theorem write_kinds {o : StrandId} : ∀ (ds : List Place) (rs : List Owned), rs.length = ds.length →
    (((ds.zip (rs.map Held.owned)).map fun x => EvKind.access { kind := .write, place := x.1 }).map
      fun k => (⟨s, k, o, false⟩ : Event)).map (·.kind) = ds.map fun d => .access { kind := .write, place := d }
  | [], _, _ => rfl
  | _ :: _, [], size => by cases size
  | d :: ds, _ :: rs, size =>
    congrArg (EvKind.access { kind := .write, place := d } :: ·) (write_kinds ds rs (Nat.succ.inj size))

private theorem bindings_agree {Z : Root → Prop} :
    ∀ (ds : List Place) (rs : List Owned) {u v t : Store},
    (∀ d ∈ ds, d.path = []) → (ds ≠ [] → rs.length = ds.length) →
    StepShares.Puts v (ds.zip (rs.map Held.owned)) t →
    (∀ r, Z r → (∀ d ∈ ds, r ≠ d.root) → v.root? r = u.root? r) →
    (∀ a x, Z (.binding a x) → (a ∈ v.acts ↔ a ∈ u.acts)) →
    SameOn Z (putBindings u ds rs) t
  | [], _, _, v, t, _, _, puts, same, acts => by
    change t = v at puts
    subst t
    exact ⟨fun r hr => same r hr (by simp), acts⟩
  | d :: ds, [], _, _, _, _, size, _, _, _ => by
    cases size (List.cons_ne_nil _ _)
  | d :: ds, x :: xs, u, v, t, whole, size, puts, same, acts => by
    obtain ⟨w, _, put, rest⟩ := puts
    have eq : v.setRoot d.root (some (.owned x)) = w := by
      change v.put d (some (.owned x)) = some w at put
      simpa only [Store.put, whole d List.mem_cons_self, Option.some.injEq] using put
    subst w
    refine bindings_agree ds xs (u := u.setRoot d.root (some (.owned x)))
      (fun p hp => whole p (List.mem_cons_of_mem _ hp))
      (fun _ => Nat.succ.inj (size (List.cons_ne_nil _ _))) rest ?_ acts
    intro r hr off
    by_cases e : r = d.root
    · rw [e, Store.root?_setRoot_self, Store.root?_setRoot_self]
    · rw [Store.root?_setRoot_other _ _ e, Store.root?_setRoot_other _ _ e]
      exact same r hr (by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | h
        · exact e
        · exact off p h)

/-- Emptying a destination before a return makes no difference to the
caller once the machine has written all the results. -/
theorem bindings_written {ds : List Place} {rs : List Owned} {empty : List Place}
    (whole : ∀ d ∈ ds, d.path = []) (sub : ∀ p ∈ empty, p ∈ ds)
    (same : SameOn (KeptRoot s holding callee) v (u.emptied empty))
    (size : ds ≠ [] → rs.length = ds.length)
    (puts : StepShares.Puts (v.dropActivation callee) (ds.zip (rs.map Held.owned)) t) :
    SameOn (KeptRoot s holding callee) (putBindings u ds rs) t := by
  have kept := drop_kept same
  refine bindings_agree ds rs whole size puts ?_ ?_
  · intro r hr off
    rw [kept.root r hr]
    exact emptied_apart (q := ⟨r, []⟩) empty u fun p hp => by
      exact ov_overlaps_of_root (off p (sub p hp)).symm
  · intro a x hx
    rw [kept.act a x hx, emptied_acts]

/-- What ends a callee ends no root its caller keeps. -/
theorem ends_apart {P : Type} {M : Machine P} {o : StrandId} :
    ∀ e ∈ (activationEnd M callee).map (fun k => (⟨s, k, o, false⟩ : Event)), EvApart (KeptRoot s holding callee) e := by
  intro e he
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
  obtain ⟨roots, rfl, own⟩ := OwedRetire.activationEnd_own hk
  refine ⟨(fun _ _ _ eq => by cases eq), (fun _ eq => by cases eq), ?_, (fun _ eq => by cases eq), fun _ eq => by cases eq⟩
  intro rs eq r hr kept
  cases eq
  obtain ⟨x, at_⟩ := own r hr
  exact kept.2 x at_

/-- On the caller's roots a body returning one value has the same effect
on validity as a join writing one value. The callee's scope ends first. -/
theorem body_write {P : Type} {M : Machine P} {o o' : StrandId} {p : Place} {before after : History}
    (trace : after = Creation.appendEvents (Creation.appendEvents before s o (activationEnd M callee))
      s o' [.access { kind := .write, place := p }]) :
    Arrivals.JoinWrite (KeptRoot s holding callee) before after p := by
  refine ⟨(activationEnd M callee).map (fun k => ⟨s, k, o, false⟩), [],
    ⟨s, .access { kind := .write, place := p }, o', false⟩, ?_, rfl, ends_apart, by simp⟩
  rw [trace, Creation.append_cons, Creation.append_nil]
  simp [Creation.appendEvents]

/-- A single destination receives the packed value itself. -/
theorem one_binding_written {d : Place} {rs : List Owned} {empty : List Place}
    (whole : d.path = []) (sub : ∀ p ∈ empty, p ∈ [d])
    (same : SameOn (KeptRoot s holding callee) v (u.emptied empty))
    (size : [d] ≠ [] → rs.length = [d].length)
    (puts : StepShares.Puts (v.dropActivation callee) ([d].zip (rs.map Held.owned)) t) :
    SameOn (KeptRoot s holding callee) (u.setRoot d.root (some (.owned (packResults rs)))) t := by
  have writes := bindings_written (ds := [d]) (rs := rs) (by simpa using whole) sub same size puts
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (size (List.cons_ne_nil _ _))
  exact writes

/-- A declaration at a body return. The destination may be vacant in
the actual store. Freshness gives agreement with the caller's arrival
at every root the declaration checks before writing the result. -/
theorem body_declaration {R : Reader} {src : SourceProgram}
    {m atEnd : Machine SourcePt} {act : ActId} {x root ver : String}
    {st : State (R.setting src)} {info : CallInfo (R.setting src)}
    {a1 a : ArrivalAt (R.setting src)} {args : SValuation → Prop}
    {result : RootEntry (R.setting src).toRelSetting} {rs : List Owned} {empty : List Place}
    (trace : ReadsTrace (R.setting src) (R.history src)) (laws : StateLaws (R.setting src))
    (wf : st.WellFormed = true) (formed : info.formedIn st = true)
    (decl : (Act.declare x root info.result ver : Act (R.setting src)).formedIn
      (callContinuation (R.setting src) st info) = true)
    (typed : ResultEntry (R.setting src) info result) (held : result.held = .owned (packResults rs))
    (place : a.place root = some (.binding act root))
    (history : a.history = R.history src atEnd.trace)
    (own : act.1 = s) (higher : act.2 < callee.2)
    (sub : ∀ p ∈ empty, p ∈ [Place.binding act root])
    (same : SameOn (KeptRoot s holding callee) atEnd.store (a.store.emptied empty))
    (size : [Place.binding act root] ≠ [] → rs.length = [Place.binding act root].length)
    (puts : StepShares.Puts (atEnd.store.dropActivation callee)
      ([Place.binding act root].zip (rs.map Held.owned)) m.store)
    {M : Machine SourcePt} {o o' : StrandId}
    (events : m.trace = Creation.appendEvents (Creation.appendEvents atEnd.trace s o (activationEnd M callee))
      s o' (([Place.binding act root].zip (rs.map Held.owned)).map fun z => .access { kind := .write, place := z.1 }))
    (logged : ExitHistory.Logged atEnd.store atEnd.trace)
    (placed : ∀ r ∈ (callContinuation (R.setting src) st info).roots, ∀ p, a.place r.1 = some p →
      KeptRoot s holding callee p.root ∧
      ((∃ y, p.root = .binding act y) ∨ (∃ h, atEnd.store.get? p = some h ∧ h.targets.isNone = false) →
        p = Place.binding act r.1))
    (within : ∀ y h, atEnd.store.get? (Place.binding act y) = some h →
      refValid atEnd.trace (.binding act y) = true → ∀ q ∈ h.places, KeptRoot s holding callee q.root) :
    let b := { a with
      store := a.store.setRoot (.binding act root) (some (.owned (packResults rs)))
      history := R.history src m.trace
      saved := none }
    let S := callContinuation (R.setting src) st info
    let d : Act (R.setting src) := .declare x root info.result ver
    let prior := FromCall st info a1 a result.held args
    a.sameBut b ∧ ActsTaken (R.setting src) S [d] a b prior (FromAct S d a b prior) ∧
      SameOn (KeptRoot s holding callee) b.store m.store := by
  have written := one_binding_written (d := Place.binding act root) (rs := rs) rfl sub same size puts
  obtain ⟨value, rfl⟩ := List.length_eq_one_iff.mp (size (List.cons_ne_nil _ _))
  intro b S d prior
  have new := OwnWriteTaken.declared_new decl
  have mine : ∀ y, KeptRoot s holding callee (.binding act y) := by
    refine fun y => ⟨own, fun z eq => ?_⟩
    exact (Nat.ne_of_lt higher) (congrArg Prod.snd (Root.binding.inj eq).1)
  have fresh : FreshPlacement S a (.binding act root) := by
    intro r mem p loc
    refine ov_overlaps_of_root fun eq => ?_
    rw [(placed r mem p loc).2 (.inl ⟨root, eq⟩)] at eq
    exact new r mem (Root.binding.inj eq).2
  have before (p : Place) (read : KeptRoot s holding callee p.root)
      (off : p.overlaps (.binding act root) = false) : a.store.get? p = atEnd.store.get? p := by
    rw [← emptied_apart empty a.store (q := p) (by
      intro q hq
      obtain rfl := List.mem_singleton.mp (sub q hq)
      simpa only [Place.overlaps, Bool.or_comm] using off)]
    exact same.get? p.path read
  have last : FormsProof.RefsLast S act atEnd.trace a := by
    intro r mem p loc h there refers
    have old := (before p (placed r mem p loc).1 (fresh r mem p loc)).symm.trans there
    obtain rfl := (placed r mem p loc).2 (.inr ⟨h, old, refers⟩)
    refine ⟨rfl, fun _ => ?_⟩
    cases ts : h.targets with
    | none => rw [ts] at refers; cases refers
    | some xs =>
      obtain ⟨i, _, bound, _⟩ := logged (.binding act r.1) h xs old ts
      exact ⟨i, bound⟩
  have write := body_write (M := M) (callee := callee) (holding := holding) (p := .binding act root) events
  obtain ⟨alike, taken⟩ := Arrivals.declare_return (a1 := a1) (args := args) trace laws wf formed decl typed held
    place fresh history write last mine (by
      intro r mem h there
      have old := before (.binding act r.1) (mine r.1)
        (ov_overlaps_of_root fun eq => new r mem (Root.binding.inj eq).2)
      exact within r.1 h (old.symm.trans there))
  exact ⟨alike, taken, written⟩

end Kernel.DescribeProof

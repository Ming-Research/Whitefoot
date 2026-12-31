module

public import Whitefoot.OwnProofs.RowBinding
public import Whitefoot.OwnProofs.RowOwners
public import Whitefoot.OwnProofs.RowEditAccess

/-!
# Part L4, block D, part 5c4d. What the accepted program says of one event

The access proof reads the program's form at the event it proves a case of:
its value writes are own-mode bindings, the machine's names are no
declaration, the bindings an event forms are reference variables, and no
place an event writes, or an update's reference argument, passes through a
measure. This file collects them from the premises of a run.
-/

@[expose] public section


namespace Kernel.RowEditEvents

variable {Ty : Type} [DecidableEq Ty]

/-- No measure is on any location a place resolves to. -/
def Kept (_c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) : Prop :=
  ∀ l ∈ resolve a p, l.throughMeasure = false

/-- What the program's form says of one event. -/
structure EvFacts (c : Ctx Ty) (a : AState Ty) (e : Ev Ty) : Prop where
  own : ∀ x ∈ e.valueWrites, c.body.isOwn x = true
  machine : ∀ x, machineName x = true → c.body.decl? x = none
  refs : ∀ x ∈ e.boundRefs, ∃ t, c.body.decl? x = some (t, .ref)
  begin : ∀ x ∈ e.begun, ∃ t, c.body.decl? x = some (t, .ref)
  keptAssign : ∀ p s, e = .assign p s → Kept c a p
  keptUpdate : ∀ p f args ws, e = .update p f args ws → Kept c a p
  keptSwap : ∀ p q, e = .swap p q → Kept c a p ∧ Kept c a q

section Program

variable {C P : Type} [Code C P]

/-- The binders of an atomic statement of the body are reference variables. -/
theorem atomic_ref (d : RowRun C P Ty) {x : String} (hx : x ∈ d.b.atomicBinders) :
    ∃ t, d.b.decl? x = some (t, .ref) := by
  obtain ⟨node, hn, ev, hev, begun⟩ := Body.mem_atomicBinders.mp hx
  obtain ⟨_, _, _, _, rfl, named⟩ := Ev.begin_of_begun begun
  obtain ⟨t, _, decl, _⟩ := Ev.begun_typed (callsTyped_at d.reached.1.2.2.2.1 d.body hn hev).1 named
  exact ⟨t, decl⟩

/-- The program's form at an event of the run's node. -/
theorem ev_facts_run (d : RowRun C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty}
    (h : d.node.evs = pre ++ e :: post) : EvFacts d.context (d.captures pre).input e := by
  have he : e ∈ d.node.evs := by rw [h]; simp
  have hn : d.whole ∈ d.b.nodes := List.mem_of_getElem? d.atWhole
  obtain ⟨hacc, _, _, htyped, _, _, _, _, hnames, _⟩ := d.reached.1
  have hnode : nodeFormed d.context d.input d.node.evs = true := d.binding_formed
  have ins := Realized.ins_of_stateAt d.body d.state
  have cap : (d.captures pre).input = pre.foldl (fun st e => (evStep d.context st e).1) d.input :=
    (d.capturePositions pre).2.2.1
  have chk := measuresUnwritten_of_accepted hacc d.body d.atWhole ins (d.whole_split h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [nodeFormed, Bool.and_eq_true] at hnode
    have all := List.all_eq_true.mp hnode.1.1.1.2 e he
    exact fun x hx => List.all_eq_true.mp all x hx
  · intro x hx
    cases hd : d.context.body.decl? x with
    | none => rfl
    | some pr =>
      exfalso
      have body := List.all_eq_true.mp hnames d.b (List.mem_of_getElem? d.body)
      have names := (Bool.and_eq_true_iff.mp body).2
      unfold Body.decl? at hd
      obtain ⟨entry, hfind, _⟩ := Option.map_eq_some_iff.mp hd
      have mem := List.mem_of_find?_eq_some hfind
      have eq := List.find?_some hfind
      have hx' : entry.1 = x := by simpa using eq
      have inl : x ∈ ((d.b.params ++ d.b.locals).map (·.1) ++
          (d.b.syms.map (·.2) ++ d.b.nodes.flatMap (·.evs.flatMap Ev.headNames)) ++
          d.b.nodes.flatMap (·.evs.flatMap Ev.names)) :=
        List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨entry, mem, hx'⟩))))
      have := List.all_eq_true.mp names x inl
      simp [hx] at this
  · exact fun x hx => RowBinding.binding_declared (d := d) he hx
  · exact fun x hx => atomic_ref d
      (Body.mem_atomicBinders.mpr ⟨d.whole, List.mem_of_getElem? d.atWhole, e, d.mem_whole he, hx⟩)
  · intro p s eq
    subst eq
    simp only [writesMeasure, List.any_eq_false, Bool.not_eq_true] at chk
    intro l hl
    rw [cap] at hl
    exact chk l hl
  · intro p f args ws eq
    subst eq
    simp only [writesMeasure, Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true] at chk
    intro l hl
    rw [cap] at hl
    exact chk.1 l hl
  · intro p q eq
    subst eq
    simp only [writesMeasure, Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true] at chk
    refine ⟨fun l hl => ?_, fun l hl => ?_⟩
    · rw [cap] at hl
      exact chk.1 l hl
    · rw [cap] at hl
      exact chk.2 l hl

theorem ev_facts (d : RowInput C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty}
    (h : d.node.evs = pre ++ e :: post) : EvFacts d.context (d.captures pre).input e :=
  ev_facts_run d.toRowRun h

end Program

end Kernel.RowEditEvents

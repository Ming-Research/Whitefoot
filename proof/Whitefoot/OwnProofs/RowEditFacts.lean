import Whitefoot.OwnProofs.RowBinding
import Whitefoot.OwnProofs.RowOwners
import Whitefoot.OwnProofs.RowEditAccess

/-!
# Part L4, block D, part 5c4d. What the accepted program says of one event

The access proof reads the program's form at the event it proves a case of:
its value writes are own-mode bindings, the machine's names are no
declaration, the bindings an event forms are reference variables, and no
place an event writes, or an update's reference argument, passes through a
measure. This file collects them from the premises of a run.
-/

namespace Kernel.RowEditEvents

variable {Ty : Type} [DecidableEq Ty]

/-- No measure is on any location a place resolves to. -/
def Kept (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) : Prop :=
  ∀ l ∈ resolve a p, l.throughMeasure = false

/-- What the program's form says of one event. -/
structure EvFacts (c : Ctx Ty) (a : AState Ty) (e : Ev Ty) : Prop where
  own : ∀ x ∈ e.valueWrites, c.body.isOwn x = true
  machine : ∀ x, machineName x = true → c.body.decl? x = none
  refs : ∀ x ∈ e.boundRefs, ∃ t, c.body.decl? x = some (t, .ref)
  begin : ∀ x h g, e = .atomicBegin x h g → ∃ t, c.body.decl? x = some (t, .ref)
  beginMem : ∀ x h g, e = .atomicBegin x h g → x ∈ c.body.atomicBinders
  keptAssign : ∀ p s, e = .assign p s → Kept c a p
  keptUpdate : ∀ p f args ws, e = .update p f args ws → Kept c a p
  keptSwap : ∀ p q, e = .swap p q → Kept c a p ∧ Kept c a q

section Program

variable {C P : Type} [Code C P]

/-- The node of a run is the one `nodeAt?` gives. -/
theorem node_at (d : RowRun C P Ty) :
    nodeAt? d.R.tc d.R.prog d.R.pr d.fn d.j = some (d.context, d.input, d.node) := by
  simp only [nodeAt?, d.body, Realized.ins_of_stateAt d.body d.state, Option.bind_some, id, d.atNode]
  rfl

/-- The binders of an atomic statement of the body are reference variables. -/
theorem atomic_ref (d : RowRun C P Ty) {x : String} (hx : x ∈ d.b.atomicBinders) :
    ∃ t, d.b.decl? x = some (t, .ref) := by
  obtain ⟨node, hn, hmem⟩ := List.mem_flatMap.mp hx
  obtain ⟨ev, hev, hbegin⟩ := List.mem_filterMap.mp hmem
  cases ev with
  | atomicBegin y h g =>
    have hy : y = x := by simpa using hbegin
    subst hy
    have typed := (callsTyped_at d.reached.1.2.2.2.1 d.body hn hev).1
    simp only [evTyped] at typed
    split at typed <;> first | contradiction | exact ⟨_, ‹_›⟩
  | _ => simp at hbegin

/-- The program's form at an event of the run's node. -/
theorem ev_facts (d : RowContext C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty}
    (h : d.node.evs = pre ++ e :: post) : EvFacts d.context (d.captures pre).input e := by
  have he : e ∈ d.node.evs := by rw [h]; simp
  have hn : d.node ∈ d.b.nodes := List.mem_of_getElem? d.atNode
  obtain ⟨_, hform, _, htyped, _, _, _, _, hnames, hmeasures, _⟩ := d.reached.1
  have hnode : nodeFormed d.context d.input d.node.evs = true :=
    nodeFormed_of_programFormed hform (node_at d.toRowRun)
  have ins := Realized.ins_of_stateAt d.body d.state
  have cap : (d.captures pre).input = pre.foldl (fun st e => (evStep d.context st e).1) d.input :=
    (d.capturePositions pre).2.2.1
  unfold measuresKept at hmeasures
  have chk := RowOwners.evs_check _ hmeasures d.body d.atNode ins h
  dsimp only at chk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
      have inl : x ∈ ((d.b.params ++ d.b.locals).map (·.1) ++ d.b.syms.map (·.2) ++
          d.b.nodes.flatMap (·.evs.flatMap Ev.names)) :=
        List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨entry, mem, hx'⟩))))
      have := List.all_eq_true.mp names x inl
      simp [hx] at this
  · exact fun x hx => RowBinding.binding_declared (d := d) he hx
  · intro x hh g eq
    subst eq
    have typed := (callsTyped_at htyped d.body hn he).1
    simp only [evTyped] at typed
    split at typed <;> first | contradiction | exact ⟨_, ‹_›⟩
  · intro x hh g eq
    subst eq
    exact List.mem_flatMap.mpr ⟨d.node, hn, List.mem_filterMap.mpr ⟨_, he, rfl⟩⟩
  · intro p s eq
    subst eq
    dsimp only at chk
    intro l hl
    rw [cap] at hl
    have := List.all_eq_true.mp chk l hl
    simpa using this
  · intro p f args ws eq
    subst eq
    dsimp only at chk
    intro l hl
    rw [cap] at hl
    have := List.all_eq_true.mp (Bool.and_eq_true_iff.mp chk).1 l hl
    simpa using this
  · intro p q eq
    subst eq
    dsimp only at chk
    have both := Bool.and_eq_true_iff.mp chk
    refine ⟨fun l hl => ?_, fun l hl => ?_⟩
    · rw [cap] at hl
      simpa using List.all_eq_true.mp both.1 l hl
    · rw [cap] at hl
      simpa using List.all_eq_true.mp both.2 l hl

end Program

end Kernel.RowEditEvents

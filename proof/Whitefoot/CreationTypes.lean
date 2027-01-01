module

public import Whitefoot.OwnProofs.MemberStack
public import Whitefoot.OwnProofs.SuppliedCreation
public import Whitefoot.EntryHandleTypes
public import Whitefoot.RetainedHandles
public import Whitefoot.ConcurrencyProof.HandleRows
public import Whitefoot.ConcurrencyProof.MemberOtherSteps
public import Whitefoot.OwnProofs.RowTyped
public import Whitefoot.OwnProofs.WholeRuns
public import Whitefoot.OwnProofs.WordsThere

/-! # The creation types used at a step

The initial list is supplied by the call of the entry. A history may
extend it only with fresh creations of the actual kind. The ownership
proof supplies the typed occurrences, independently of the proof that
a handle path has a type.
-/

@[expose] public section


namespace Kernel

open HandleTypes RootChanges

variable {C P T : Type} {m n : Machine P} {H : CreationList T} {tc : TypeCells T}

/-- At a cut, every recorded creation still has its kind. Dead objects
remain in the registry. -/
structure CreationTypesAt (m : Machine P) (H : CreationList T) : Prop where
  once : ∀ o a b, (o, a) ∈ H → (o, b) ∈ H → a = b
  kinds : ∀ o k t, (o, k, t) ∈ H → KindIs m o k

/-- TYPE-12 on the types used here. A malformed nominal instantiation
without a content argument need not have an object type. -/
def HandleObjects (tc : TypeCells T) (t : T) : Prop :=
  ∀ u, TypeReaches tc t u → tc.handle u = true → ∃ kt, tc.object u = some kt

namespace CreationTypesAt

theorem shared (types : CreationTypesAt m H) {t u : T} {v : Owned} {o : ObjId} {l : Path}
    (objects : HandleObjects tc t) (good : GoodHeld tc H t (.owned v))
    (get : v.at? l = some (.handle o)) (ty : typeAtPath tc t v l = some u)
    (handle : tc.handle u = true) (actual : KindIs m o .shared) : (tc.state u).isSome = true := by
  obtain ⟨⟨k, a⟩, obj⟩ := objects u (SourceHandles.reaches l.length l t u v (Nat.le_refl _) ty) handle
  have listed := good o (k, a) (mem_typed.mpr ⟨l, u, get, ty, handle, obj⟩)
  obtain ⟨x, found, kind⟩ := types.kinds o k a listed
  obtain ⟨y, here, eq⟩ := actual
  obtain rfl := Option.some.inj (found.symm.trans here)
  rw [← kind, eq] at obj
  simp [TypeCells.state, obj]

variable [Code C P] {c : C} {env : Env}

theorem start {nodes : NodeMap P T} {ot : Nat → T}
    (input : EntryCreationTypes (Code.entryStart c) nodes ot H) :
    CreationTypesAt (Machine.start c : Machine P) H where
  once := by
    rintro o ⟨k, t⟩ ⟨q, u⟩ a b
    obtain ⟨i, x, get, rfl, rfl, rfl⟩ := (input.listed _ _ _).mp a
    obtain ⟨j, y, read, eq, rfl, rfl⟩ := (input.listed _ _ _).mp b
    cases eq
    cases Option.some.inj (get.symm.trans read)
    rfl
  kinds := by
    intro o k t mem
    obtain ⟨i, x, get, rfl, rfl, rfl⟩ := (input.listed _ _ _).mp mem
    exact ⟨_, Machine.start_obj?_of_get get, rfl⟩

theorem kept (types : CreationTypesAt m H) {src : StepSource}
    (path : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n) :
    CreationTypesAt n H where
  once := types.once
  kinds := by
    intro o k t mem
    obtain ⟨x, get, eq⟩ := types.kinds o k t mem
    have life := (OtherStep.Inv.step (OtherStep.Inv.path path (OtherStep.Inv.start c)) step).life o
    rw [get] at life
    cases h : n.obj? o with
    | none => rw [h] at life; cases life
    | some y =>
      rw [h] at life
      exact ⟨y, h, life.1.trans eq⟩

end CreationTypesAt

/-- A provider of the history supplies only its change at one step.
The same relation tracks the ownership evidence used at that cut. -/
structure CreationHistory (c : C) [Code C P] (env : Env) (last : Machine P)
    (track : Machine P → CreationList T → Prop) (initial : CreationList T) : Prop where
  first : track (Machine.start c) initial
  next : ∀ m n s, Reaches c env (Machine.start c) m → stepAt c env m s = some n →
    Reaches c env n last → ∀ H, track m H → CreationTypesAt m H →
    track n H ∨ ∃ o k t, m.obj? o = none ∧ KindIs n o k ∧ track n ((o, k, t) :: H)

variable [Code C P] {c : C} {env : Env} {last : Machine P}
  {track : Machine P → CreationList T → Prop} {initial : CreationList T}

/-- The machine's own trail starts with the same list as the count.
Only a creation extends it, with the kind of the new registry entry. -/
theorem CreationHistory.of_run (R : Realized C P T) (last : Machine P) :
    CreationHistory R.code R.env last (Trail R.run) (HandleTypes.startCreations R.run) where
  first := .start ((Realized.run_at (R := R)).mpr (.refl _)).1
  next m n src _ step _ H trail _ := by
    have goes : R.run.Goes m src n := step
    by_cases made : ∃ s o t, src = .strand s ∧ Creates R.run m s o t
    · obtain ⟨s, o, ⟨k, t⟩, rfl, created⟩ := made
      have next := Trail.made trail created goes
      exact .inr ⟨o, k, t, (creates_fresh created).1, listed_kind next o (k, t) List.mem_cons_self, next⟩
    · exact .inl (.kept trail (fun s o t eq created => made ⟨s, o, t, eq, created⟩) goes)

theorem CreationHistory.before (history : CreationHistory c env last track initial)
    (first : CreationTypesAt (Machine.start c : Machine P) initial)
    (path : Reaches c env (Machine.start c) m) (rest : Reaches c env m last) :
    ∃ H, track m H ∧ CreationTypesAt m H := by
  refine SerialJoins.along (last := last) (I := fun u => ∃ H, track u H ∧ CreationTypesAt u H)
    ?_ path (.refl _) ⟨initial, history.first, first⟩ rest
  rintro u v s reach step tail ⟨H, recorded, types⟩
  have kept := types.kept reach step
  rcases history.next u v s reach step tail H recorded types with same | ⟨o, k, t, fresh, kind, new⟩
  · exact ⟨H, same, kept⟩
  have absent : ∀ a, (o, a) ∉ H := by
    rintro ⟨q, b⟩ mem
    obtain ⟨_, found, _⟩ := types.kinds o q b mem
    rw [fresh] at found
    contradiction
  refine ⟨_, new, ?_, ?_⟩
  · intro x a b left right
    rcases List.mem_cons.mp left with eq | old
    · cases eq
      rcases List.mem_cons.mp right with eq | old
      · cases eq; rfl
      · exact (absent _ old).elim
    · rcases List.mem_cons.mp right with eq | other
      · cases eq; exact (absent _ old).elim
      · exact kept.once x a b old other
  · intro x q b mem
    rcases List.mem_cons.mp mem with eq | old
    · cases eq; exact kind
    · exact kept.kinds x q b old

namespace HandleOrigin

variable {table : TypeTable} {number : T → Nat} {valid : T → Prop} {decision : T}
  {rootTy : Machine P → Root → Option T}

/-- Every stored owner has the shape of its remaining parts. The list
of typed occurrences comes from ownership, not from this shape. -/
def RootEvidence (tc : TypeCells T) (rootTy : Machine P → Root → Option T)
    (m : Machine P) (H : CreationList T) : Prop :=
  ∀ r t v, rootTy m r = some t → m.store.root? r = some (.owned v) →
    v.handles = [] ∨ (HandleObjects tc t ∧ HandleTypes.Good tc H m.store r t ∧ ∃ holes, Retained tc t v holes)

omit [Code C P] in
theorem at_roots (types : CreationTypesAt m H) (roots : RootEvidence tc rootTy m H) :
    SharedHandlesTyped tc rootTy m := by
  intro p o v t decl stored get shared
  rcases roots p.root t v decl stored with empty | ⟨objects, good, holes, shape⟩
  · exact (bare_of_handles empty _ _ get).elim
  obtain ⟨u, ty, handle⟩ := shape.path stored get
  obtain ⟨x, mem, kind⟩ := StarterPlaces.shared_iff.mp shared
  have eq : x = o := List.mem_singleton.mp mem
  subst x
  exact ⟨u, ty, handle, types.shared objects (good.root stored) get ty handle kind⟩

omit [Code C P] in
/-- Typed.roots supplies the registry for ordinary declared roots.
The remaining shape includes the pending releases of the frame. -/
theorem ordered_root [DecidableEq T] {R : SeqRun C P T} (typed : Typed R H m)
    {r : Root} {t : T} {v : Owned} (decl : TypedRoot R H m.strands r t)
    (objects : HandleObjects R.tc t) {holes : List Path} (shape : Retained R.tc t v holes) :
    HandleObjects R.tc t ∧ HandleTypes.Good R.tc H m.store r t ∧ ∃ ex, Retained R.tc t v ex :=
  ⟨objects, typed.roots r t decl, holes, shape⟩

theorem handlesLie (first : CreationTypesAt (Machine.start c : Machine P) initial)
    (history : AfterRaceFree c env fun m => CreationHistory c env m track initial)
    (roots : ∀ m H, track m H → RootEvidence tc rootTy m H) :
    HandlesLieAtHandleTypes c env tc rootTy := by
  intro a b s path free step u v src before current rest
  obtain ⟨H, tracked, types⟩ := (history a b s path free step).before first before (.step _ _ _ src current rest)
  exact at_roots types (roots u H tracked)

/-- For an ordered frame, obtain the carried occurrences from the
existing row proof at the last event of the creating node. -/
theorem ordered_creation [DecidableEq T] {R : SeqRun C P T} {s : StrandId}
    {st : Strand P} {f : Frame P} {u : Store} {es : List RowEvent} {k : ObjKind}
    {walk : Owned → List ObjId} {v : Owned} {d : Place} {next : P}
    {fn j : Nat} {b : Body T} {node : Node T} {x : String} {src : Src T} {t : T}
    (types : CreationTypesAt m H) (rows : R.RowsKeepHandleTypesAt m)
    (plain : literalsWithoutHandles R.prog = true) (reach : R.Reached m)
    (run : R.AgreedRun m) (registry : HandleMoves.Registry m) (typed : Typed R H m)
    (running : R.Running m s st f)
    (res : R.result m st f = .ok u es (.create k walk v d next))
    (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b)
    (atNode : b.nodes[j]? = some node) (lastEvent : node.evs.getLast? = some (.share x src t)) :
    GoodHeld R.tc H t (.owned v) := by
  have row := row_typed rows plain reach run registry types.once typed running res point body atNode
  exact fun o a mem => row.2 _ (Ev.mem_of_getLast? lastEvent) (o, a) mem

end HandleOrigin
end Kernel

namespace Kernel

open HandleTypes

variable {C P T : Type} [Code C P] {c : C} {env : Env} {last : Machine P}
  {tc : TypeCells T} {nodes : NodeMap P T} {prog : OwnProgram T}
  {track : Machine P → CreationList T → Prop} {initial : CreationList T}
  {table : TypeTable} {number : T → Nat} {valid : T → Prop} {decision : T}

/-- On source rows creationType reads the last share event. A linked
constructor must identify both phases and justify their controls. -/
def ActualCreationSite (c : C) (nodes : NodeMap P T) (prog : OwnProgram T)
    (f : Frame P) (k : ObjKind) (walk : Owned → List ObjId) (d : Place) (next : P) (t : T) : Prop :=
  nodes.creationType prog f.point k = some t ∧
    (nodes.node f.point ≠ none ∨
      ∃ i, nodes.creationResume i f.point next = true ∧ d = Prelude.resultPlace f.act ∧
        CreationFlow c f.point next k walk)

/-- A constructor called above a member keeps the same activation,
result binding and instance index at both points. -/
theorem ActualCreationSite.own {f : Frame P} {k : ObjKind} {walk : Owned → List ObjId}
    {d : Place} {next : P} {t : T}
    (site : ActualCreationSite c nodes prog f k walk d next t) :
    ActualCreationSite (InOrder.Program.mk c) (InOrder.nodes nodes) prog
      (InOrder.own f) k walk d (.own next) t := by
  obtain ⟨lookup, source | ⟨i, marks, dest, flow⟩⟩ := site
  · exact ⟨lookup, .inl source⟩
  · exact ⟨lookup, .inr ⟨i, marks, dest, InOrder.creation_flow flow⟩⟩

/-- Use the selected definition and the actual result of the row to
recover the site. Only the map's correspondence at the two points is
needed from the caller. -/
theorem SuppliedCreation.Classified.site {code : Prelude.LinkedCode P} {cells : TypeCells Ty}
    {points : NodeMap (Prelude.CallPoint P) Ty} {program : OwnProgram Ty}
    {m : Machine (Prelude.CallPoint P)} {st : Strand (Prelude.CallPoint P)} {f : Frame (Prelude.CallPoint P)}
    {store : Store} {events : List RowEvent} {k : ObjKind} {walk : Owned → List ObjId}
    {v : Owned} {d : Place} {next : Prelude.CallPoint P}
    (classified : SuppliedCreation.Classified code cells points) (absent : points.node f.point = none)
    (ran : execRow st.reach (Code.rowAt code f.point f.act) m.store [] =
      .ok store events (.create k walk v d next))
    (marks : ∀ i, f.point = .enter i → next = .resume i →
      points.creationResume i f.point next = true) :
    ∃ t, ActualCreationSite code points program f k walk d next t ∧ walk = releaseWalk cells t := by
  rcases classified _ _ _ _ _ _ _ _ _ _ _ absent ran with ⟨link, mapped⟩ | object
  · obtain ⟨_, _, rfl, eq, _, dst, i, pt, resume⟩ :=
      SuppliedCreation.row (m := m) (st := st) (f := f) link ran
    refine ⟨SuppliedCreation.content, ⟨mapped.lookup, .inr ⟨i, marks i pt resume, dst, ?_⟩⟩, eq⟩
    rw [pt] at link
    rw [pt, resume, eq]
    exact link.flow
  obtain ⟨t, lookup, eq, dst, ⟨i, pt, resume⟩, _⟩ :=
    object.row (prog := program) (m := m) (st := st) (f := f) ran
  exact ⟨t, ⟨lookup, .inr ⟨i, marks i pt resume, dst, object.flow ran⟩⟩, eq⟩

open Prelude in
/-- The tracked list need not exist until the history proof supplies
it. Shape and the executed walk already hold before that choice. -/
theorem SuppliedCreation.Classified.facts {code : LinkedCode P} {cells : TypeCells Ty}
    {points : NodeMap (CallPoint P) Ty} {program : OwnProgram Ty}
    {m : Machine (CallPoint P)} {st : Strand (CallPoint P)} {f : Frame (CallPoint P)}
    {store : Store} {events : List RowEvent} {k : ObjKind} {walk : Owned → List ObjId}
    {v : Owned} {d : Place} {next : CallPoint P}
    {tracked : Machine (CallPoint P) → CreationList Ty → Prop}
    {index : Ty → Nat} {well : Ty → Prop}
    (classified : SuppliedCreation.Classified code cells points) (absent : points.node f.point = none)
    (ran : execRow st.reach (Code.rowAt code f.point f.act) m.store [] =
      .ok store events (.create k walk v d next))
    (marks : ∀ i, f.point = .enter i → next = .resume i →
      points.creationResume i f.point next = true)
    (word : SuppliedCreation.Entry code cells f.point →
      fitsTy cells SuppliedCreation.content SuppliedCreation.initial = true)
    (input : SuppliedCreation.ObjectEntry code cells points f.point →
      ∀ (i : Nat) (sel : Specialization) (param : BoundaryParam Ty), f.point = .enter i →
        (code.definitions[i]?.bind (·.selected)) = some sel → sel.fn.boundary.params = [param] →
        let q := (Place.binding f.act param.name).redirectBy st.reach.redirect
        holdsFitExcept cells m.store param.type q [] = true ∧
        ∀ H, tracked m H ∧ CreationTypesAt m H →
          ∀ o u, HandleTypes.HeldAt cells m.store q param.type o u → (o, u) ∈ H)
    (frozen : ∀ t, points.creationType program f.point k = some t → k = .frozen →
      FrozenTypeCases table index well t ∧ HandleObjects cells t) :
    ∃ t, ActualCreationSite code points program f k walk d next t ∧
      walk = releaseWalk cells t ∧ fitsTy cells t v = true ∧
      (k = .frozen → FrozenTypeCases table index well t ∧ HandleObjects cells t) ∧
      ∀ H, tracked m H → CreationTypesAt m H → GoodHeld cells H t (.owned v) := by
  obtain ⟨t, site, release⟩ :=
    classified.site (program := program) (m := m) (st := st) (f := f) absent ran marks
  obtain ⟨u, lookup, _, fit, held⟩ := classified.contents (prog := program)
    (m := m) (st := st) (f := f) (eligible := fun H => tracked m H ∧ CreationTypesAt m H)
    absent ran word input
  have same : u = t := Option.some.inj (lookup.symm.trans site.1)
  subst u
  exact ⟨t, site, release, fit, frozen t site.1, fun H h typed => held H ⟨h, typed⟩⟩

/-- Both sources of creation must account for the walk, the content
type, the frozen case and every handle carried by the created value. -/
def ActualCreationFacts (c : C) (env : Env) (last : Machine P) (tc : TypeCells T)
    (nodes : NodeMap P T) (prog : OwnProgram T) (track : Machine P → CreationList T → Prop)
    (table : TypeTable) (number : T → Nat) (valid : T → Prop) : Prop :=
  OnTakenRows c env last fun m f _ ctl =>
    match ctl with
    | .create k walk v d next =>
      ∃ t, ActualCreationSite c nodes prog f k walk d next t ∧
        walk = releaseWalk tc t ∧ fitsTy tc t v = true ∧
        (k = .frozen → FrozenTypeCases table number valid t ∧ HandleObjects tc t) ∧
        ∀ H, track m H → CreationTypesAt m H → GoodHeld tc H t (.owned v)
    | _ => True

private theorem listsFromHistory [DecidableEq T] (law : LawfulCells tc)
    (agree : HandleTypeAgreement tc table number valid decision)
    {entry : Option (Body T)} {constants : List (String × T × Owned)}
    {ct : String → T} {ot : Nat → T}
    (typed : StartTyped tc entry constants (Code.entryStart (P := P) c) ct ot)
    (types : EntryCreationTypes (Code.entryStart c) nodes ot initial)
    (held : EntryHandleTypes tc (Code.entryStart c) initial ct ot entry)
    (checked : ∀ (i : Nat) (x : StartObject), (Code.entryStart c).objects[i]? = some x → x.kind = .frozen →
      (Machine.start c : Machine P).holdsShared (.owned x.value) = false)
    (history : CreationHistory c env last track initial)
    (rows : ActualCreationFacts c env last tc nodes prog track table number valid) :
    CreationsListHandles c env last := by
  refine ⟨?_, HandleOrigin.chosen_lists law agree (Code.entryStart_formed c) typed types held checked⟩
  intro m st f fs u es k walk v dest next taken mem mode pending stack result
  have facts := rows m st f fs u es _ taken mem mode pending stack result
  obtain ⟨t, _, rfl, fit, frozen, passed⟩ := facts
  have walks := derivedWalksListHandles T tc t
  cases k with
  | shared => trivial
  | word => exact walks.2
  | frozen =>
    obtain ⟨check, objects⟩ := frozen rfl
    obtain ⟨reach, n, step, rest⟩ := taken
    obtain ⟨H, recorded, kinds⟩ := history.before (CreationTypesAt.start types) reach
      (.step _ _ _ (.strand st.id) step rest)
    have good : GoodHeld tc H t (.owned v) := passed H recorded kinds
    refine ⟨walks.1 law v fit, HandleOrigin.frozen agree check ?_⟩
    intro o l get shared
    obtain ⟨a, ty, handle⟩ := HandleOrigin.fit_path fit (by intro p h; cases h) get
    exact ⟨a, ty, kinds.shared objects good get ty handle shared⟩

theorem creationsListHandles [DecidableEq T] (law : LawfulCells tc)
    (agree : HandleTypeAgreement tc table number valid decision)
    {meets : (Nat → T) → Prop} {entry : Option (Body T)}
    {constants : List (String × T × Owned)}
    (_formed : StartFormed tc entry (Code.entryStart (P := P) c) meets constants)
    (source : ∃ ct ot H, StartTyped tc entry constants (Code.entryStart c) ct ot ∧ meets ot ∧
      EntryCreationTypes (Code.entryStart c) nodes ot H ∧
        EntryHandleTypes tc (Code.entryStart c) H ct ot entry ∧
        (∀ i x, (Code.entryStart c).objects[i]? = some x → x.kind = .frozen →
          FrozenTypeCases table number valid (ot i)) ∧ CreationHistory c env last track H)
    (rows : ActualCreationFacts c env last tc nodes prog track table number valid) :
    CreationsListHandles c env last := by
  obtain ⟨_, _, _, typed, _, types, held, checked, history⟩ := source
  exact listsFromHistory law agree typed types held
    (fun i x get kind => HandleOrigin.entry_frozen agree (checked i x get kind) (typed.objects i x get).1)
    history rows

/-- Start the actual trail with the object declarations used to type the
caller. Later creations still need the checked type at their own site. -/
theorem Realized.creationLists [DecidableEq T] (R : Realized C P T) (last : Machine P)
    (law : LawfulCells R.tc) (agree : HandleTypeAgreement R.tc table number valid decision)
    {entry : Option (Body T)} {constants : List (String × T × Owned)}
    {ct : String → T} {ot : Nat → T}
    (typed : StartTyped R.tc entry constants (Code.entryStart (P := P) R.code) ct ot)
    (types : EntryCreationTypes (Code.entryStart R.code) R.nodeOf ot initial)
    (held : EntryHandleTypes R.tc (Code.entryStart R.code) initial ct ot entry)
    (safe : HandleOrigin.FrozenContents (Code.entryStart R.code))
    (rows : ActualCreationFacts R.code R.env last R.tc R.nodeOf R.prog (Trail R.run) table number valid) :
    CreationsListHandles R.code R.env last :=
  listsFromHistory law agree typed (EntryCreationTypes.canonical types.read) (held.canonical types)
    (fun _ _ get kind => safe.excludes get kind) (CreationHistory.of_run R last) rows

end Kernel

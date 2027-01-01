module

public import Whitefoot.DescribeProof.Expressions.RunParent
public import Whitefoot.DescribeProof.Expressions.OwnNames
public import Whitefoot.DescribeProof.Expressions.RunOperands
public import Whitefoot.DescribeProof.Expressions.PlacePremises
public import Whitefoot.DescribeProof.FormalsApart
public import Whitefoot.DescribeProof.Forms.Evaluating

/-! # Where a run formed in a place comes from (#2272)

A place may have several ranges. Each later one divides an element of the run before it, so
its source is that run and not a binding. The run an act forms has its elements below the
root of its target (`run_origins`): where a binding holds the run divided, that binding
shows it, and where none does, the run was formed earlier in the same place and nothing
ended it since.
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend

section State

variable {σ : StateSetting}

open RootTypes in
/-- Every target of a run that a place formed is a run, also after further acts. -/
theorem run_targets (laws : StateLaws σ) {S : State σ} {rd : ActReads σ} {ref : String} {fuel : Nat}
    {run : RunBorrow} {e : Tree} {acts rest : List (Act σ)} {made : RunSource}
    (ran : runActs rd ref fuel run e = some (acts, made)) (wf : S.WellFormed = true)
    (formed : S.actsFormed (acts ++ rest) = true) :
    let T := S.applyAll (acts ++ rest)
    ∀ t ∈ T.targetsOf T.nodes.length ref, t.capture.isRun = true := by
  obtain ⟨first, tail⟩ := formed_append formed
  have ready := applyAll_wf laws (wellFormed_iff.1 wf) first
  obtain ⟨_, _, typed, ts, _, node, _, all⟩ := run_value laws ran (wellFormed_iff.1 wf) first
  have keeps := keeps_acts laws ready tail
  have self := canon_of_has ready.wellFormed (has_of_mem (node?_mem node).1)
  have canon := (keeps.names.canon (known_of_ty typed)).trans self
  have there := keeps.nodes _ _ node
  rw [← State.applyAll_append] at canon there
  intro T t mem
  cases eq : T.nodes with
  | nil =>
    have inside := (node?_mem there).1
    change _ ∈ T.nodes at inside
    rw [eq] at inside
    cases inside
  | cons =>
    change T.canon ref = ref at canon
    change T.node? ref = _ at there
    rw [eq, List.length_cons, State.targetsOf, State.targetsVia, canon, there] at mem
    exact all t mem

/-- The acts of a run before the ones that form it only evaluate. -/
theorem RunActsOf.operand_acts {rd : ActReads σ} {name lo hi : String} {fuel : Nat} {run : RunBorrow} {e : Tree}
    {bs ls us form : List (Act σ)} {at1 : PlaceAt} {ty : σ.Ty} {made : RunSource}
    (parts : RunActsOf rd name fuel run e bs at1 ls lo us hi ty made form) :
    Formed.ArgumentActs (bs ++ ls ++ us) := by
  have walks := Formed.argument_walks rd fuel
  intro act mem
  rcases List.mem_append.mp mem with left | upper
  · rcases List.mem_append.mp left with base | lower
    · exact walks.place _ _ _ parts.base act base
    · exact walks.atom _ _ _ parts.lower act lower
  · exact walks.atom _ _ _ parts.upper act upper

end State

section Edge

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree} {S : State (R.setting src)} {a b c : ArrivalAt (R.setting src)}
  {held inputs out : SValuation → Prop} {w : SValuation} {h : Held} {tr ty : (R.setting src).Ty} {t : RefTarget}
  {init later : List (Act (R.setting src))} {name len lo hi : String} {mode : RangeMode} {e : Term}

/-- Where no binding holds a run that a place formed and a later act divides, no act
between the two can have ended it. -/
theorem run_unended (given : OperandPremises env start received m prior s f K fn rd q written)
    {ref : String} {fuel : Nat} {run : RunBorrow} {body : Tree} {acts suffix : List (Act (R.setting src))}
    {source : RunSource} {act : Act (R.setting src)}
    (ran : runActs rd ref fuel run body = some (acts, source))
    (edge : OnEdge R src m prior s f ((acts ++ suffix) ++ act :: later) S b held)
    (taken : ActsTaken (R.setting src) S (acts ++ suffix) b c held out)
    (evals : Formed.ArgumentActs (acts ++ suffix)) (parent : ref ∈ act.divides) (holds : out w)
    (covers : CoversUnder (R.setting src) (S.applyAll (acts ++ suffix)) c w)
    (type : (S.applyAll (acts ++ suffix)).tyOf ((S.applyAll (acts ++ suffix)).canon ref) = some tr)
    (refers : (R.setting src).referent tr = some ty) (empty : (S.applyAll (acts ++ suffix)).holdersOf ref = []) :
    ∀ step ∈ suffix, step.mayEnd = false := by
  obtain ⟨pre, last, cut, main⟩ := run_last ran
  have whole : acts ++ suffix = pre ++ (last :: suffix) := by
    rw [cut, List.append_assoc]
    rfl
  rw [whole] at edge taken covers type empty evals
  rw [List.append_assoc pre] at edge
  rw [State.applyAll_append] at covers type empty
  obtain ⟨_, _, before, remaining⟩ := taken_split pre taken
  exact (given.divided_unheld (init := last :: suffix) (act := act) (rest := later) (onEdge_after edge before) remaining
    (fun x inside => evals x (List.mem_append_right _ inside)) rfl main parent holds covers type refers empty).1

/-- A run formed at a known root, whether of storage or of the run a binding holds. -/
private theorem interval_origins (given : OperandPremises env start received m prior s f K fn rd q written)
    {root : String} {path : SPath} {result : (R.setting src).Ty} {parent : Option String}
    (edge : OnEdge R src m prior s f
      (init ++ .formRange name len root path result (.interval mode lo hi parent) e :: later) S b held)
    (taken : ActsTaken (R.setting src) S init b a held inputs) (evals : Formed.ArgumentActs init)
    (bound : ∀ x, parent = some x → FirstRead S init x)
    (last : ActsTaken (R.setting src) (S.applyAll init)
      [.formRange name len root path result (.interval mode lo hi parent) e] a c inputs out) (holds : out w) :
    let T := (S.applyAll init).perform (.formRange name len root path result (.interval mode lo hi parent) e)
    CoversUnder (R.setting src) T c w → contentIn (evalAll (R.setting src) w T) (T.canon name) = some h →
    T.tyOf (T.canon name) = some tr → (R.setting src).referent tr = some ty →
    (T.targetsOf T.nodes.length name).filter (RefTarget.selected w (evalAll (R.setting src) w T)) = [t] →
    RunOrigins T w c t.root h ty := by
  intro T covers content type refers one
  obtain ⟨_, _, prem⟩ := given.premises
  have here := onEdge_after edge taken
  obtain ⟨wf, ok⟩ := here.formed prem.accepts prem.reads prem.laws
  have formed := (RootTypes.formed_cons ok).1
  have made := from_one last w holds
  obtain ⟨_, _, source⟩ := KnownReferents.FixedSource.interval formed
  change ((S.applyAll init).perform _).tyOf (((S.applyAll init).perform _).canon name) = some tr at type
  unfold State.tyOf at type
  rw [source.canon, source.node] at type
  have resultEq : result = tr := Option.some.inj type
  subst result
  cases parent with
  | none =>
    have entry : HeldReferences.HasEntry (S.applyAll init) := by
      obtain ⟨initial, _, before, tail, _, listed, state, _⟩ := here
      rw [List.append_assoc] at listed
      rw [state]
      exact HeldReferences.transfer_entry (FormalsApart.runsKnown given.covered given.formed prem) prem.accepts listed
    obtain ⟨_, selected, _, _, _, origin⟩ :=
      RunOrigins.direct_taken prem.laws entry formed made covers content refers
    obtain rfl := (List.cons.inj (selected.symm.trans one)).1
    exact origin
  | some parent =>
    obtain ⟨same, u, batch, admitted, before, fresh, took, afterAct, value⟩ :=
      IntervalInput.formRange prem.laws wf formed made covers content
    subst c
    obtain ⟨names, tail, ready, kept⟩ := given.run_operands_at here admitted before
    have valid : PassedLive.ParentValid (S.applyAll init) a u parent :=
      PassedLive.parent_valid List.mem_cons_self fresh took
    have supplied : Later (S.applyAll init) (S.applyAll init) u (u.supply batch) := .supply wf fresh
    obtain ⟨_, selected, _, _, _, origin⟩ :=
      RunOrigins.parent_taken prem.laws formed took afterAct value (ty := ty) (fun rb es ks found => by
        rw [evalAll_supply u _ batch fresh] at found
        obtain ⟨known, typed, target, picked, rootEq, _, current⟩ :=
          RunOrigins.interval_parent prem.laws wf ready kept formed refers found
        rw [← rootEq]
        refine RunOrigins.later ?_ supplied
        exact (given.divided_paths
          (act := .formRange name len root path tr (.interval mode lo hi (some parent)) e)
          edge taken evals (bound parent rfl) List.mem_cons_self prem.laws wf ready.plain
          valid known current admitted before found typed refers picked).1)
    obtain rfl := (List.cons.inj (selected.symm.trans one)).1
    exact origin

/-- A slice of the whole of what a binding holds. -/
private theorem slice_origins (given : OperandPremises env start received m prior s f K fn rd q written)
    {parent : String} {result : (R.setting src).Ty}
    (edge : OnEdge R src m prior s f (init ++ .slice name len parent mode lo hi result e :: later) S b held)
    (taken : ActsTaken (R.setting src) S init b a held inputs) (evals : Formed.ArgumentActs init)
    (bound : FirstRead S init parent) (runs : SliceRuns (S.applyAll init) a inputs parent)
    (last : ActsTaken (R.setting src) (S.applyAll init) [.slice name len parent mode lo hi result e] a c inputs out)
    (holds : out w) :
    let T := (S.applyAll init).perform (.slice name len parent mode lo hi result e)
    CoversUnder (R.setting src) T c w → contentIn (evalAll (R.setting src) w T) (T.canon name) = some h →
    T.tyOf (T.canon name) = some tr → (R.setting src).referent tr = some ty →
    (T.targetsOf T.nodes.length name).filter (RefTarget.selected w (evalAll (R.setting src) w T)) = [t] →
    RunOrigins T w c t.root h ty := by
  intro T covers content type refers one
  obtain ⟨_, _, prem⟩ := given.premises
  have here := onEdge_after edge taken
  obtain ⟨wf, ok⟩ := here.formed prem.accepts prem.reads prem.laws
  have formed := (RootTypes.formed_cons ok).1
  have made := from_one last w holds
  have output := KnownReferents.FixedSource.slice formed
  change ((S.applyAll init).perform _).tyOf (((S.applyAll init).perform _).canon name) = some tr at type
  unfold State.tyOf at type
  rw [output.canon, output.node] at type
  have resultEq : result = tr := Option.some.inj type
  subst result
  refine (RunOrigins.slice_output prem.laws wf formed made covers content refers one ?_).2
  intro u admitted before valid target selected
  obtain ⟨_, _, ready, _⟩ := given.run_operands_at here admitted before
  obtain ⟨places, ⟨_, current⟩, rangeType⟩ :=
    RunOrigins.slice_input prem.laws formed (runs u admitted before) selected
  constructor
  · intro base es ks value
    have typed := rangeType base es ks value
    exact (given.divided_paths (act := .slice name len parent mode lo hi tr e)
      edge taken evals bound List.mem_cons_self prem.laws wf ready.plain valid
      places current admitted before value typed refers selected).1
  · intro base ks storage value typed
    obtain ⟨_, parentType, parentRef⟩ := Option.bind_eq_some_iff.1 typed
    exact (given.divided_paths (act := .slice name len parent mode lo hi tr e)
      edge taken evals bound List.mem_cons_self prem.laws wf ready.plain valid
      places current admitted before value parentType parentRef selected).1

/-- What a run formed earlier in the place gives of its elements where the next range projects one. -/
private structure EarlierRun (S : State (R.setting src)) (a : ArrivalAt (R.setting src)) (inputs : SValuation → Prop)
    (ref : String) : Prop where
  runs : ∀ t ∈ S.targetsOf S.nodes.length ref, t.capture.isRun = true
  origins : ∀ u, inputs u → CoversUnder (R.setting src) S a u → PassedLive.ParentValid S a u ref →
    S.placesKnown ref = true → ∀ parent : RefTarget, ∀ ver, S.rootVer parent.root = some ver →
    ∀ g rt base, contentIn (evalAll (R.setting src) u S) (S.canon ref) = some g →
    S.tyOf (S.canon ref) = some rt → (R.setting src).referent rt = some base →
    (S.targetsOf S.nodes.length ref).filter (RefTarget.selected u (evalAll (R.setting src) u S)) = [parent] →
    RunOrigins S u a parent.root g base

/-- A slice of a place below a reference, which the act before it projects. -/
private theorem part_origins (given : OperandPremises env start received m prior s f K fn rd q written)
    (live : ReferencesLive R src m prior s f fn rd q written)
    {ref parent : String} {path : SPath} {partTy result : (R.setting src).Ty} {d : ArrivalAt (R.setting src)}
    {mid : SValuation → Prop} (nonempty : path ≠ [])
    (edge : OnEdge R src m prior s f
      (init ++ .refPart parent ref path partTy :: .slice name len parent mode lo hi result e :: later) S b held)
    (taken : ActsTaken (R.setting src) S init b d held mid) (evals : Formed.ArgumentActs init)
    (from_ : FirstRead S init ref ∨ EarlierRun (S.applyAll init) d mid ref)
    (step : ActsTaken (R.setting src) (S.applyAll init) [.refPart parent ref path partTy] d a mid inputs)
    (last : ActsTaken (R.setting src) ((S.applyAll init).perform (.refPart parent ref path partTy))
      [.slice name len parent mode lo hi result e] a c inputs out) (holds : out w) :
    let T := ((S.applyAll init).perform (.refPart parent ref path partTy)).perform
      (.slice name len parent mode lo hi result e)
    CoversUnder (R.setting src) T c w → contentIn (evalAll (R.setting src) w T) (T.canon name) = some h →
    T.tyOf (T.canon name) = some tr → (R.setting src).referent tr = some ty →
    (T.targetsOf T.nodes.length name).filter (RefTarget.selected w (evalAll (R.setting src) w T)) = [t] →
    RunOrigins T w c t.root h ty := by
  intro T covers content type refers one
  obtain ⟨_, _, prem⟩ := given.premises
  let P := S.applyAll init
  let V := P.perform (.refPart parent ref path partTy)
  have earlier := onEdge_after edge taken
  obtain ⟨well, all⟩ := earlier.formed prem.accepts prem.reads prem.laws
  obtain ⟨partOk, rest⟩ := RootTypes.formed_cons all
  have formed := (RootTypes.formed_cons rest).1
  have wf : V.WellFormed = true := (RootTypes.perform_wf prem.laws (wellFormed_iff.1 well) partOk).wellFormed
  have made := from_one last w holds
  have output := KnownReferents.FixedSource.slice formed
  change (V.perform _).tyOf ((V.perform _).canon name) = some tr at type
  unfold State.tyOf at type
  rw [output.canon, output.node] at type
  have resultEq : result = tr := Option.some.inj type
  subst result
  refine (RunOrigins.slice_output prem.laws wf formed made covers content refers one ?_).2
  intro u admitted before _ target selected
  have produced := from_one step u admitted
  obtain ⟨_, _, _, _, _, took, _⟩ := id produced
  have sameArrival := HeldReferences.quiet_same rfl took
  subst d
  constructor
  · intro base es ks value
    exact False.elim (RunOrigins.part_not_range prem.laws well partOk value)
  · intro base ks storage value typed
    obtain ⟨_, parentType, parentRef⟩ := Option.bind_eq_some_iff.1 typed
    have node := (KnownReferents.FixedSource.part partOk).1
    change V.tyOf (V.canon parent) = _ at parentType
    unfold State.tyOf at parentType
    rw [node.canon, node.node] at parentType
    have refersPart : (R.setting src).referent partTy = some storage := by
      have same : partTy = _ := Option.some.inj parentType
      rw [same]
      exact parentRef
    change (V.targetsOf V.nodes.length parent).filter (RefTarget.selected u (evalAll (R.setting src) u V)) =
      [target] at selected
    have member := (List.mem_filter.mp (show target ∈ (V.targetsOf V.nodes.length parent).filter
      (RefTarget.selected u (evalAll (R.setting src) u V)) by rw [selected]; exact List.mem_cons_self)).1
    have single := member
    rw [produced_targets (T := V) wf node.node] at single
    have notCount := RunOrigins.slice_not_count prem.laws formed member
      ((KnownReferents.FixedSource.part partOk).2 target single) typed
    suffices found : ∃ actual, (V.targetsOf V.nodes.length parent).filter
        (RefTarget.selected u (evalAll (R.setting src) u V)) = [actual] ∧
          RunOrigins V u a actual.root (.ref base ks) storage by
      obtain ⟨actual, onePart, origin⟩ := found
      obtain rfl := (List.cons.inj (onePart.symm.trans selected)).1
      exact origin
    rcases from_ with available | run
    · have selects : BindingSelects P a mid ref := by
        intro z input cover g rt base value typed refer places valid holders
        exact live.held _ _ _ _ earlier z input cover ref g rt base value typed refer places valid holders
      obtain ⟨actual, onePart, _, _, _, _, origin⟩ := RunOrigins.projected_part prem.laws well partOk nonempty notCount
        (given.projects_at earlier ref) selects produced before value refersPart (by
          intro z input cover valid places parentTarget _ current g rt baseTy sourceValue sourceTy refer picked _
          obtain ⟨_, _, ready, _⟩ := given.run_operands_at earlier input cover
          obtain ⟨paths, holders⟩ := given.divided_paths (act := .refPart parent ref path partTy)
            edge taken evals available List.mem_cons_self prem.laws well ready.plain
            valid places current input cover sourceValue sourceTy refer picked
          exact ⟨paths, .inl holders⟩)
      exact ⟨actual, onePart, origin⟩
    · exact RunOrigins.run_element prem.laws well partOk nonempty notCount produced before value refersPart
        run.runs run.origins

/-- The elements of a run a place formed lie below the root of the run's target. A range
after an earlier one of the place divides an element of that run, whose own origin is known
where it was formed and which nothing has ended since where no binding holds it. -/
theorem run_origins (given : OperandPremises env start received m prior s f K fn rd q written)
    (targets : RunTargets R src m prior s f fn rd q written)
    (live : ReferencesLive R src m prior s f fn rd q written) :
    ∀ (fuel : Nat) {name pr : String} {run : RunBorrow} {source : RunSource} {x : Tok} {above rest : List Tree}
      {step : Tree} {acts later : List (Act (R.setting src))} {st : State (R.setting src)}
      {b c : ArrivalAt (R.setting src)} {held out : SValuation → Prop} {w : SValuation} {h : Held}
      {tr ty : (R.setting src).Ty} {t : RefTarget},
      RootTypes.RunStart pr x above step rest → hasNode step.kids "range_tail" = true →
      runBorrow? (.node pr ((.node "pbase" [.leaf x] :: above) ++ [step])) = some run →
      (q, written (borrowOf (.node pr ((.node "pbase" [.leaf x] :: above) ++ [step])))) ∈ typedExprs fn →
      RowOrigin R src f fn rd q written (borrowOf (.node pr ((.node "pbase" [.leaf x] :: above) ++ [step]))) →
      runActs rd name fuel run (borrowOf (.node pr ((.node "pbase" [.leaf x] :: above) ++ [step]))) =
        some (acts, source) →
      OnEdge R src m prior s f (acts ++ later) st b held → NamesPlaced rd.names f.readAct st b held →
      ActsTaken (R.setting src) st acts b c held out → out w →
      CoversUnder (R.setting src) (st.applyAll acts) c w →
      contentIn (evalAll (R.setting src) w (st.applyAll acts)) ((st.applyAll acts).canon name) = some h →
      (st.applyAll acts).tyOf ((st.applyAll acts).canon name) = some tr → (R.setting src).referent tr = some ty →
      ((st.applyAll acts).targetsOf (st.applyAll acts).nodes.length name).filter
        (RefTarget.selected w (evalAll (R.setting src) w (st.applyAll acts))) = [t] →
      RunOrigins (st.applyAll acts) w c t.root h ty := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
  intro name pr run source x above rest step acts later st b c held out w h tr ty t start range borrowed mem origin
    ran edge placed taken holds covers content type refers one
  cases fuel with
  | zero => unfold runActs at ran; cases ran
  | succ fuel =>
  obtain ⟨bs, at1, ls, lo, us, hi, result, form, parts, rfl⟩ := run_cases ran
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨_, _, listed⟩ := given.reads
  have evals := parts.operand_acts
  have bound : ∀ parent, source.parent = some parent → at1.path = [] → FirstRead st (bs ++ ls ++ us) parent := by
    intro parent from_ bare
    obtain ⟨_, root, tail, scope, read⟩ :=
      range_base_read start range borrowed parts.base (parent_through parts.source from_) bare
    exact ⟨root, tail ++ ls ++ us, (edge.named prem.accepts prem.reads prem.laws given.fn_ listed scope).1,
      by rw [read]; rfl⟩
  rw [List.append_assoc (bs ++ ls ++ us) form later] at edge
  obtain ⟨a, inputs, first, formTaken⟩ := taken_split (bs ++ ls ++ us) taken
  rw [State.applyAll_append st (bs ++ ls ++ us) form] at covers content type one ⊢
  have forms := parts.forms
  cases forms with
  | known root path place =>
    exact interval_origins given edge first evals
      (fun x from_ => bound x from_ (source_bare parts.source from_ (.inr (by rw [place]; exact Option.some_ne_none _))))
      formTaken holds covers content type refers one
  | part parent _ from_ whole =>
    have runs : SliceRuns (st.applyAll (bs ++ ls ++ us)) a inputs parent := by
      rw [List.append_assoc bs ls us] at first edge ⊢
      obtain ⟨c0, out0, base, ends⟩ := taken_split bs first
      rw [State.applyAll_append]
      rw [List.append_assoc bs (ls ++ us)] at edge
      exact (SliceRuns.of_parts given targets parts rfl borrowed mem origin edge placed base ends from_ rfl).2
    exact slice_origins given edge first evals (bound parent from_ (source_bare parts.source from_ (.inl whole))) runs
      formTaken holds covers content type refers one
  | below parent partTy _ from_ nonempty _ =>
    obtain ⟨d, mid, projection, sliced⟩ := taken_split [.refPart ("%" ++ name ++ " base") parent source.below partTy]
      (ys := [.slice name (name ++ " length") ("%" ++ name ++ " base") source.mode lo hi result
        (.sub (.name hi) (.name lo))]) formTaken
    refine part_origins given live nonempty edge first evals ?_ projection sliced holds covers content type refers one
    have through := parent_through parts.source from_
    have found := parts.base
    cases fuel with
    | zero => unfold placeActs at found; cases found
    | succ fuel =>
    obtain ⟨y, r, steps, kids, scope, ways⟩ := place_cases found
    rcases ways with ⟨_, _, _, none_, _⟩ | ⟨_, _, _, tail, _, _, _, read, _, goes, _⟩ |
      ⟨above1, step1, rest1, run1, acts1, made1, tail, rfl, each, range1, borrowed1, ran1, _, eq, _, goes, _⟩
    · cases through.symm.trans none_
    · rw [Option.some.inj (goes.symm.trans through)] at read
      exact .inl ⟨r, tail ++ ls ++ us, (edge.named prem.accepts prem.reads prem.laws given.fn_ listed scope).1,
        by rw [read]; rfl⟩
    refine .inr ?_
    have named : name ++ " run" = parent := Option.some.inj (goes.symm.trans through)
    rw [named] at ran1
    obtain ⟨is1, walked1⟩ := base_walked given
      (e := borrowOf (.node pr ((.node "pbase" [.leaf x] :: above) ++ [step]))) rfl borrowed mem origin
    have mem1 := (walkedOn_steps given is1 walked1 kids).2 above1 step1 rest1 rfl range1
    have origin1 := origin_range walked1.2 is1 kids
    have start1 := RootTypes.RunStart.of_place parts.base kids each
    have split_ : bs ++ ls ++ us = acts1 ++ (tail ++ ls ++ us) := by
      rw [eq]
      simp only [List.append_assoc]
    have suffixEvals : Formed.ArgumentActs (tail ++ ls ++ us) := fun act inside =>
      evals act (by rw [split_]; exact List.mem_append_right _ inside)
    have here := onEdge_after edge first
    obtain ⟨wf, formed⟩ := edge.formed prem.accepts prem.reads prem.laws
    have ok := (RootTypes.formed_append formed).1
    rw [split_] at ok first edge here ⊢
    refine ⟨run_targets prem.laws ran1 wf ok, ?_⟩
    intro z input cover valid places target ver current g rt base value typed refer picked
    by_cases empty : (st.applyAll (acts1 ++ (tail ++ ls ++ us))).holdersOf parent = []
    case neg =>
      obtain ⟨_, _, ready, _⟩ := given.run_operands_at here input cover
      exact RunOrigins.held prem.laws (acts_wellFormed prem.laws wf ok) ready.plain valid empty places value typed refer
        picked current
    have safe := run_unended given ran1 (act := .refPart ("%" ++ name ++ " base") parent source.below partTy)
      (later := .slice name (name ++ " length") ("%" ++ name ++ " base") source.mode lo hi result
        (.sub (.name hi) (.name lo)) :: later)
      edge first (by rw [← split_]; exact evals) List.mem_cons_self input cover typed refer empty
    obtain ⟨c1, out1, produced, since⟩ := taken_split acts1 first
    obtain ⟨same, still⟩ := unended_arrival since suffixEvals safe ⟨z, input⟩
    subst c1
    obtain ⟨ok1, more⟩ := RootTypes.formed_append ok
    have well1 := acts_wellFormed prem.laws wf ok1
    rw [State.applyAll_append] at cover value typed picked ⊢
    obtain ⟨u, hu, cu, after⟩ := later_of_acts prem.laws since well1 more still z input cover
    obtain ⟨_, _, valueTy, _⟩ := RootTypes.run_value prem.laws ran1 (wellFormed_iff.1 wf) ok1
    have has_ := has_of_tyOf valueTy
    have known := RootTypes.known_of_ty valueTy
    rw [after.names parent known, after.content has_] at value
    rw [after.names parent known, after.type has_] at typed
    rw [filter_later after known has_] at picked
    rw [List.append_assoc] at edge
    exact (ih fuel (by omega) start1 range1 borrowed1 mem1 origin1 ran1 edge placed produced hu cu value typed refer
      picked).later after

end Edge

end Kernel.DescribeProof

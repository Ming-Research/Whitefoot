module

public import Whitefoot.SafetyProof.HostAtoms
public import Whitefoot.SafetyProof.HostCode
public import Whitefoot.ReadProgram.HostOccurrence
public import Whitefoot.ReadProgram.SourceProof
public import Whitefoot.DescribeProof.RootTypes.Trees

/-! # The reader's operands of a host call are those its row passed [PRE-2, GRAM-13]

What the trusted base says of a host call is said of the operands
`Reader.hostArguments` finds in the store the row left. For an accepted
program they give the postconditions the values the row passed, and the writes
the places it selected. -/

@[expose] public section

namespace Kernel.MemberEntry

open DescribeProof ReadProgram

/-! ## The call as the strand makes it -/

private theorem pass_as {pt : SourcePt} {act : ActId} :
    ∀ {ps : List (String × PassMode)} {hs : List Held} {args : List (String × Held)}, passArgs ps hs = .ok args →
      passArgs ps (hs.map (heldAs pt act)) = .ok (args.map fun a => (a.1, heldAs pt act a.2))
  | [], [], _, h => by cases h; rfl
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | (x, mode) :: ps, v :: hs, args, h => by
    rw [passArgs] at h
    cases tail : passArgs ps hs with
    | error => rw [tail] at h; cases h
    | ok rest =>
      rw [tail] at h
      have moved := pass_as (pt := pt) (act := act) tail
      rcases as_cases pt act with ⟨_, _, held⟩ | ⟨w, _, _, held⟩ <;> rw [held] at moved ⊢ <;>
        rw [List.map_cons, passArgs, moved] <;> cases mode <;> cases v <;> cases h <;> rfl

private theorem values_as {pt : SourcePt} {act : ActId} (hs : List Held) :
    ((hs.map (heldAs pt act)).filterMap fun h => match h with | .owned v => some v | _ => none) =
      hs.filterMap fun h => match h with | .owned v => some v | _ => none := by
  rw [List.filterMap_map]
  congr 1
  funext h
  show (match heldAs pt act h with | .owned v => some v | _ => none) = _
  rcases as_cases pt act with ⟨_, _, held⟩ | ⟨w, _, _, held⟩ <;> rw [held] <;> cases h <;> rfl

private theorem targets_as {pt : SourcePt} {act : ActId} (x : String) :
    ∀ args : List (String × Held),
      (((args.map fun a => (a.1, heldAs pt act a.2)).lookup x).bind (·.targets)).getD [] =
        (((args.lookup x).bind (·.targets)).getD []).map (placeAs pt act)
  | [] => rfl
  | (y, h) :: args => by
    simp only [List.map_cons, List.lookup_cons]
    cases x == y with
    | false => exact targets_as x args
    | true =>
      rcases as_cases pt act with ⟨_, place, held⟩ | ⟨w, _, place, held⟩ <;> rw [place, held] <;> cases h <;>
        simp [MemberAt.held, Held.targets]

private theorem bound_as {pt : SourcePt} {act : ActId} (refs : List String) (args : List (String × Held)) :
    boundArgs refs (args.map fun a => (a.1, heldAs pt act a.2)) =
      (boundArgs refs args).map fun a => (a.1, heldAs pt act a.2) := by
  simp only [boundArgs, List.map_append, List.map_map, List.filter_map]
  rfl

/-- Where the strand's row calls the host, the call on the values as the
strand passes them gives the same control. -/
theorem host_entered {reach : StrandReach} {pt : SourcePt} {act : ActId} {t : CallTarget} {hs : List Held}
    {dest : Place} {resume : Option SourcePt} {s after : Store} {acc evs : List RowEvent}
    {fn : HostFn} {args : List Owned} {waits : Bool} {to : Place} {writes : List Place} {next : SourcePt}
    (ran : execRow reach (asRun pt act (enterTarget (fun q _ => q) t hs dest resume)) s acc =
      .ok after evs (.host fn args waits to writes next)) :
    ∃ names, t.kind = .host fn names false ∧
      execRow reach (enterTarget (fun q _ => q) t (hs.map (heldAs pt act)) to (some next)) s acc =
        .ok after evs (.host fn args waits to writes next) := by
  cases pass : passArgs t.params hs with
  | error why =>
    have row : enterTarget (fun q _ => q) t hs dest resume = .outside why := by
      unfold enterTarget withPassed
      rw [pass]
    rw [row] at ran
    unfold asRun at ran
    split at ran <;> cases ran
  | ok bound =>
    have moved := pass_as (pt := pt) (act := act) pass
    cases resume with
    | none =>
      have row : enterTarget (fun q _ => q) t hs dest none = .outside whyNormalExit := by
        unfold enterTarget withPassed
        rw [pass]
      rw [row] at ran
      unfold asRun at ran
      split at ran <;> cases ran
    | some r =>
      cases kind : t.kind with
      | supplied entry =>
        have row : enterTarget (fun q _ => q) t hs dest (some r) =
            .finish (.call entry (boundArgs (referencesOf t.params) bound) [dest] r) := by
          unfold enterTarget withPassed
          rw [pass, kind]
        rw [row] at ran
        unfold asRun at ran
        split at ran <;> cases ran
      | host g names ends =>
        cases ends with
        | true =>
          have row : (∃ why, enterTarget (fun q _ => q) t hs dest (some r) = .outside why) ∨
              ∃ vs v, enterTarget (fun q _ => q) t hs dest (some r) = .finish (.endExecution g vs v (some dest)) := by
            let last : List Owned → Row SourcePt := fun given => match given with
              | [status] => .finish (.endExecution g given (.owned status) (some dest))
              | _ => .outside "the end of the execution by a call without one status"
            have eq : enterTarget (fun q _ => q) t hs dest (some r) =
                last (hs.filterMap fun h => match h with | .owned v => some v | _ => none) := by
              unfold enterTarget withPassed
              rw [pass, kind]
              rfl
            have form : ∀ given, (∃ why, last given = .outside why) ∨
                ∃ vs v, last given = .finish (.endExecution g vs v (some dest)) := by
              intro given
              rcases given with _ | ⟨status, _ | ⟨other, rest⟩⟩
              · exact .inl ⟨_, rfl⟩
              · exact .inr ⟨_, _, rfl⟩
              · exact .inl ⟨_, rfl⟩
            rw [eq]
            exact form _
          rcases row with ⟨why, row⟩ | ⟨vs, v, row⟩ <;> rw [row] at ran <;> unfold asRun at ran <;>
            split at ran <;> cases ran
        | false =>
          let values := fun hs : List Held => hs.filterMap fun h => match h with | .owned v => some v | _ => none
          let targets := fun bound : List (String × Held) =>
            names.flatMap fun x => ((bound.lookup x).bind (·.targets)).getD []
          have row : ∀ (hs : List Held) bound dest r, passArgs t.params hs = .ok bound →
              enterTarget (fun q _ => q) t hs dest (some r) =
                .finish (.host g (values hs) t.waits dest (targets (boundArgs (referencesOf t.params) bound)) r) := by
            intro hs bound dest r pass
            unfold enterTarget withPassed
            rw [pass, kind]
            rfl
          have names_ : targets (boundArgs (referencesOf t.params) (bound.map fun a => (a.1, heldAs pt act a.2))) =
              (targets (boundArgs (referencesOf t.params) bound)).map (placeAs pt act) := by
            simp only [targets]
            rw [bound_as, List.map_flatMap]
            congr 1
            funext x
            exact targets_as x _
          rw [row _ _ _ _ pass] at ran
          refine ⟨names, ?_⟩
          rw [row _ _ _ _ moved, names_, show values (hs.map (heldAs pt act)) = values hs from values_as hs]
          rcases as_cases pt act with ⟨run, place, _⟩ | ⟨w, run, place, _⟩ <;> rw [run] at ran <;> rw [place]
          · rw [List.map_id]
            cases ran
            exact ⟨rfl, rfl⟩
          · cases ran
            exact ⟨rfl, rfl⟩

/-- An in-place update that calls the host is one by that host function. -/
theorem update_host {prm : RowParams} {src : Source} {scope : List (String × String)} {fuel : Nat} {reach : StrandReach}
    {pt : SourcePt} {act : ActId} {u : TargetUpdate} {resume : Option SourcePt} {s after : Store}
    {acc evs : List RowEvent} {fn : HostFn} {args : List Owned} {waits : Bool} {to : Place} {writes : List Place}
    {next : SourcePt}
    (ran : execRow reach (asRun pt act (targetUpdateRow (fun q _ => q) prm src act scope fuel u resume)) s acc =
      .ok after evs (.host fn args waits to writes next)) : ∃ names ends, u.target.kind = .host fn names ends := by
  let Calls : Control SourcePt → Prop := fun c => match c with
    | .host fn .. => ∃ names ends, u.target.kind = .host fn names ends
    | _ => True
  have enter : ∀ hs dest, RowFinishes Calls (enterTarget (fun q _ => q) u.target hs dest resume) := by
    intro hs dest
    unfold enterTarget withPassed
    split
    · cases resume with
      | none => exact .outside _
      | some r =>
        dsimp only
        split
        · exact .finish _ trivial
        · rename_i g names ends kind
          split
          · split
            · exact .finish _ trivial
            · exact .outside _
          · exact .finish _ ⟨names, ends, kind⟩
    · exact .outside _
  have inner : RowFinishes Calls (targetUpdateRow (fun q _ => q) prm src act scope fuel u resume) := by
    unfold targetUpdateRow takeUpdated
    refine RowFinishes.of_withPlace fun q => ?_
    split
    · exact .consume _ _ fun v => RowFinishes.of_withAtoms fun hs => enter _ _
    · exact .read _ _ fun v => RowFinishes.of_withAtoms fun hs => enter _ _
  have moved : RowFinishes Calls
      (asRun pt act (targetUpdateRow (fun q _ => q) prm src act scope fuel u resume)) := by
    unfold asRun
    split
    · refine MemberAt.row_finishes _ act ?_ inner
      intro c calls
      cases c <;> first | exact calls | exact trivial
    · exact inner
  exact own_execRow_finishes _ moved ran

/-! ## The right side of a binding statement [GRAM-4] -/

theorem oneSides {given : ReadProgram.Given} {p : SourceProgram} {r : Parallel} (read : readParallel given p = .ok r)
    (pt : SourcePt) : OneSides r.code pt := by
  intro f pi fn here
  have single : OneSide pi.stmt := by
    intro kind
    rw [(parallelSource read).2.2.1] at fn
    obtain ⟨d, hd, _, rfl⟩ := source_functions (g := given) (src := p) f (List.mem_of_find?_eq_some fn)
    have readable := source_readable d hd
    have tree : RootTypes.Each RootTypes.Derived d := by
      refine RootTypes.shapes_derived readable.shapes (fun t ht => readable.tokens t ?_) d List.mem_cons_self
      rwa [show Tree.tokensList [d] = d.tokens ++ [] from rfl, List.append_nil] at ht
    have body : ∀ s ∈ (readFn d).body, RootTypes.Each RootTypes.Derived s := by
      intro s hs
      have hs := (List.mem_filter.1 hs).1
      cases e : bracedBlocks d.kids with
      | nil => rw [e] at hs; cases hs
      | cons b l =>
        rw [e] at hs
        exact tree.kid (DeliveryProof.mem_bracedBlocks (by rw [e]; exact List.mem_cons_self) hs)
    obtain ⟨s, found, rfl⟩ := Option.map_eq_some_iff.mp here
    have derived := (RootTypes.down_stmt (RootTypes.each_down RootTypes.Derived)
      (RootTypes.down_stmtAt (RootTypes.each_down RootTypes.Derived) body found)).self
    change s.stmt.prod = "let_stmt" at kind
    obtain ⟨ks, eq⟩ := RootTypes.node_of kind (by decide)
    change (RootTypes.among RootTypes.letParts s.stmt.kids).length ≤ 1
    rw [eq] at derived ⊢
    exact RootTypes.few_kids (by decide) RootTypes.let_parts derived
  refine ⟨single, fun m moves kind => ?_⟩
  unfold partMove? at moves
  split at moves
  · cases moves
  · cases moves
    have kind : pi.stmt.prod = "let_stmt" := kind
    refine Nat.le_trans (Nat.le_of_eq ?_) (single kind)
    have pick : ∀ (k : Tree) (l : List Tree) (q : String), k.prod = q →
        ((l.find? (·.prod == q)).getD k).prod = k.prod := by
      intro k l q is
      cases found : l.find? (·.prod == q) with
      | none => rfl
      | some x =>
        have named : x.prod = q := eq_of_beq (List.find?_some (p := fun n : Tree => n.prod == q) found)
        rw [Option.getD_some, named, is]
    have same : ∀ (g : Tree → Tree), (∀ k, (g k).prod = k.prod) → ∀ ks : List Tree,
        (RootTypes.among RootTypes.letParts (ks.map g)).length = (RootTypes.among RootTypes.letParts ks).length := by
      intro g keeps ks
      unfold RootTypes.among
      rw [List.filter_map, List.length_map]
      congr 2
      funext k
      show RootTypes.letParts.contains (g k).prod = _
      rw [keeps]
    unfold withRowExprs
    simp only [kind, Tree.kids]
    refine same _ (fun k => ?_) _
    split
    · rename_i is
      exact pick k _ _ (eq_of_beq is)
    · split
      · rfl
      · split
        · rename_i is
          exact pick k _ _ (eq_of_beq is)
        · rfl

/-! ## What the reader's check says of a point -/

/-- The check looks at each expression a row of a position evaluates first. -/
theorem checked_phase {prm : RowParams} {src : Source} {f : SourceFn} {pt : SourcePt} {pi : PosInfo}
    {x : Tree × List (String × String) × Nat} (named : f.name = pt.fn) (here : posInfo f pt.pos = some pi)
    (at_ : expressionAt prm src f pt = some x) :
    ∃ phase ∈ rowPhases pi, expressionAt prm src f { fn := f.name, pos := pt.pos, phase } = some x := by
  by_cases zero : pt.phase = 0
  · refine ⟨0, List.mem_cons_self, ?_⟩
    rw [named, ← zero]
    exact at_
  by_cases far : 20 ≤ pt.phase ∧ pt.phase - 20 < 2 * (pi.stmt.kids.filter (·.prod == "expr")).length
  · refine ⟨pt.phase, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨pt.phase - 20, List.mem_range.mpr far.2, by omega⟩)), ?_⟩
    rw [named]
    exact at_
  · refine ⟨1, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
    have stage : listStage? prm src pt.fn pi.stmt pt.phase = none := by
      cases stage : listStage? prm src pt.fn pi.stmt pt.phase with
      | none => rfl
      | some listed =>
        exfalso
        obtain ⟨es, i, second⟩ := listed
        have past : es[i]? = none := by
          rw [listStage_eq] at stage
          simp only [zero, ite_false] at stage
          split at stage
          · split at stage
            · split at stage
              · cases stage
                exact List.getElem?_eq_none (by omega)
              · cases stage
            · cases stage
          · cases stage
        unfold expressionAt at at_
        simp only [here, Option.bind_eq_bind, Option.bind_some, stage, past, Option.bind_none] at at_
        cases at_
    have first : listStage? prm src pt.fn pi.stmt 1 = none := by
      rw [listStage_eq]
      dsimp only
      split
      · split
        · rfl
        · rfl
      · rfl
    rw [named, ← at_]
    have later : (pt.phase != 0) = true := by simp [zero]
    unfold expressionAt
    simp only [here, Option.bind_eq_bind, Option.bind_some, stage, first, later]
    rfl

/-- The bound a postcondition compares is of the values the row kept. -/
theorem boundTerm_from {result : String} {value : String → Bool} {t : Term} (h : boundTerm result value t = true) :
    BoundFrom result (fun x => value x = true) t := by
  unfold boundTerm at h
  split at h
  · exact .literal _ _ _
  · rename_i x
    by_cases is : x = result
    · subst is
      exact .resultName
    · exact .parameter x (by simpa [is] using h)
  · rw [eq_of_beq h]
    exact .payload _ _
  · rw [eq_of_beq h]
    exact .field _
  · cases h

end Kernel.MemberEntry

namespace Kernel.ReadProgram

open MemberEntry
attribute [local irreducible] project

variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

/-- What a row of an accepted program passes to the host is what the reader
finds in the store the row left. The strand that runs it has no copy of a
place in its stead. -/
theorem hostArguments_agree (ok : (reader g std).Accepts p) {reach : StrandReach} (straight : reach.redirect = [])
    {pt : SourcePt} {act : ActId} {s after : Store} {evs : List RowEvent} {fn : HostFn} {args : List Owned}
    {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    {sig : EntrySig ((reader g std).setting p)} {ty : ((reader g std).setting p).Ty}
    {written : List ((reader g std).setting p).Ty} {params : List (RootEntry ((reader g std).setting p).toRelSetting)}
    {targets : List (Place × ((reader g std).setting p).Ty)}
    (ran : execRow reach (Code.rowAt ((reader g std).code p) pt act) s [] =
      .ok after evs (.host fn args waits dest writes next))
    (decl : (reader g std).declaration p fn = some (sig, ty, written))
    (passed : HostPassed ((reader g std).setting p) sig args writes params targets) :
    HostPostsAgree ((reader g std).setting p) sig ty ((reader g std).hostArguments p pt act after) params
        (.binding act sig.contract.result) after ∧
      hostTargets? ((reader g std).setting p) ((reader g std).hostArguments p pt act after)
        ((((reader g std).setting p).rowWrites sig.fn).map Prod.fst) = some targets := by
  have one := oneSides (given := g) (p := p) (r := project g p) (projected ok).1 pt
  have fits := host_calls_fit ok
  -- What the check says at the point.
  have atPoint : ∀ {f : SourceFn}, ((reader g std).source p).fn? pt.fn = some f →
      f.name = pt.fn ∧ ∀ pi, posInfo f pt.pos = some pi → (project g p).hostCallsAt f pt.pos = true := by
    intro f source
    refine ⟨eq_of_beq (List.find?_some (p := fun n : SourceFn => n.name == pt.fn) source), fun pi here => ?_⟩
    exact List.all_eq_true.mp (List.all_eq_true.mp fits f (List.mem_of_find?_eq_some source)) _
      (mem_bodyPositions_of_info here)
  rcases code_operands (act := act) straight one (show CallsOut (.host fn args waits dest writes next) from trivial) ran with
    ⟨e, scope, fuel, t, as, hs, bound, to, resume, ⟨f, source, at_⟩, call, len, pass, done, each⟩ |
    ⟨s', e, scope, fuel, u, a, resume, ⟨f, source, at_⟩, ⟨f', source', pi, here, which⟩, updated, call, ran⟩
  · -- The call evaluates its operands in order.
    obtain ⟨names, kind, run⟩ := host_entered done
    obtain ⟨offset, found⟩ := instanceOf?_target call
    obtain ⟨sig', ty', written', d, lookup, _, agrees⟩ := declarations_agree ok pt.fn offset t found
    obtain ⟨key, _, order, _⟩ := agrees.host fn names false kind
    have same : some (sig', ty', written') = some (sig, ty, written) := by
      rw [← lookup, ← key]
      exact decl
    cases same
    obtain ⟨name, checked⟩ := atPoint source
    obtain ⟨pi, here⟩ : ∃ pi, posInfo f pt.pos = some pi := by
      cases here : posInfo f pt.pos with
      | some pi => exact ⟨pi, rfl⟩
      | none =>
        unfold expressionAt at at_
        rw [here] at at_
        cases at_
    have fit : hostOperandsFit ((reader g std).params p) ((reader g std).source p) scope sig as = true := by
      have checked := checked pi here
      unfold Parallel.hostCallsAt at checked
      dsimp only at checked
      rw [here] at checked
      have checked := (Bool.and_eq_true_iff.mp checked).1
      obtain ⟨phase, listed, at_⟩ := checked_phase name here at_
      have checked := List.all_eq_true.mp checked phase listed
      rw [show expressionAt (project g p).code.base.params (project g p).code.base.source f
        { fn := f.name, pos := pt.pos, phase } = some (e, scope, fuel) from at_] at checked
      have checked : ((instanceOf? (project g p).code.base.params (project g p).code.base.source f.name none e).all
        fun (t, as) => !isHost t ||
          (declarationOf? (project g p).built (project g p).outer (project g p).input.chapterSetting some t.name).all
            fun d => hostOperandsFit (project g p).code.base.params (project g p).code.base.source scope d.1 as) = true :=
        checked
      rw [name, show instanceOf? (project g p).code.base.params (project g p).code.base.source pt.fn none e =
        some (t, as) from call] at checked
      have checked : (!isHost t ||
          (declarationOf? (project g p).built (project g p).outer (project g p).input.chapterSetting some t.name).all
            fun d => hostOperandsFit (project g p).code.base.params (project g p).code.base.source scope d.1 as) = true :=
        checked
      rw [show isHost t = true by unfold isHost; rw [kind],
        show declarationOf? (project g p).built (project g p).outer (project g p).input.chapterSetting some t.name =
          some (sig, ty, written) from lookup] at checked
      exact checked
    -- The operand at a parameter, as the reader finds it.
    have operand : ∀ {k : Nat} {x : String} {ut : ((reader g std).setting p).Ty} {ref : Bool},
        sig.params[k]? = some (x, ut, ref) → ∃ mode atom h, t.params[k]? = some (x, mode) ∧ as[k]? = some atom ∧
          hs[k]? = some h ∧ ref = (mode != .owned) ∧ passArgs [(x, mode)] [h] = .ok [(x, h)] ∧
          (∀ R : Place → Prop, AtomTouches ((reader g std).params p) ((reader g std).source p) act scope fuel R
              (fun _ => False) atom →
            (∀ b ∈ as, ∃ R' C, AtomTouches ((reader g std).params p) ((reader g std).source p) act scope fuel R' C b ∧
              ∀ q q', R q → C q' → (placeAs pt act q').overlaps (placeAs pt act q) = false) →
            readHostAtom ((reader g std).params p) ((reader g std).source p) pt act scope fuel after (x, mode) atom =
              some (heldAs pt act h)) := by
      intro k x ut ref at_
      have names := congrArg (·[k]?) agrees.params.1
      have modes := congrArg (·[k]?) agrees.modes
      simp only [List.getElem?_map, at_, Option.map_some] at names modes
      obtain ⟨q, param, name⟩ := Option.map_eq_some_iff.mp names.symm
      rw [param] at modes
      obtain ⟨y, mode⟩ := q
      have name : y = x := name
      subst name
      have modes : ref = (mode != .owned) := Option.some.inj modes
      have within : k < hs.length := by
        have short : ∀ {ps : List (String × PassMode)} {hs : List Held} {args}, passArgs ps hs = .ok args →
            ps.length = hs.length := by
          intro ps
          induction ps with
          | nil => intro hs args h; cases hs <;> cases h; rfl
          | cons p ps ih =>
            intro hs args h
            obtain ⟨_, _⟩ := p
            cases hs with
            | nil => cases h
            | cons v hs =>
              rw [passArgs] at h
              cases tail : passArgs ps hs with
              | error => rw [tail] at h; cases h
              | ok rest => rw [List.length_cons, List.length_cons, ih tail]
        rw [← short pass]
        exact (List.getElem?_eq_some_iff.mp param).1
      have value : hs[k]? = some hs[k] := List.getElem?_eq_getElem within
      have atom : as[k]? = some (as[k]'(len ▸ within)) := List.getElem?_eq_getElem (len ▸ within)
      exact ⟨mode, _, _, param, atom, value, modes, passed_fits pass param value,
        fun R reads others => each k _ _ _ atom value param R reads others⟩
    unfold hostOperandsFit at fit
    rw [Bool.or_eq_true_iff] at fit
    have result := fun kept recover bounds read =>
      acceptedHostAt (act := act) ok source at_ call kind decl run passed read kept recover bounds
    have moved : ∀ {k : Nat} {h : Held}, hs[k]? = some h → (hs.map (heldAs pt act))[k]? = some (heldAs pt act h) := by
      intro k h is
      rw [List.getElem?_map, is]
      rfl
    rcases fit with reads | fit
    · -- No operand takes a value.
      have all : ∀ b ∈ as, readAtom b = true := List.all_eq_true.mp reads
      have quiet : ∀ b ∈ as, ∃ R' C, AtomTouches ((reader g std).params p) ((reader g std).source p) act scope fuel R' C b ∧
          ∀ q q', True → C q' → (placeAs pt act q').overlaps (placeAs pt act q) = false :=
        fun b mem => ⟨_, _, read_touches (all b mem), fun _ _ _ no => no.elim⟩
      refine result (fun x => (sig.params.any fun q => q.1 == x && !q.2.2) = true) ?_ ?_ ?_
      · intro x value
        obtain ⟨⟨y, ut, ref⟩, mem, is⟩ := List.any_eq_true.mp value
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at is
        obtain ⟨rfl, rfl⟩ := is
        obtain ⟨k, at_⟩ := List.getElem?_of_mem mem
        obtain ⟨mode, atom, h, param, arg, slot, flag, fitted, found⟩ := operand at_
        have owned : mode = .owned := by
          cases mode <;> first | rfl | exact absurd flag (by decide)
        subst owned
        cases h with
        | owned w =>
          have still : heldAs pt act (.owned w) = .owned w := by
            rcases as_cases pt act with ⟨_, _, same⟩ | ⟨w', _, _, same⟩ <;> rw [same] <;> rfl
          refine ⟨k, ut, atom, w, at_, param, arg, still ▸ moved slot, ?_⟩
          rw [← still]
          exact found _ (read_touches (all _ (List.mem_of_getElem? arg))) quiet
        | ref | range => cases fitted
      · intro e mem
        have bound := host_bounds ok found lookup kind e mem
        unfold boundClause at bound
        dsimp only at bound
        split at bound
        · rename_i op a b shape
          obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp bound
          exact ⟨op, a, b, shape, boundTerm_from left, boundTerm_from right⟩
        · cases bound
      · intro x _ k ut at_
        obtain ⟨mode, atom, h, param, arg, slot, _, _, found⟩ := operand at_
        exact ⟨mode, atom, _, param, arg, moved slot,
          found _ (read_touches (all _ (List.mem_of_getElem? arg))) quiet⟩
    · -- An operand takes a value, and the host promises nothing.
      simp only [Bool.and_eq_true] at fit
      obtain ⟨⟨empty, forms⟩, chosen⟩ := fit
      refine result (fun _ => False) (fun _ no => no.elim) ?_ ?_
      · intro e mem
        rw [List.isEmpty_iff.mp empty] at mem
        cases mem
      · intro x _ k ut at_
        obtain ⟨mode, atom, h, param, arg, slot, _, _, found⟩ := operand at_
        refine ⟨mode, atom, _, param, arg, moved slot, ?_⟩
        have pair : ((x, ut, true), atom) ∈ sig.params.zip as := by
          refine List.mem_of_getElem? (i := k) ?_
          rw [List.getElem?_zip_eq_some]
          exact ⟨at_, arg⟩
        have by_ := List.all_eq_true.mp chosen _ pair
        simp only [Bool.not_true, Bool.false_or, Option.any_eq_true] at by_
        obtain ⟨r, is, others⟩ := by_
        refine found _ (chosen_touches is) fun b mem => ?_
        have form := List.all_eq_true.mp forms b mem
        have other := List.all_eq_true.mp others b mem
        by_cases still : readAtom b = true
        · exact ⟨_, _, read_touches still, fun _ _ _ no => no.elim⟩
        · simp only [still, Bool.false_or] at form other
          obtain ⟨r', takes⟩ := Option.isSome_iff_exists.mp form
          refine ⟨_, _, taken_touches takes, fun q q' left right => bindings_apart ?_ left right⟩
          intro same
          rw [takes, same] at other
          simp at other
  · -- The update's function writes through no reference.
    obtain ⟨names, ends, kind⟩ := update_host ran
    have same : f' = f := Option.some.inj (source'.symm.trans source)
    subst same
    obtain ⟨offset, found⟩ := instanceOf?_target call
    obtain ⟨sig', ty', written', d, lookup, _, agrees⟩ := declarations_agree ok pt.fn offset u.target found
    obtain ⟨key, _⟩ := agrees.host fn names ends kind
    have same : some (sig', ty', written') = some (sig, ty, written) := by
      rw [← lookup, ← key]
      exact decl
    cases same
    obtain ⟨name, checked⟩ := atPoint source
    have checked := checked pi here
    unfold Parallel.hostCallsAt at checked
    dsimp only at checked
    rw [here] at checked
    have checked := (Bool.and_eq_true_iff.mp checked).2
    have listed : s' ∈ rowStatements pi := by
      unfold rowStatements
      rcases which with rfl | ⟨m, moves, rfl⟩
      · exact List.mem_cons_self
      · rw [moves]
        exact List.mem_cons_of_mem _ List.mem_cons_self
    have checked := List.all_eq_true.mp checked s' listed
    rw [name, show targetUpdateOf? (project g p).code.base.params (project g p).code.base.source pt.fn s' =
      some u from updated] at checked
    have checked : (!isHost u.target ||
        (declarationOf? (project g p).built (project g p).outer (project g p).input.chapterSetting some u.target.name).all
          fun d => d.1.contract.ensures.isEmpty && ((project g p).input.chapterSetting.rowWrites d.1.fn).isEmpty) = true :=
      checked
    rw [show isHost u.target = true by unfold isHost; rw [kind],
      show declarationOf? (project g p).built (project g p).outer (project g p).input.chapterSetting some u.target.name =
        some (sig, ty, written) from lookup] at checked
    obtain ⟨empty, none_⟩ := Bool.and_eq_true_iff.mp
      (show (sig.contract.ensures.isEmpty && ((project g p).input.chapterSetting.rowWrites sig.fn).isEmpty) = true
        from checked)
    have none_ : ((reader g std).setting p).rowWrites sig.fn = [] := List.isEmpty_iff.mp none_
    refine ⟨hostPostsAgree_empty (List.isEmpty_iff.mp empty) _ _ _ _ _, ?_⟩
    have writes := passed.2.2.2.1
    rw [none_] at writes ⊢
    exact writes

end Kernel.ReadProgram

#print axioms Kernel.ReadProgram.hostArguments_agree

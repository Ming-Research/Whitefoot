module

public import Whitefoot.DescribeProof.Expressions.ElementStops
public import Whitefoot.DescribeProof.Expressions.PlaceIs
public import Whitefoot.DescribeProof.Expressions.RunNames
public import Whitefoot.DescribeProof.Expressions.RunStops
public import Whitefoot.DescribeProof.Expressions.RunsFormed
public import Whitefoot.DescribeProof.Expressions.WildNames

/-!
# Places and runs in the induction (part L8, #2200)

`places_found` and `runs_found` are the parts `places` and `runs` of the induction's step
(`PlacesTo`), for every walker. They put together the walks (`place_taken`, `run_taken`),
the names of the acts and what a walk that stops at a run needs (`placeNeeds_of`).

`CutFacts` is what they take of the state and the arrival where a place or a run's
endpoints have been evaluated. It speaks of the frame's edge and row alone, not of the
walker, and each field names where it is used:

- `own`, `through`: what an ordinary root, or a reference, has at the cut where the place
  is used (`OwnBase`, `RefBase`);
- `number`: that a place which is the number of a map's selected entries is read as one
  (`PlaceAt.IsNumber`), where the reference refers to it (`NumberRef`);
- `runs`: that the acts which form a run name it, at the cut after its endpoints;
- `elements`: that a place reached through a reference to a run starts in that run at each
  cut of its later acts.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs

/-- What is said of a walk's value may use that the walker stands beside the arrival. -/
theorem Evaluated.says_stood {σ : StateSetting} {Q : Type} {act : ActId} {E : Prop} {K : Walking σ Q act E}
    {α : Type} {W : (α → Row Q) → Row Q} {k : α → Row Q} {acts : List (Act σ)} {says says' : Says σ α}
    {like : α → α → Prop} {target : List ActPath} {acc : List RowEvent} {st : State σ} {a : ArrivalAt σ}
    {held : SValuation → Prop} (h : Evaluated K W k acts says like target acc st a held)
    (to : ∀ c out row evs, ActsTaken σ st acts a c held out → K.Stands row evs (st.applyAll acts) c →
      ∀ v x, out v → CoversUnder σ (st.applyAll acts) c v → says (st.applyAll acts) c v x →
        says' (st.applyAll acts) c v x) :
    Evaluated K W k acts says' like target acc st a held := by
  cases h with
  | gives events x y b out walk taken left value alike stands =>
    exact .gives events x y b out walk taken left
      (fun v holds covers => to b out _ _ taken stands v x holds covers (value v holds covers)) alike stands
  | stops why walk undefined => exact .stops why walk undefined

section Cuts

variable (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) (s : StrandId)
  (f : Frame SourcePt) (fn : SourceFn) (rd : ActReads (R.setting src)) (q : SPos) (written : Tree → Tree)

/-- A cut on the frame's edge where the place `p`, that the acts reach as `at_`, has just been
found; `later` is what the edge does next. -/
structure FoundCut (p : Tree) (at_ : PlaceAt) (later : List (Act (R.setting src))) (st : State (R.setting src))
    (c : ArrivalAt (R.setting src)) (out : SValuation → Prop) : Prop where
  is : p.prod = "place"
  walked : WalkedOn R src f fn rd q written p
  acts : ∃ name fuel acts st0 b held, placeActs rd name fuel p = some (acts, at_) ∧
    OnEdge R src m prior s f (acts ++ later) st0 b held ∧ NamesPlaced rd.names f.readAct st0 b held ∧
      ActsTaken (R.setting src) st0 acts b c held out ∧ st = st0.applyAll acts
  row : ∃ recorded, InRow R src m prior s f recorded later st c out

/-- What the walks of places and runs take of the state and the arrival at their cuts. -/
structure CutFacts : Prop where
  /-- A root the acts reach with no reference and that holds a value of its own, where a
  later act uses the place. One that holds a reference is a place only as a whole. -/
  own : ∀ {p at_ later st c out}, FoundCut R src m prior s f fn rd q written p at_ later st c out →
    at_.through = none → ∀ r, at_.root = some r → at_.InUse st later →
    ∀ v, out v → CoversUnder (R.setting src) st c v → ∀ kp : KeyedPlace,
      Reached (R.params src) (R.source src) f.readAct at_ (reachedSteps (p.kids.drop 1)) st c v kp →
      ∀ w, ownedAt c.store (Place.binding f.readAct r) = some w →
      ∃ ver base, OwnBase (R.setting src) (R.params src) (R.source src) f.readAct r (reachedSteps (p.kids.drop 1))
        at_.path st c v ver base w
  /-- A reference the acts go through, where a later act uses the place, unless the place
  is a number of selected entries. -/
  through : ∀ {p at_ later st c out}, FoundCut R src m prior s f fn rd q written p at_ later st c out →
    ∀ ref h, at_.through = some ref → at_.InUse st later →
    ∀ v, out v → CoversUnder (R.setting src) st c v →
      (at_.path = [] → ∀ w, ¬ NumberRef (R.setting src) st v c.store ref w) → ∀ kp : KeyedPlace,
      Reached (R.params src) (R.source src) f.readAct at_ (reachedSteps (p.kids.drop 1)) st c v kp →
      contentIn (evalAll (R.setting src) v st) (st.canon ref) = some h →
      ∃ refTy ty, RefBase (R.setting src) (R.params src) (R.source src) at_ ref (reachedSteps (p.kids.drop 1)) st c v h
        refTy ty
  /-- A reference to such a number, which a place with no step after it is. -/
  number : ∀ {p at_ later st c out}, FoundCut R src m prior s f fn rd q written p at_ later st c out →
    ∀ ref w, at_.through = some ref → at_.path = [] → at_.InUse st later →
    ∀ v, out v → CoversUnder (R.setting src) st c v → NumberRef (R.setting src) st v c.store ref w →
      at_.IsNumber st c v w ∧ TargetKept (R.setting src) st v ref ∧
        ∀ ty, (st.tyOf (st.canon ref)).bind (R.setting src).referent = some ty → (R.setting src).typed w.value ty = true
  /-- A parameter's referent that the acts know the place to be below, where a later act
  goes to the place by it: the parameter may be used, has what it captured at entry, and
  its path leads where the version's does. A write by the reference asks none of this. -/
  formal : ∀ {p at_ later st c out}, FoundCut R src m prior s f fn rd q written p at_ later st c out →
    ∀ ref r d, at_.through = some ref → at_.root = some r → st.formal? r = some d →
    (∃ act ∈ later, act.place? = some ⟨.root r, at_.path⟩) → at_.InUse st later →
    ∀ v, out v → CoversUnder (R.setting src) st c v → ∀ kp : KeyedPlace,
      Reached (R.params src) (R.source src) f.readAct at_ (reachedSteps (p.kids.drop 1)) st c v kp →
      ∀ u, c.store.get? kp.place = some (.owned u) →
      formalValid st c r = true ∧ c.capture d = contentIn (evalAll (R.setting src) v st) d.capture ∧
        formalPlace (R.setting src) st v c r at_.path = some kp.place ∧
          ∀ h ty, c.capture d = some h → (st.rootVer r).bind st.tyOf = some ty →
            ReferentThere (R.setting src) c.store ty h
  /-- The acts that form a run name it, after its base and its endpoints, where some
  valuation stands there. -/
  runs : ∀ {name fuel run e bs at1 ls lo us hi ty made form later st b c0 c held out0 out above h z u},
    RunActsOf rd name fuel run e bs at1 ls lo us hi ty made form → borrowedRun e = some run →
    (q, written e) ∈ typedExprs fn → RowOrigin R src f fn rd q written e → e.prod = "expr" →
    OnEdge R src m prior s f (bs ++ ((ls ++ us) ++ (form ++ later))) st b held →
    NamesPlaced rd.names f.readAct st b held → ActsTaken (R.setting src) st bs b c0 held out0 →
    (above = run.base.kids.drop 1 ∨ above = reachedSteps (run.base.kids.drop 1)) →
    belowSteps above = reachedSteps (run.base.kids.drop 1) →
    (∀ v, out0 v → CoversUnder (R.setting src) (st.applyAll bs) c0 v →
      BaseSays (R.params src) (R.source src) f.readAct at1 above (st.applyAll bs) c0 v h) →
    (∃ recorded, InRow R src m prior s f recorded ((ls ++ us) ++ (form ++ later)) (st.applyAll bs) c0 out0) →
    ActsTaken (R.setting src) (st.applyAll bs) (ls ++ us) c0 c out0 out →
    (∃ recorded, InRow R src m prior s f recorded (form ++ later) ((st.applyAll bs).applyAll (ls ++ us)) c out) →
    EndsStand rd run lo hi z u ((st.applyAll bs).applyAll (ls ++ us)) c out →
    (∃ v, out v ∧ CoversUnder (R.setting src) ((st.applyAll bs).applyAll (ls ++ us)) c v) →
    NamedOf ((st.applyAll bs).applyAll (ls ++ us)) form lo hi c out h ∧
      ∀ r, z.toNat ≤ u.toNat → RunMade ((R.params src).subscript (R.source src) run.step) c.store z u h r →
        RunFormed ((st.applyAll bs).applyAll (ls ++ us)) form name r c out
  /-- A place through a reference to a run starts in it, at each cut of the acts after
  those that give the reference; and a place the code knows it to be, with every
  subscript, is of a run. -/
  elements : ∀ {p name fuel before as at_ later st b c held out ref rb es ks i tail}, p.prod = "place" →
    WalkedOn R src f fn rd q written p → placeActs rd name fuel p = some (before ++ as, at_) → at_.through = some ref →
    ActsMake before ref → OnEdge R src m prior s f (before ++ (as ++ later)) st b held →
    NamesPlaced rd.names f.readAct st b held → ActsTaken (R.setting src) st before b c held out →
    (∀ v, out v → CoversUnder (R.setting src) (st.applyAll before) c v →
      contentIn (evalAll (R.setting src) v (st.applyAll before)) ((st.applyAll before).canon ref) =
        some (.range rb es ks)) →
    at_.path = .index i :: tail →
    (∀ t ∈ at_.paths, RunsAt (st.applyAll before) as c out es t.base) ∧
      ((∃ v, out v ∧ CoversUnder (R.setting src) (st.applyAll before) c v) → at_.root = none →
        ∀ rp, at_.referent = some rp → rp.path.contains (.index "*") = false → rp.run = true)

end Cuts

/-- A later act uses some places `target`, which are among those the acts reach the place as
where that place starts in a run. -/
def UsesAt (at_ : PlaceAt) (target : List ActPath) : Prop :=
  ∀ ref i tail, at_.through = some ref → at_.path = .index i :: tail →
    target ≠ [] ∧ ((at_.root = none → ∀ rp, at_.referent = some rp → rp.path.contains (.index "*") = false → rp.run = true) →
      ∀ t ∈ target, t ∈ at_.paths)

theorem uses_self (at_ : PlaceAt) : UsesAt at_ at_.paths := by
  intro ref i tail through _
  refine ⟨fun none_ => ?_, fun _ t mem => mem⟩
  unfold PlaceAt.paths at none_
  rw [through] at none_
  exact absurd (List.append_eq_nil_iff.1 none_).2 (by simp)

/-- A path the acts reach a place as is of its steps. -/
theorem paths_path {at_ : PlaceAt} {t : ActPath} (mem : t ∈ at_.paths) :
    t.path = at_.path ∧ (∀ r, t.base = .root r → at_.root = some r) ∧
      ∀ ref, t.base = .through ref → at_.through = some ref := by
  unfold PlaceAt.paths at mem
  rcases List.mem_append.1 mem with mem | mem
  · cases root : at_.root with
    | none =>
      rw [root] at mem
      cases mem
    | some r =>
      rw [root] at mem
      obtain rfl := List.mem_singleton.1 mem
      exact ⟨rfl, fun r' is => by cases is; rfl, fun ref is => by cases is⟩
  · cases through : at_.through with
    | none =>
      rw [through] at mem
      cases mem
    | some ref =>
      rw [through] at mem
      obtain rfl := List.mem_singleton.1 mem
      exact ⟨rfl, fun r is => (by cases is), fun ref' is => by cases is; rfl⟩

/-- The place an act that forms a run uses is the run's base, where that starts in a run. -/
theorem base_uses {σ : StateSetting} {rd : ActReads σ} {name : String} {fuel : Nat} {run : RunBorrow} {e : Tree}
    {bs ls us form : List (Act σ)} {at1 : PlaceAt} {lo hi : String} {ty : σ.Ty} {made : RunSource}
    (parts : RunActsOf rd name fuel run e bs at1 ls lo us hi ty made form) : UsesAt at1 (formTarget form) := by
  intro ref i tail through path
  have steps : at1.path ≠ [] := by
    rw [path]
    exact List.cons_ne_nil _ _
  refine ⟨parts.forms.target fun nowhere => ?_, fun known => ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, ways⟩ := source_cases parts.source
    rcases ways with ⟨_, none_, _⟩ | ⟨_, ⟨_, _, place, _⟩ | ⟨_, _, _, _, _, _, place⟩ | ⟨_, _, below, _⟩⟩
    · exact absurd none_ steps
    · rw [place] at nowhere
      cases nowhere
    · rw [place] at nowhere
      cases nowhere
    · rw [below]
      exact steps
  suffices both : formTarget form ≠ [] ∧ ∀ t ∈ formTarget form, t ∈ at1.paths from both.2
  have by_root : ∀ r, at1.root = some r → (⟨.root r, at1.path⟩ : ActPath) ∈ at1.paths := by
    intro r root
    unfold PlaceAt.paths
    rw [root]
    exact List.mem_append_left _ (List.mem_singleton_self _)
  have by_ref : ∀ r, at1.through = some r → (⟨.through r, at1.path⟩ : ActPath) ∈ at1.paths := by
    intro r is
    unfold PlaceAt.paths
    rw [is]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have one : ∀ {act : Act σ} {rest : List (Act σ)} {t : ActPath}, act.place? = some t → t ∈ at1.paths →
      formTarget (act :: rest) ≠ [] ∧ ∀ x ∈ formTarget (act :: rest), x ∈ at1.paths := by
    intro act rest t place mem
    have is : formTarget (act :: rest) = [t] := by
      show (act.place?).toList = [t]
      rw [place] <;> rfl
    rw [is]
    exact ⟨List.cons_ne_nil _ _, fun x hx => by rw [List.mem_singleton.1 hx]; exact mem⟩
  obtain ⟨_, _, _, _, _, _, _, ways⟩ := source_cases parts.source
  have forms := parts.forms
  rcases ways with ⟨_, none_, _⟩ | ⟨_, ⟨r, root, place, _⟩ | ⟨root, _, rp, is, named, plain, _⟩ | ⟨_, none_, below, parent, goes, is⟩⟩
  · exact absurd none_ steps
  · cases forms with
    | known root' path' place' =>
      rw [place] at place'
      cases place'
      exact one rfl (by_root r root)
    | part _ none_ =>
      rw [place] at none_
      cases none_
    | below _ _ none_ =>
      rw [place] at none_
      cases none_
  · have run_ := known root rp is named
    rw [plain] at run_
    cases run_
  · cases forms with
    | known root' path' place' =>
      rw [none_] at place'
      cases place'
    | part _ _ _ empty =>
      rw [below] at empty
      exact absurd empty steps
    | below parent' _ _ is' =>
      rw [is] at is'
      cases is'
      rw [below]
      exact one rfl (by_ref parent goes)

section Joined

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

/-- A place's acts after those that give the reference it goes through say where a walk
stops past the elements of the run the reference refers to. -/
theorem elements_past (given : OperandPremises env start received m prior s f K fn rd q written)
    (facts : CutFacts R src m prior s f fn rd q written)
    {p : Tree} (is : p.prod = "place") (walked : WalkedOn R src f fn rd q written p) {name : String} {fuel : Nat}
    {before as later : List (Act (R.setting src))} {at_ : PlaceAt}
    (found : placeActs rd name fuel p = some (before ++ as, at_)) {ref : String} (through : at_.through = some ref)
    (makes : ActsMake before ref) {target : List ActPath} (uses : UsesAt at_ target) {st : State (R.setting src)}
    {b c : ArrivalAt (R.setting src)} {held out : SValuation → Prop} (edge : K.Edge (before ++ (as ++ later)) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held) (taken : ActsTaken (R.setting src) st before b c held out)
    {rb : RunBase} {es ks : List Place}
    (content : ∀ v, out v → CoversUnder (R.setting src) (st.applyAll before) c v →
      contentIn (evalAll (R.setting src) v (st.applyAll before)) ((st.applyAll before).canon ref) =
        some (.range rb es ks)) :
    ElementPast rd (TypedAt fn q written) es as at_.path (st.applyAll before) c out target := by
  intro ak name' fuel' xs ys i tail z c' out' gives typed split_ path
  obtain ⟨w, permits, prem⟩ := given.premises
  obtain ⟨starts, known⟩ := facts.elements is walked found through makes (given.edge edge) placed taken content path
  obtain ⟨some_, among⟩ := uses ref i tail through path
  by_cases possible : ∃ v, out v ∧ CoversUnder (R.setting src) (st.applyAll before) c v
  case neg => exact fun _ _ _ => stops_nowhere (fun v holds covers => possible ⟨v, holds, covers⟩) some_ _
  replace among := among (known possible)
  have edge' := given.edge edge
  obtain ⟨wf, formed⟩ := edge'.formed prem.accepts prem.reads prem.laws
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  exact element_past given edge some_
    (fun t mem => ⟨[], by rw [(paths_path (among t mem)).1, List.append_nil]⟩)
    (fun t mem => by
      cases base : t.base with
      | root r => trivial
      | through ref' =>
        have same := (paths_path (among t mem)).2.2 ref' base
        rw [through] at same
        cases same
        exact ActsMake.known prem.laws wf formed.1 makes)
    (fun t mem => starts t (among t mem)) ak name' fuel' xs ys i tail z c' out' gives typed split_ path

/-- The base of a run whose borrow the reading types is a place it walks. -/
theorem base_walked (given : OperandPremises env start received m prior s f K fn rd q written) {e : Tree}
    {run : RunBorrow} (is : e.prod = "expr") (borrowed : borrowedRun e = some run) (mem : (q, written e) ∈ typedExprs fn) (origin : RowOrigin R src f fn rd q written e) :
    run.base.prod = "place" ∧ WalkedOn R src f fn rd q written run.base := by
  obtain ⟨w, permits, prem⟩ := given.premises
  obtain ⟨tree, top, listed⟩ := given.reads
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.fn_
  obtain ⟨mv, held_, back, _, _⟩ := reading_written prem.reads hf listed
  have seen := run_seen prem.reads hf held_ is borrowed (by rw [← back]; exact mem)
  exact ⟨seen.1, .of_walked seen.1 (.inl (by rw [back]; exact seen.2.1)) ((origin_run origin borrowed).1 seen.1)⟩

/-- What the walk of a run needs at the cut after its endpoints. -/
theorem runCut_of (given : OperandPremises env start received m prior s f K fn rd q written)
    (facts : CutFacts R src m prior s f fn rd q written) {name : String} {fuel : Nat} {run : RunBorrow} {e : Tree}
    {bs ls us form later : List (Act (R.setting src))} {at1 : PlaceAt} {lo hi : String} {ty : (R.setting src).Ty}
    {made : RunSource} (parts : RunActsOf rd name fuel run e bs at1 ls lo us hi ty made form) (is : e.prod = "expr")
    (borrowed : borrowedRun e = some run) (mem : (q, written e) ∈ typedExprs fn) (origin : RowOrigin R src f fn rd q written e) {st : State (R.setting src)}
    {b : ArrivalAt (R.setting src)} {held : SValuation → Prop}
    (edge : K.Edge (bs ++ ((ls ++ us) ++ (form ++ later))) st b held) (placed : NamesPlaced rd.names f.readAct st b held)
    {above : List Tree} (of_ : above = run.base.kids.drop 1 ∨ above = reachedSteps (run.base.kids.drop 1))
    (below : belowSteps above = reachedSteps (run.base.kids.drop 1)) :
    RunCut K rd name run above at1 bs ls lo us hi form later st b held := by
  rintro h c0 out0 z u c out row evs taken0 says ⟨row0, evs0, stands0⟩ taken edge2 stands stand
  -- A continuation can start with an independent constraint. Without
  -- a covered input the walk needs no identification of a parent.
  by_cases input : ∃ v, out v ∧ CoversUnder (R.setting src) ((st.applyAll bs).applyAll (ls ++ us)) c v
  · have rootless : Formed.Rootless bs := (Formed.walks_rootless rd fuel).place _ _ _ parts.base
    obtain ⟨named, formed⟩ := facts.runs parts borrowed mem origin is (given.edge edge) placed taken0 of_ below says
      (given.inRow (K.edge_after rootless edge taken0) stands0) taken (given.inRow edge2 stands) stand input
    exact asks_of_named given is borrowed mem parts.lower parts.upper edge stand named formed
  · exact parts.forms.uncovered input _ h z u

/-- A place below the reference its binding holds, where the elements of a run are passed. -/
theorem basePast_of (given : OperandPremises env start received m prior s f K fn rd q written)
    (facts : CutFacts R src m prior s f fn rd q written)
    {p : Tree} (is : p.prod = "place") (walked : WalkedOn R src f fn rd q written p) {name : String} {fuel : Nat}
    {acts later : List (Act (R.setting src))} {at_ : PlaceAt} (found : placeActs rd name fuel p = some (acts, at_))
    {target : List ActPath} (uses : UsesAt at_ target) {st : State (R.setting src)} {b : ArrivalAt (R.setting src)}
    {held : SValuation → Prop} (edge : K.Edge (acts ++ later) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held) (r : String) :
    BasePast K rd (TypedAt fn q written) name r acts later at_ target st b held := by
  intro as rb es ks c out split_ through taken _ content
  subst split_
  exact elements_past given facts is walked (before := [.read (name ++ " reference") r []]) (as := as)
    (later := later) found through ⟨_, List.mem_singleton_self _, rfl⟩ uses edge placed taken content

/-- What the walk of a place needs of its acts, wherever a later act uses the place. -/
theorem placeNeeds_of (given : OperandPremises env start received m prior s f K fn rd q written)
    (facts : CutFacts R src m prior s f fn rd q written)
    {p : Tree} (is : p.prod = "place") (walked : WalkedOn R src f fn rd q written p) {name : String} {fuel : Nat}
    {acts later : List (Act (R.setting src))} {at_ : PlaceAt} (found : placeActs rd name fuel p = some (acts, at_))
    {target : List ActPath} (uses : UsesAt at_ target) {st : State (R.setting src)} {b : ArrivalAt (R.setting src)}
    {held : SValuation → Prop} (edge : K.Edge (acts ++ later) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held) :
    PlaceNeeds K rd (TypedAt fn q written) name p acts later at_ target st b held := by
  obtain ⟨w, permits, prem⟩ := given.premises
  obtain ⟨tree, top, listed⟩ := given.reads
  refine ⟨basePast_of given facts is walked found uses edge placed, ?_⟩
  intro x above step rest r run fl bs at1 ls lo us hi ty made form tail kids plain scope borrows parts mem split_ root through
  subst split_
  have mem : (q, written (borrowOf (.node p.prod ((.node "pbase" [.leaf x] :: above) ++ [step])))) ∈
      typedExprs fn := mem
  obtain ⟨_, _, base_, _⟩ := run_borrow_parts borrows
  have aboveIs : above = run.base.kids.drop 1 := by
    rw [base_]
    show above = ((((.node "pbase" [.leaf x] :: above) ++ [step]).dropLast).drop 1 : List Tree)
    rw [List.dropLast_concat] <;> rfl
  obtain ⟨basePlace, baseWalked⟩ := base_walked given
    (e := borrowOf (.node p.prod ((.node "pbase" [.leaf x] :: above) ++ [step]))) rfl borrows mem (origin_range walked.2 is kids)
  have edge1 : K.Edge (bs ++ ((ls ++ us) ++ ((form ++ tail) ++ later))) st b held := by
    have same : (bs ++ ((ls ++ us) ++ (form ++ tail))) ++ later = bs ++ ((ls ++ us) ++ ((form ++ tail) ++ later)) := by
      simp only [List.append_assoc]
    rw [← same]
    exact edge
  have edge2 : K.Edge (bs ++ ((ls ++ us) ++ (form ++ (tail ++ later)))) st b held := by
    rw [← List.append_assoc form]
    exact edge1
  obtain ⟨wf, formed⟩ := (given.edge edge1).formed prem.accepts prem.reads prem.laws
  refine ⟨basePast_of given facts basePlace baseWalked parts.base (base_uses parts) edge1 placed r,
    form_apart prem.laws (listed_wild listed) wf parts formed,
    runCut_of given facts parts rfl borrows mem (origin_range walked.2 is kids) edge2 placed (.inl aboveIs)
      (by rw [← aboveIs, reached_plain plain]), ?_⟩
  intro rb es ks c0 out0 c out taken0 taken1 _ content
  have whole : st.applyAll (bs ++ ((ls ++ us) ++ form)) = (st.applyAll bs).applyAll ((ls ++ us) ++ form) :=
    State.applyAll_append _ _ _
  have acts_ : bs ++ ((ls ++ us) ++ (form ++ tail)) = (bs ++ ((ls ++ us) ++ form)) ++ tail := by
    simp only [List.append_assoc]
  obtain ⟨init, last, formIs, main⟩ := parts.forms.last
  have makes : ActsMake (bs ++ ((ls ++ us) ++ form)) (name ++ " run") :=
    .right (.right ⟨last, by rw [formIs]; exact List.mem_append_right _ (List.mem_singleton_self _), main⟩)
  rw [← whole] at content ⊢
  rw [acts_] at found edge
  rw [List.append_assoc] at edge
  exact elements_past given facts is walked found through makes uses edge placed (taken0.append taken1) content

/-- What the walk of a run needs of its acts. -/
theorem runNeeds_of (given : OperandPremises env start received m prior s f K fn rd q written)
    (facts : CutFacts R src m prior s f fn rd q written)
    {name : String} {fuel : Nat} {run : RunBorrow} {e : Tree}
    {bs ls us form later : List (Act (R.setting src))} {at1 : PlaceAt} {lo hi : String} {ty : (R.setting src).Ty}
    {made : RunSource} (parts : RunActsOf rd name fuel run e bs at1 ls lo us hi ty made form) (is : e.prod = "expr")
    (borrowed : borrowedRun e = some run) (mem : (q, written e) ∈ typedExprs fn) (origin : RowOrigin R src f fn rd q written e) {st : State (R.setting src)}
    {b : ArrivalAt (R.setting src)} {held : SValuation → Prop} (edge : K.Edge ((bs ++ ls ++ us ++ form) ++ later) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held) :
    RunNeeds K rd (TypedAt fn q written) name run bs at1 ls lo us hi form later st b held := by
  obtain ⟨w, permits, prem⟩ := given.premises
  obtain ⟨tree, top, listed⟩ := given.reads
  obtain ⟨basePlace, baseWalked⟩ := base_walked given is borrowed mem origin
  have edge1 : K.Edge (bs ++ ((ls ++ us) ++ (form ++ later))) st b held := by
    have same : (bs ++ ls ++ us ++ form) ++ later = bs ++ ((ls ++ us) ++ (form ++ later)) := by
      simp only [List.append_assoc]
    rw [← same]
    exact edge
  obtain ⟨wf, formed⟩ := (given.edge edge1).formed prem.accepts prem.reads prem.laws
  refine ⟨?_, form_apart prem.laws (listed_wild listed) wf parts formed, fun above of_ below =>
    runCut_of (later := [] ++ later) given facts parts is borrowed mem origin edge1 placed of_ below⟩
  have edge2 : K.Edge (bs ++ ((ls ++ us) ++ ((form ++ []) ++ later))) st b held := by
    rw [List.append_nil]
    exact edge1
  exact placeNeeds_of given facts basePlace baseWalked parts.base (base_uses parts) edge2 placed

/-! ## The parts of the step -/

/-- The cut where the acts of a place have been taken. -/
theorem foundCut_of (given : OperandPremises env start received m prior s f K fn rd q written) {p : Tree}
    (is : p.prod = "place") (walked : WalkedOn R src f fn rd q written p) {fuel : Nat} {name : String}
    {acts : List (Act (R.setting src))} {at_ : PlaceAt} (found : placeActs rd name fuel p = some (acts, at_))
    {later : List (Act (R.setting src))} {st : State (R.setting src)} {b c : ArrivalAt (R.setting src)}
    {held out : SValuation → Prop} (edge : K.Edge (acts ++ later) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held) (taken : ActsTaken (R.setting src) st acts b c held out)
    {row : Row Q} {evs : List RowEvent} (beside : K.Stands row evs (st.applyAll acts) c) :
    FoundCut R src m prior s f fn rd q written p at_ later (st.applyAll acts) c out where
  is := is
  walked := walked
  acts := ⟨name, fuel, acts, st, b, held, found, given.edge edge, placed, taken, rfl⟩
  row := given.inRow (K.edge_after ((Formed.walks_rootless rd fuel).place _ _ _ found) edge taken) beside

/-- A root that a place's acts reach with no reference is a binding of the activation, and
no parameter's referent. -/
theorem root_ordinary (given : OperandPremises env start received m prior s f K fn rd q written) {p : Tree}
    {fuel : Nat} {name : String} {acts : List (Act (R.setting src))} {at_ : PlaceAt}
    (found : placeActs rd name fuel p = some (acts, at_)) {later : List (Act (R.setting src))}
    {st : State (R.setting src)} {b c : ArrivalAt (R.setting src)} {held out : SValuation → Prop}
    (edge : K.Edge (acts ++ later) st b held) (placed : NamesPlaced rd.names f.readAct st b held)
    (taken : ActsTaken (R.setting src) st acts b c held out) (none_ : at_.through = none) {r : String}
    (root : at_.root = some r) : (st.applyAll acts).formal? r = none ∧ referentBinding r = none ∧
      ∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) c v →
        c.place r = some (Place.binding f.readAct r) := by
  obtain ⟨w, permits, prem⟩ := given.premises
  obtain ⟨tree, top, listed⟩ := given.reads
  have rootless : Formed.Rootless acts := (Formed.walks_rootless rd fuel).place _ _ _ found
  obtain ⟨x, scope⟩ := direct_root found none_ root
  obtain ⟨own, plain⟩ := (given.edge (K.edge_after rootless edge taken)).named prem.accepts prem.reads prem.laws given.fn_
    listed scope
  exact ⟨own, plain, fun v holds covers => placed.after taken rootless v holds covers x r scope⟩

/-- The part `places` of the step: a walked place is the one its acts name, or the number
of selected entries they read. -/
theorem places_found (given : OperandPremises env start received m prior s f K fn rd q written)
    (facts : CutFacts R src m prior s f fn rd q written)
    {n : Nat} (atoms : AtomsTo K fn rd q written n) {fuel : Nat} (le : fuel ≤ n + 1) {p : Tree} (is : p.prod = "place")
    (walked : WalkedOn R src f fn rd q written p) {fuel' : Nat} {name : String} {acts : List (Act (R.setting src))} {at_ : PlaceAt}
    (found : placeActs rd name fuel' p = some (acts, at_)) {later st b held acc} {k : KeyedPlace → Row Q}
    (edge : K.Edge (acts ++ later) st b held) (placed : NamesPlaced rd.names f.readAct st b held)
    (stands : K.Stands (withPlace (R.params src) (R.source src) f.readAct rd.names fuel p k) acc st b) :
    Evaluated K (withPlace (R.params src) (R.source src) f.readAct rd.names fuel p) k acts
      (fun st c v place => Reached (R.params src) (R.source src) f.readAct at_ (reachedSteps (p.kids.drop 1)) st c v place ∧
        (PlaceThere c.store place.place → at_.InUse st later → at_.Reads st c v place) ∧
          at_.Keys st v place.keys)
      Eq at_.paths acc st b held := by
  obtain ⟨w, permits, prem⟩ := given.premises
  have rootless : Formed.Rootless acts := (Formed.walks_rootless rd fuel').place _ _ _ found
  refine (place_taken given atoms le is walked found edge placed
    (placeNeeds_of given facts is walked found (uses_self at_) edge placed) stands).says_stood ?_
  intro c out row evs taken beside v kp holds covers says
  refine ⟨says, fun there use => ?_, says.keys⟩
  have edge1 := K.edge_after rootless edge taken
  have cut := foundCut_of given is walked found edge placed taken beside
  by_cases number : at_.path = [] ∧ ∃ ref w, at_.through = some ref ∧
      NumberRef (R.setting src) (st.applyAll acts) v c.store ref w
  · obtain ⟨empty, ref, w, goes, n⟩ := number
    obtain ⟨place, keys⟩ := says.number goes empty n
    exact .inr ⟨w, place.symm, keys.symm, (facts.number cut ref w goes empty use v holds covers n).1⟩
  refine .inl (says.is prem.laws ((given.edge edge1).formed prem.accepts prem.reads prem.laws).1 covers there
    (fun none_ r root =>
      let ⟨own, plain, at_place⟩ := root_ordinary given found edge placed taken none_ root
      ⟨own, plain, use.1 none_ r root, by rw [covers.2.1]; exact at_place v holds covers⟩)
    (fun none_ r root => facts.own cut none_ r root use v holds covers kp says)
    (fun ref h goes content => facts.through cut ref h goes use v holds covers
      (fun empty w n => number ⟨empty, ref, w, goes, n⟩) kp says content))

/-- A run has each type that is one of references. -/
theorem range_typed {σ : StateSetting} (laws : StateLaws σ) {ty rty : σ.Ty} (refers : σ.referent ty = some rty)
    (b : RunBase) (es keys : List Place) : typedHeld σ (.range b es keys) ty = true := by
  have inRange : inTypeRange σ (.range b es keys) ty = true := by
    unfold inTypeRange
    rw [(laws.referent_plain ty rty refers).1, (laws.referent_plain ty rty refers).2]
  unfold typedHeld
  rw [inRange, Bool.true_and]
  exact Option.isSome_iff_exists.mpr ⟨rty, refers⟩

/-- The part `runs` of the step: a run that a typed expression borrows is the one its acts
name, of the type the reading gives it. -/
theorem runs_found (given : OperandPremises env start received m prior s f K fn rd q written)
    (facts : CutFacts R src m prior s f fn rd q written)
    {n : Nat} (atoms : AtomsTo K fn rd q written n) {fuel : Nat} (le : fuel ≤ n + 1) {e : Tree} {run : RunBorrow}
    (borrowed : borrowedRun e = some run) (mem : (q, written e) ∈ typedExprs fn) (origin : RowOrigin R src f fn rd q written e) {fuel' : Nat} {name : String}
    {acts : List (Act (R.setting src))} {made : RunSource} (gives : runActs rd name fuel' run e = some (acts, made))
    {later st b held acc} {k : Held → Row Q} (edge : K.Edge (acts ++ later) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    (stands : K.Stands (withRunOf (R.params src) (R.source src) f.readAct rd.names fuel run k) acc st b) :
    Evaluated K (withRunOf (R.params src) (R.source src) f.readAct rd.names fuel run) k acts
      (fun st _ v h => StandsFor rd st e name v h) (Alike E) [] acc st b held := by
  obtain ⟨w, permits, prem⟩ := given.premises
  obtain ⟨tree, top, listed⟩ := given.reads
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.fn_
  obtain ⟨mv, held_, back, types, _⟩ := reading_written prem.reads hf listed
  have mem' : (q, mv.written e) ∈ typedExprs fn := by
    rw [← back]
    exact mem
  have is : e.prod = "expr" := (RootTypes.written_prod held_ e).symm.trans (RootTypes.typed_prod _ mem')
  cases fuel' with
  | zero =>
    unfold runActs at gives
    cases gives
  | succ fuel' =>
  obtain ⟨bs, at1, ls, lo, us, hi, ty, form, parts, rfl⟩ := run_cases gives
  have ran := run_taken (target := []) given atoms le borrowed is mem origin parts edge placed
    (runNeeds_of given facts parts is borrowed mem origin edge placed) stands
  refine Evaluated.map (g := fun h => h) (g' := fun h => h) ran ?_ fun x y same => ?_
  · rintro st1 _ v h ⟨⟨rb, es, ks, rfl⟩, content⟩
    refine ⟨content, fun t type => ?_⟩
    obtain ⟨_, _, refers, _⟩ := run_referent prem.reads hf held_ is borrowed mem' ((types e).symm.trans type)
    exact range_typed prem.laws refers rb es ks
  · rw [same]
    exact .refl _

end Joined

end DescribeProof
end Kernel

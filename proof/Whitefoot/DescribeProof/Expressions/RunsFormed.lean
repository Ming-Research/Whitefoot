module

public import Whitefoot.DescribeProof.Expressions.RunParts
public import Whitefoot.DescribeProof.Expressions.Conditions
public import Whitefoot.DescribeProof.Expressions.PlaceWalks

/-!
# The walks of places and of runs, joined (part L8, #2200)

`formed_run` walks a run's endpoints and forms it from a base found already. A place is
found below its binding, below the reference that the binding holds, or below a run its
range step forms (`place_taken`); a run is taken of a place or of a reference
(`run_taken`). What the acts must say where the row stops at a subscript past a run's
elements or at a run's endpoints, and that the acts name the run the row makes, are the
parameters `PlaceNeeds` and `RunNeeds`, each asked at the cut the walk comes to.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs

/-! ## Shapes -/

/-- The steps of a place below its binding, below the reference a first referent step
reads, or below the run its last range step forms. -/
def reachedSteps (steps : List Tree) : List Tree :=
  if steps.any (fun s => hasNode s.kids "range_tail") then
    (steps.reverse.takeWhile fun s => !hasNode s.kids "range_tail").reverse
  else belowSteps steps

/-- The last range supplies the reference. Its suffix is exactly the
ordinary steps the acts take, even when the base contains another run. -/
theorem reached_ranged {above rest : List Tree} {s : Tree} (range : hasNode s.kids "range_tail" = true)
    (each : ∀ x ∈ rest, TakenStep x) : reachedSteps (above ++ s :: rest) = rest := by
  have present : (above ++ s :: rest).any (fun a => hasNode a.kids "range_tail") = true :=
    List.any_eq_true.2 ⟨s, List.mem_append_right _ List.mem_cons_self, range⟩
  have rev : (above ++ s :: rest).reverse = rest.reverse ++ s :: above.reverse := by
    simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
  unfold reachedSteps
  rw [ite_eq_left present, rev, RootTypes.take_while_front
    (fun x hx => by rw [(each x (List.mem_reverse.1 hx)).plain] <;> rfl)
    (by rw [range] <;> rfl), List.reverse_reverse]

theorem reached_plain {steps : List Tree} (each : ∀ x ∈ steps, hasNode x.kids "range_tail" = false) :
    reachedSteps steps = belowSteps steps := by
  unfold reachedSteps
  apply ite_eq_right
  intro h
  obtain ⟨x, hx, range⟩ := List.any_eq_true.1 h
  exact Bool.false_ne_true ((each x hx).symm.trans range)

theorem withRun_owned {Q : Type} (sub? : Option Subscript) (o o' : Owned) (l h : Held) (k : Held → Row Q) :
    withRun sub? (.owned o) l h k = withRun sub? (.owned o') l h k := by
  unfold withRun
  split <;> rfl

section Walk

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

/-! ## A run of a base found already -/

/-- The endpoints of a run whose borrow the reading types are atoms walked with less
fuel, and borrow no place. -/
theorem ends_atoms (given : OperandPremises env start received m prior s f K fn rd q written) {n : Nat}
    (atoms : AtomsTo K fn rd q written n) {fuel : Nat} (le : fuel ≤ n) {e : Tree} {run : RunBorrow}
    (is : e.prod = "expr") (borrowed : borrowedRun e = some run) (mem : (q, written e) ∈ typedExprs fn) (origin : RowOrigin R src f fn rd q written e) :
    (AtomTaken K rd fuel run.lo ∧ borrowedOutright (atomExpr run.lo) = none) ∧
      AtomTaken K rd fuel run.hi ∧ borrowedOutright (atomExpr run.hi) = none := by
  obtain ⟨w, permits, h⟩ := given.premises
  obtain ⟨tree, top, listed⟩ := given.reads
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.fn_
  obtain ⟨mv, held_, back, _, _⟩ := reading_written h.reads hf listed
  rw [back] at mem
  obtain ⟨⟨lo, loTyped, loPlain⟩, hi, hiTyped, hiPlain⟩ := run_ends h.reads hf held_ is borrowed mem
  exact ⟨⟨atoms fuel le _ lo ⟨by rw [back]; exact loTyped, (origin_run origin borrowed).2.1⟩, loPlain⟩,
    atoms fuel le _ hi ⟨by rw [back]; exact hiTyped, (origin_run origin borrowed).2.2⟩, hiPlain⟩

/-- A run's endpoints are evaluated and the run is formed, of a base found already, and a
walk goes on from it. -/
theorem formed_run (given : OperandPremises env start received m prior s f K fn rd q written) {fuel : Nat}
    {run : RunBorrow} (lower : AtomTaken K rd fuel run.lo ∧ borrowedOutright (atomExpr run.lo) = none)
    (upper : AtomTaken K rd fuel run.hi ∧ borrowedOutright (atomExpr run.hi) = none) {nlo nhi lo hi name : String}
    {fl fu : Nat} {ls us form ys later : List (Act (R.setting src))} (one : atomActs rd nlo fl run.lo = some (ls, lo))
    (two : atomActs rd nhi fu run.hi = some (us, hi)) (rootless : Formed.Rootless form) {β : Type}
    {V : Held → (β → Row Q) → Row Q} {k : β → Row Q} {says : Says (R.setting src) β} {like : β → β → Prop}
    {target : List ActPath} {st b held acc} {base : Held}
    (edge : K.Edge ((ls ++ us) ++ ((form ++ ys) ++ later)) st b held) (placed : NamesPlaced rd.names f.readAct st b held)
    (stands : K.Stands (withEnds (R.params src) (R.source src) f.readAct rd.names fuel run.step run.lo run.hi
      (fun r => V r k) base) acc st b)
    (asks : ∀ z u c out row evs, ActsTaken (R.setting src) st (ls ++ us) b c held out →
      K.Edge (form ++ (ys ++ later)) (st.applyAll (ls ++ us)) c out → K.Stands row evs (st.applyAll (ls ++ us)) c →
      EndsStand rd run lo hi z u (st.applyAll (ls ++ us)) c out →
      RunAsks ((R.params src).subscript (R.source src) run.step) (st.applyAll (ls ++ us)) form name c out base z u)
    (next : ∀ evs r c out, ActsTaken (R.setting src) st ((ls ++ us) ++ form) b c held out →
      (∃ rb es, r = .range rb es base.selectors) →
      (∀ v, out v → CoversUnder (R.setting src) (st.applyAll ((ls ++ us) ++ form)) c v →
        contentIn (evalAll (R.setting src) v (st.applyAll ((ls ++ us) ++ form)))
          ((st.applyAll ((ls ++ us) ++ form)).canon name) = some r) →
      K.Edge (ys ++ later) (st.applyAll ((ls ++ us) ++ form)) c out →
      K.Stands (V r k) (acc ++ evs) (st.applyAll ((ls ++ us) ++ form)) c →
      Evaluated K (V r) k ys says like target (acc ++ evs) (st.applyAll ((ls ++ us) ++ form)) c out) :
    Evaluated K (fun k => withEnds (R.params src) (R.source src) f.readAct rd.names fuel run.step run.lo run.hi
      (fun r => V r k) base) k ((ls ++ us) ++ (form ++ ys)) says like target acc st b held := by
  have whole : st.applyAll ((ls ++ us) ++ form) = (st.applyAll (ls ++ us)).applyAll form := State.applyAll_append _ _ _
  rw [whole] at next
  refine ends_taken (V := fun l h k => withRun ((R.params src).subscript (R.source src) run.step) base l h fun r => V r k)
    given lower.1 lower.2 upper.1 upper.2 one two (ys := form ++ ys) (later := later)
    (by rw [List.append_assoc] at edge; exact edge) placed stands ?_
  intro evs l h l' h' c out taken al ah value edge1 stands1
  have edge2 : K.Edge (form ++ (ys ++ later)) (st.applyAll (ls ++ us)) c out := by
    rw [← List.append_assoc]
    exact edge1
  have ask := fun z u (el : l = .owned (.int 64 false z)) (eh : h = .owned (.int 64 false u)) =>
    asks z u c out _ _ taken edge2 stands1 fun v holds covers => by
      have both := value v holds covers
      rw [el, eh] at both
      exact both
  refine run_evaluated stands1 al ah (fun z u el eh less => ?_) (fun z u rb es keys el eh le is over => ?_)
    fun z u r evs1 el eh le made stands2 => ?_
  · exact ((ask z u el eh).low less).walk _ _
  · exact ((ask z u el eh).past rb es keys is le over).walk _ _
  · obtain ⟨roots, last, taken2, holds⟩ := (ask z u el eh).formed r le made
    have first : Evaluated K (fun k => k r) (fun r => V r k) form
        (fun st1 _ v r => contentIn (evalAll (R.setting src) v st1) (st1.canon name) = some r)
        (fun x y => x = r ∧ y = r) [] (acc ++ evs ++ evs1) (st.applyAll (ls ++ us)) c out :=
      .here (x := r) (y := r) stands2 ⟨rfl, rfl⟩ taken2 roots holds
    refine first.bind (V := V) fun evs2 x y c' out' taken3 _ value2 alike stands3 => ?_
    obtain ⟨ex, ey⟩ := alike
    rw [ey] at stands3
    rw [ex] at value2 ⊢
    have all : acc ++ (evs ++ evs1 ++ evs2) = acc ++ evs ++ evs1 ++ evs2 := by simp only [List.append_assoc]
    have rest := next (evs ++ evs1 ++ evs2) r c' out' (taken.append taken3) made.range value2
      (K.edge_after rootless edge2 taken3) (by rw [all]; exact stands3)
    rw [all] at rest
    exact rest

/-! ## What the walks need -/

/-- What the walk of a base needs where a step takes an element past the run its binding
refers to (`base_taken`). -/
def BasePast (K : Walking (R.setting src) Q f.readAct E) (rd : ActReads (R.setting src))
    (T : Tree → Prop) (name r : String)
    (acts later : List (Act (R.setting src))) (at_ : PlaceAt) (target : List ActPath) (st : State (R.setting src))
    (b : ArrivalAt (R.setting src)) (held : SValuation → Prop) : Prop :=
  ∀ as base es ks c out, acts = .read (name ++ " reference") r [] :: as →
    at_.through = some (name ++ " reference") →
    ActsTaken (R.setting src) st [.read (name ++ " reference") r []] b c held out →
    K.Edge (as ++ later) (st.applyAll [.read (name ++ " reference") r []]) c out →
    (∀ v, out v → CoversUnder (R.setting src) (st.applyAll [.read (name ++ " reference") r []]) c v →
      contentIn (evalAll (R.setting src) v (st.applyAll [.read (name ++ " reference") r []]))
        ((st.applyAll [.read (name ++ " reference") r []]).canon (name ++ " reference")) = some (.range base es ks)) →
    ElementPast rd T es as at_.path (st.applyAll [.read (name ++ " reference") r []]) c out target

/-- What the walk of a run needs where its endpoints are evaluated, after a base
`BaseSays` describes. -/
def RunCut (K : Walking (R.setting src) Q f.readAct E) (rd : ActReads (R.setting src)) (name : String) (run : RunBorrow)
    (above : List Tree) (q : PlaceAt) (bs ls : List (Act (R.setting src))) (lo : String)
    (us : List (Act (R.setting src))) (hi : String) (form later : List (Act (R.setting src))) (st : State (R.setting src))
    (b : ArrivalAt (R.setting src)) (held : SValuation → Prop) : Prop :=
  ∀ h c0 out0 z u c out row evs, ActsTaken (R.setting src) st bs b c0 held out0 →
    (∀ v, out0 v → CoversUnder (R.setting src) (st.applyAll bs) c0 v →
      BaseSays (R.params src) (R.source src) f.readAct q above (st.applyAll bs) c0 v h) →
    (∃ row0 evs0, K.Stands row0 evs0 (st.applyAll bs) c0) →
    ActsTaken (R.setting src) (st.applyAll bs) (ls ++ us) c0 c out0 out →
    K.Edge (form ++ later) ((st.applyAll bs).applyAll (ls ++ us)) c out →
    K.Stands row evs ((st.applyAll bs).applyAll (ls ++ us)) c →
    EndsStand rd run lo hi z u ((st.applyAll bs).applyAll (ls ++ us)) c out →
    RunAsks ((R.params src).subscript (R.source src) run.step) ((st.applyAll bs).applyAll (ls ++ us)) form name c out h z u

/-- The endpoints' acts name nothing that the place the forming act uses is read by. -/
def EndsApart (form mid : List (Act (R.setting src))) : Prop :=
  ∀ p ∈ formTarget form, ∀ b ∈ mid, ∀ n ∈ p.namesTo 1, b.gives n = false

/-- A later act uses some places `target`, which are among those the acts reach the place as
where that place starts in a run. -/
def UsesAt (at_ : PlaceAt) (target : List ActPath) : Prop :=
  ∀ ref i tail, at_.through = some ref → at_.path = .index i :: tail →
    target ≠ [] ∧ ((at_.root = none → ∀ rp, at_.referent = some rp → rp.path.contains (.index "*") = false → rp.run = true) →
      ∀ t ∈ target, t ∈ at_.paths)

/-- What the walk of a place needs of its acts, `target` being the places a later act
uses where the walk stops before it finds the place. -/
structure PlaceNeeds (K : Walking (R.setting src) Q f.readAct E) (rd : ActReads (R.setting src))
    (T : Tree → Prop) (name : String) (p : Tree) (acts later : List (Act (R.setting src))) (at_ : PlaceAt) (target : List ActPath)
    (st : State (R.setting src)) (b : ArrivalAt (R.setting src)) (held : SValuation → Prop) : Prop where
  /-- A subscript of the run a reference refers to is past it. -/
  past : ∀ r, BasePast K rd T name r acts later at_ target st b held
  /-- The same of the base of the run a range step forms, that run, and its elements. -/
  run : ∀ x above step rest r run fuel bs q ls lo us hi ty made form tail,
    p.kids = .node "pbase" [.leaf x] :: (above ++ step :: rest) → List.lookup x.text rd.names = some r →
    runBorrow? (.node p.prod ((.node "pbase" [.leaf x] :: above) ++ [step])) = some run →
    RunActsOf rd (name ++ " run") fuel run (borrowOf (.node p.prod ((.node "pbase" [.leaf x] :: above) ++ [step])))
      bs q ls lo us hi ty made form →
    T (.node "atom" [.node "borrow_expr" [wordLeaf "&",
      .node p.prod ((.node "pbase" [.leaf x] :: above) ++ [step])]]) →
    acts = bs ++ ((ls ++ us) ++ (form ++ tail)) → at_.root = none → at_.through = some (name ++ " run") →
    UsesAt q (formTarget form) ∧ EndsApart form (ls ++ us) ∧
      (∀ steps, (steps = run.base.kids.drop 1 ∨ steps = reachedSteps (run.base.kids.drop 1)) →
        belowSteps steps = reachedSteps (run.base.kids.drop 1) →
        RunCut K rd (name ++ " run") run steps q bs ls lo us hi form (tail ++ later) st b held) ∧
      ∀ rb es ks c0 out0 c out, ActsTaken (R.setting src) st bs b c0 held out0 →
        ActsTaken (R.setting src) (st.applyAll bs) ((ls ++ us) ++ form) c0 c out0 out →
        K.Edge (tail ++ later) ((st.applyAll bs).applyAll ((ls ++ us) ++ form)) c out →
        (∀ v, out v → CoversUnder (R.setting src) ((st.applyAll bs).applyAll ((ls ++ us) ++ form)) c v →
          contentIn (evalAll (R.setting src) v ((st.applyAll bs).applyAll ((ls ++ us) ++ form)))
            (((st.applyAll bs).applyAll ((ls ++ us) ++ form)).canon (name ++ " run")) = some (.range rb es ks)) →
        ElementPast rd T es tail at_.path ((st.applyAll bs).applyAll ((ls ++ us) ++ form)) c out target

/-- The same cut facts are available for each smaller place that the
walk reaches, with the later act that uses that particular place. -/
def PlaceCuts (K : Walking (R.setting src) Q f.readAct E) (fn : SourceFn)
    (rd : ActReads (R.setting src)) (q : SPos) (written : Tree → Tree) : Prop :=
  ∀ {p : Tree}, p.prod = "place" → WalkedOn R src f fn rd q written p →
    ∀ {name fuel acts at_}, placeActs rd name fuel p = some (acts, at_) →
    ∀ {target}, UsesAt at_ target → ∀ {later st b held}, K.Edge (acts ++ later) st b held →
      NamesPlaced rd.names f.readAct st b held →
      PlaceNeeds K rd (TypedAt fn q written) name p acts later at_ target st b held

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

/-! ## Places -/

/-- A place below what its binding refers to. -/
theorem referent_taken (given : OperandPremises env start received m prior s f K fn rd q written) {n : Nat}
    (atoms : AtomsTo K fn rd q written n) {fuel : Nat} (le : fuel ≤ n) {x r name : String}
    (scope : List.lookup x rd.names = some r) {k0 : Tree} {t : Tok} {mid : List Tree} (kids : k0.kids = [.leaf t])
    {fuel' : Nat} {as : List (Act (R.setting src))} {at_ : PlaceAt}
    (gives : stepsActs rd name fuel' 0 mid = some (as, at_.path)) (through : at_.through = some (name ++ " reference"))
    (typed : ∀ k ∈ mid, ∀ a ∈ k.kids, a.prod = "atom" → ((q, written (atomExpr a)) ∈ typedExprs fn ∧ RowOrigin R src f fn rd q written a))
    {later st b held acc} {k : KeyedPlace → Row Q} {target : List ActPath}
    (edge : K.Edge ((.read (name ++ " reference") r [] :: as) ++ later) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    (past : BasePast K rd (TypedAt fn q written) name r (.read (name ++ " reference") r [] :: as) later at_ target st b held)
    (stands : K.Stands (withSteps (R.params src) (R.source src) f.readAct rd.names fuel
      { place := Place.binding f.readAct r } (k0 :: mid) k) acc st b) :
    Evaluated K (withSteps (R.params src) (R.source src) f.readAct rd.names fuel
      { place := Place.binding f.readAct r } (k0 :: mid)) k (.read (name ++ " reference") r [] :: as)
      (Reached (R.params src) (R.source src) f.readAct at_ mid) Eq target acc st b held := by
  obtain ⟨w, permits, prem⟩ := given.premises
  cases fuel with
  | zero =>
    have walk : (withSteps (R.params src) (R.source src) f.readAct rd.names 0 { place := Place.binding f.readAct r }
        (k0 :: mid) : (KeyedPlace → Row Q) → Row Q) = fun _ => .outside "a place nested deeper than its tokens" :=
      funext fun k => withSteps_zero _ _ k
    rw [walk]
    exact .outside (by decide +kernel)
  | succ fuel =>
  let more : Held → (KeyedPlace → Row Q) → Row Q := fun h k =>
    afterReferent (R.params src) (R.source src) f.readAct rd.names fuel mid h k
  have walk : (withSteps (R.params src) (R.source src) f.readAct rd.names (fuel + 1)
      { place := Place.binding f.readAct r } (k0 :: mid) : (KeyedPlace → Row Q) → Row Q) =
      fun k => .read (Place.binding f.readAct r) fun h => more h k := funext fun k => withSteps_referent kids fuel _ mid k
  rw [walk] at stands ⊢
  have edge_ : K.Edge ([.read (name ++ " reference") r []] ++ (as ++ later)) st b held := edge
  have rootless : Formed.Rootless ([.read (name ++ " reference") r []] : List (Act (R.setting src))) :=
    Formed.rootless_one rfl
  have rootless' : Formed.Rootless as := (Formed.walks_rootless rd fuel').steps name 0 mid _ gives
  show Evaluated K _ k ([.read (name ++ " reference") r []] ++ as) _ _ _ _ _ _ _
  refine (binding_read given scope edge_ placed stands).bind (V := more) ?_
  intro evs y y' c out taken left value alike stands1
  have edge1 := K.edge_after rootless edge_ taken
  have placed1 := placed.after taken rootless
  obtain ⟨wf, formed⟩ := (given.edge edge1).next.formed prem.accepts prem.reads prem.laws
  cases y with
  | owned o =>
    have walk : more (.owned o) = fun _ => .outside "a referent step of a value that is no reference" := rfl
    rw [walk]
    exact .outside (by decide +kernel)
  | ref p ks =>
    cases alike.leaf rfl
    refine (steps_taken given atoms fuel (by omega) mid typed { place := p, keys := ks } name 0 fuel' as at_.path gives
      later _ _ _ _ k target edge1 placed1 stands1).says_of fun e last taken1 v kp holds covers says => ?_
    exact .inr ⟨_, through, .inl ⟨p, ks, rootless_kept prem.laws taken1 wf formed rootless' value v holds covers, says⟩⟩
  | range base es ks =>
    cases alike.leaf rfl
    cases mid with
    | nil =>
      have walk : more (.range base es ks) = fun _ => .outside "a range reference's referent read whole" := rfl
      rw [walk]
      exact .outside (by decide +kernel)
    | cons t1 ts =>
      have plain : ¬ hasNode t1.kids "range_tail" = true := by
        rw [(steps_shapes gives t1 List.mem_cons_self).plain]
        decide
      have walk : more (.range base es ks) = withElement (R.params src) (R.source src) f.readAct rd.names fuel
          (.range base es ks) (t1 :: ts) := funext fun k => ite_eq_right plain
      rw [walk] at stands1 ⊢
      refine (element_taken given atoms (by omega) typed gives edge1 placed1 stands1
        (past as base es ks c out rfl through taken edge1 value)).says_of fun e last taken1 v kp holds covers says => ?_
      exact .inr ⟨_, through, .inr ⟨base, es, ks,
        rootless_kept prem.laws taken1 wf formed rootless' value v holds covers, says⟩⟩

/-- A ranged walk keeps the depth left at the selected element. The row
can finish there, or continue with the next range at that depth. -/
theorem ranged_chain (given : OperandPremises env start received m prior s f K fn rd q written) {n : Nat}
    (atoms : AtomsTo K fn rd q written n) {fuel : Nat} (le : fuel ≤ n) {p : Tree} (is : p.prod = "place")
    (walked : WalkedOn R src f fn rd q written p) {fuel' : Nat} {name : String}
    {acts : List (Act (R.setting src))} {at_ : PlaceAt} (found : placeActs rd name fuel' p = some (acts, at_))
    {x : Tok} {r : String} {steps : List Tree} (kids : p.kids = .node "pbase" [.leaf x] :: steps)
    (scope : List.lookup x.text rd.names = some r) (has : ∃ a ∈ steps, hasNode a.kids "range_tail" = true)
    {later st b held} {target : List ActPath} (edge : K.Edge (acts ++ later) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held) (cuts : PlaceCuts K fn rd q written) (uses : UsesAt at_ target) :
    ∃ W : (KeyedPlace × Nat → Row Q) → Row Q,
      (∀ k, withSteps (R.params src) (R.source src) f.readAct rd.names fuel { place := Place.binding f.readAct r }
        steps k = W fun y => k y.1) ∧
      (∀ t l u rest k, RunStep t l u → reachedSteps steps ≠ [] →
        withSteps (R.params src) (R.source src) f.readAct rd.names fuel { place := Place.binding f.readAct r }
          (steps ++ t :: rest) k = W fun y =>
          withRangeStep (R.params src) (R.source src) f.readAct rd.names y.2 y.1.borrowed t rest k) ∧
      ∀ acc k, K.Stands (W k) acc st b → Evaluated K W k acts
        (fun st b v y => Reached (R.params src) (R.source src) f.readAct at_ (reachedSteps steps) st b v y.1)
        (fun a b => a = b ∧ a.2 ≤ fuel) target acc st b held := by
  have needs := cuts is walked found uses edge placed
  cases fuel' with
  | zero => unfold placeActs at found; cases found
  | succ fuel' =>
  obtain ⟨x', r', steps', kids', scope', cases_⟩ := place_cases found
  rw [kids] at kids'
  cases kids'
  cases scope.symm.trans scope'
  obtain ⟨typed, ranged⟩ := walkedOn_steps given is walked kids
  rcases cases_ with ⟨_, gives, _⟩ | ⟨_, s0, rest, _, rfl, one, gives, _⟩ |
    ⟨above, step, rest, run, as, made, tail, rfl, initial, range, borrows, formed, gives, rfl, root, through, _⟩
  · obtain ⟨a, mem, yes⟩ := has
    exact absurd yes (by rw [(steps_shapes gives a mem).plain]; decide)
  · obtain ⟨a, mem, yes⟩ := has
    rcases List.mem_cons.1 mem with rfl | mem
    · rw [one] at yes
      cases yes
    · exact absurd yes (by rw [(steps_shapes gives a mem).plain]; decide)
  · rw [reached_ranged range (steps_shapes gives)]
    have mem := ranged above step rest rfl range
    cases fuel' with
    | zero =>
      unfold runActs at formed
      cases formed
    | succ fuel' =>
    obtain ⟨bs, at1, ls, lo, us, hi, ty, form, parts, whole⟩ := run_cases formed
    obtain ⟨lastIs, ends, base_, _⟩ := run_borrow_parts borrows
    have step_ : step = run.step := by
      have last : (Tree.node p.prod ((.node "pbase" [.leaf x] :: above) ++ [step])).kids.getLast? = some step :=
        List.getLast?_concat
      exact Option.some.inj (last.symm.trans lastIs)
    subst step_
    have baseKids : run.base.kids = .node "pbase" [.leaf x] :: above := by
      rw [base_]
      exact List.dropLast_concat
    have split_ : as ++ tail = bs ++ ((ls ++ us) ++ (form ++ tail)) := by rw [whole]; simp only [List.append_assoc]
    obtain ⟨baseUses, apart, cut, elements⟩ := needs.run x above run.step rest r run fuel' bs at1 ls lo us hi ty made form tail
      kids scope borrows parts mem split_ root through
    obtain ⟨basePlace, baseWalked⟩ := base_walked given
      (e := borrowOf (.node p.prod ((.node "pbase" [.leaf x] :: above) ++ [run.step]))) rfl borrows mem
      (origin_range walked.2 is kids)
    rw [split_] at edge ⊢
    have edge0 : K.Edge (bs ++ ((ls ++ us) ++ ((form ++ tail) ++ later))) st b held := by
      have same : bs ++ ((ls ++ us) ++ (form ++ tail)) ++ later = bs ++ ((ls ++ us) ++ ((form ++ tail) ++ later)) := by
        simp only [List.append_assoc]
      rw [← same]
      exact edge
    have rootlessBs : Formed.Rootless bs := (Formed.walks_rootless rd fuel').place _ _ _ parts.base
    have baseWalk : ∃ (B : (Held × Nat → Row Q) → Row Q) (mid : List Tree),
        (mid = run.base.kids.drop 1 ∨ mid = reachedSteps (run.base.kids.drop 1)) ∧
        belowSteps mid = reachedSteps (run.base.kids.drop 1) ∧
        (∀ rest k, withSteps (R.params src) (R.source src) f.readAct rd.names fuel { place := Place.binding f.readAct r }
          (above ++ run.step :: rest) k =
          B (withRanged (R.params src) (R.source src) f.readAct rd.names run.step rest k)) ∧
        ∀ acc J, K.Stands (B J) acc st b → Evaluated K B J bs
          (fun st b v h => BaseSays (R.params src) (R.source src) f.readAct at1 mid st b v h.1)
          (fun x y => Alike E x.1 y.1 ∧ x.2 = y.2 ∧ x.2 ≤ fuel) (formTarget form) acc st b held := by
      classical
      by_cases baseParts : BaseActs rd (name ++ " run") r above bs at1
      · refine ⟨withBase (R.params src) (R.source src) f.readAct rd.names (Place.binding f.readAct r) fuel above,
          above, .inl (by rw [baseKids]; rfl), by rw [baseKids]; exact (reached_plain baseParts.steps.plain).symm,
          fun rest k => withSteps_ranged baseParts.steps ends rest _ k fuel, ?_⟩
        intro acc J stands
        exact base_taken given atoms le scope baseParts (fun k hk => typed k (List.mem_append_left _ hk)) edge0 placed
          ((cuts basePlace baseWalked parts.base baseUses edge0 placed).past r) stands
      have base := parts.base
      cases fuel' with
      | zero => unfold placeActs at base; cases base
      | succ fuel' =>
      obtain ⟨x', r', steps', kids', scope', cases'⟩ := place_cases base
      rw [baseKids] at kids'
      cases kids'
      cases scope.symm.trans scope'
      rcases cases' with ⟨fl, gives, root, direct, _⟩ | ⟨t, s0, rest, as, is_, one, gives, acts_, _, through, _⟩ |
        ⟨front, first, mid, _, _, _, _, eq, _, earlier, _, _, after, _⟩
      · exact absurd (.inl ⟨fl, gives, root, direct⟩) baseParts
      · exact absurd (.inr ⟨t, s0, rest, as, _, is_, one, gives, acts_, through⟩) baseParts
      · have start := RootTypes.RunStart.of_place found kids initial
        rw [eq] at start
        have sub := start.index earlier range
        have nonempty : mid ≠ [] := by intro h; rw [h] at sub; cases sub
        obtain ⟨W, _, next, take⟩ := ranged_chain given atoms le basePlace baseWalked parts.base baseKids scope
          ⟨first, by rw [eq]; exact List.mem_append_right _ List.mem_cons_self, earlier⟩ edge0 placed cuts baseUses
        have reached : reachedSteps above = mid := by rw [eq, reached_ranged earlier (steps_shapes after)]
        have same : belowSteps mid = mid := by
          cases mid with
          | nil => exact absurd rfl nonempty
          | cons a l => exact ite_eq_right (by rw [(steps_shapes after a List.mem_cons_self).not_referent]; decide)
        refine ⟨fun J => W fun y => J (y.1.borrowed, y.2), mid, .inr (by rw [baseKids]; exact reached.symm),
          by rw [baseKids]; exact same.trans reached.symm,
          fun rest k => next _ _ _ rest k ends (by rw [reached]; exact nonempty), ?_⟩
        intro acc J stands
        refine Evaluated.map (g := fun y => (y.1.borrowed, y.2)) (g' := fun y => (y.1.borrowed, y.2))
          (take acc _ stands) ?_ ?_
        · intro st b v y says
          refine .inr ⟨y.1, rfl, ?_⟩
          rw [reached] at says
          rw [same]
          exact says
        · rintro a b ⟨rfl, small⟩
          exact ⟨.refl _, rfl, small⟩
    obtain ⟨B, mid, fromBase, belowBase, walk1, take⟩ := baseWalk
    let leftAt := fun d : Nat => d - 1 - (rest.length - 1) - 1 - 1
    let W := fun k : KeyedPlace × Nat → Row Q => B fun h =>
      withRanged (R.params src) (R.source src) f.readAct rd.names run.step rest (fun kp => k (kp, leftAt h.2)) h
    refine ⟨W, fun k => walk1 rest k, ?_, ?_⟩
    · intro t l u more k second nonempty
      rw [List.append_assoc, List.cons_append, walk1]
      unfold W
      refine congrArg B (funext fun h => ?_)
      cases rest with
      | nil => exact absurd rfl nonempty
      | cons a suffix =>
        rcases h with ⟨h, d⟩
        cases h with
        | owned => rfl
        | ref | range => exact withRangeStep_next ends second a suffix more (steps_shapes gives) d _ k
    intro acc J stands
    refine (take acc _ stands).bind_late apart
      (V := fun h k => withRanged (R.params src) (R.source src) f.readAct rd.names run.step rest
        (fun kp => k (kp, leftAt h.2)) h) ?_
    rintro evs ⟨h, left⟩ ⟨h', left'⟩ c0 out0 taken0 _ value0 ⟨alike, same, small⟩ stands0
    have same : left = left' := same
    subst same
    have small : left ≤ fuel := small
    have value0 : ∀ v, out0 v → CoversUnder (R.setting src) (st.applyAll bs) c0 v →
      BaseSays (R.params src) (R.source src) f.readAct at1 mid (st.applyAll bs) c0 v h := value0
    let k := fun kp : KeyedPlace => J (kp, leftAt left)
    refine Evaluated.map (g := fun kp => (kp, leftAt left)) (g' := fun kp => (kp, leftAt left))
      (says := Reached (R.params src) (R.source src) f.readAct at_ rest) (like := Eq)
      (W := fun k => withRanged (R.params src) (R.source src) f.readAct rd.names run.step rest k (h, left))
      ?_ (fun _ _ _ _ says => says) (fun a b eq => ⟨by rw [eq], by unfold leftAt; omega⟩)
    have go : (fun k : KeyedPlace → Row Q => withRanged (R.params src) (R.source src) f.readAct rd.names run.step rest k
          (h, left)) = (fun k => withRangeStep (R.params src) (R.source src) f.readAct rd.names left h run.step rest k) →
        h' = h → Evaluated K (fun k => withRanged (R.params src) (R.source src) f.readAct rd.names run.step rest k (h, left))
          k ((ls ++ us) ++ (form ++ tail)) (Reached (R.params src) (R.source src) f.readAct at_ rest) Eq target (acc ++ evs)
          (st.applyAll bs) c0 out0 := by
      intro walk2 same
      rw [same] at stands0
      have stands0 : K.Stands (withRangeStep (R.params src) (R.source src) f.readAct rd.names left h run.step rest k)
          (acc ++ evs) (st.applyAll bs) c0 :=
        Eq.mp (congrArg (fun row => K.Stands row (acc ++ evs) (st.applyAll bs) c0) (congrFun walk2 k)) stands0
      rw [walk2]
      cases left with
      | zero =>
        have walk3 : (withRangeStep (R.params src) (R.source src) f.readAct rd.names 0 h run.step rest :
            (KeyedPlace → Row Q) → Row Q) = fun _ => .outside "a place nested deeper than its tokens" :=
          funext fun k => withRangeStep_zero h run.step rest k
        rw [walk3]
        exact .outside (by decide +kernel)
      | succ left =>
        have walk3 : (withRangeStep (R.params src) (R.source src) f.readAct rd.names (left + 1) h run.step rest :
            (KeyedPlace → Row Q) → Row Q) = fun k =>
            withEnds (R.params src) (R.source src) f.readAct rd.names left run.step run.lo run.hi
              (fun run' => withElement (R.params src) (R.source src) f.readAct rd.names left run' rest k) h :=
          funext fun k => withRangeStep_ends ends left h rest k
        rw [walk3] at stands0 ⊢
        have edge1 := K.edge_after rootlessBs edge0 taken0
        have placed1 := placed.after taken0 rootlessBs
        obtain ⟨lower, upper⟩ := ends_atoms (fuel := left) given atoms (by omega)
          (e := borrowOf (.node p.prod ((.node "pbase" [.leaf x] :: above) ++ [run.step]))) rfl borrows mem
          (origin_range walked.2 is kids)
        refine formed_run given lower upper parts.lower parts.upper parts.forms.rootless
          (V := fun run' k => withElement (R.params src) (R.source src) f.readAct rd.names left run' rest k) edge1 placed1
          stands0 (fun z u c out row evs taken edge2 stands2 stand =>
            cut mid fromBase belowBase h c0 out0 z u c out row evs taken0 value0 ⟨_, _, stands0⟩ taken edge2 stands2 stand) ?_
        rintro evs1 _ c out taken1 ⟨rb, es, rfl⟩ named edge2 stands2
        have rootless1 : Formed.Rootless ((ls ++ us) ++ form) :=
          Formed.rootless_append (Formed.rootless_append ((Formed.walks_rootless rd fuel').atom _ _ _ parts.lower)
            ((Formed.walks_rootless rd fuel').atom _ _ _ parts.upper)) parts.forms.rootless
        have placed2 := placed1.after taken1 rootless1
        have typedRest : ∀ k ∈ rest, ∀ a ∈ k.kids, a.prod = "atom" → ((q, written (atomExpr a)) ∈ typedExprs fn ∧ RowOrigin R src f fn rd q written a) :=
          fun k hk => typed k (List.mem_append_right _ (List.mem_cons_of_mem _ hk))
        refine (element_taken given atoms (by omega) typedRest gives edge2 placed2 stands2
          (elements rb es h.selectors c0 out0 c out taken0 taken1 edge2 named)).says_of
          fun e last taken3 v kp holds covers says => ?_
        obtain ⟨w, permits, prem⟩ := given.premises
        obtain ⟨wf, formed⟩ := (given.edge edge2).next.formed prem.accepts prem.reads prem.laws
        exact .inr ⟨_, through, .inr ⟨rb, es, h.selectors, rootless_kept prem.laws taken3 wf formed
          ((Formed.walks_rootless rd _).steps _ _ _ _ gives) named v holds covers, says⟩⟩
    cases h with
    | owned o =>
      have walk2 : (fun k : KeyedPlace → Row Q => withRanged (R.params src) (R.source src) f.readAct rd.names run.step rest
          k (.owned o, left)) = fun _ => .outside "a referent step of a value that is no reference" := rfl
      rw [walk2]
      exact .outside (by decide +kernel)
    | ref => exact go rfl (alike.leaf rfl).symm
    | range => exact go rfl (alike.leaf rfl).symm
termination_by fuel'
decreasing_by omega

/-- A place is found where its acts say (`Reached`). -/
theorem place_taken (given : OperandPremises env start received m prior s f K fn rd q written) {n : Nat}
    (atoms : AtomsTo K fn rd q written n) {fuel : Nat} (le : fuel ≤ n + 1) {p : Tree} (is : p.prod = "place")
    (walked : WalkedOn R src f fn rd q written p) {fuel' : Nat} {name : String} {acts : List (Act (R.setting src))} {at_ : PlaceAt}
    (found : placeActs rd name fuel' p = some (acts, at_)) {later st b held acc} {k : KeyedPlace → Row Q}
    {target : List ActPath} (edge : K.Edge (acts ++ later) st b held) (placed : NamesPlaced rd.names f.readAct st b held)
    (cuts : PlaceCuts K fn rd q written) (uses : UsesAt at_ target)
    (stands : K.Stands (withPlace (R.params src) (R.source src) f.readAct rd.names fuel p k) acc st b) :
    Evaluated K (withPlace (R.params src) (R.source src) f.readAct rd.names fuel p) k acts
      (Reached (R.params src) (R.source src) f.readAct at_ (reachedSteps (p.kids.drop 1))) Eq target acc st b held := by
  have needs := cuts is walked found uses edge placed
  cases fuel with
  | zero =>
    have walk : (withPlace (R.params src) (R.source src) f.readAct rd.names 0 p : (KeyedPlace → Row Q) → Row Q) =
        fun _ => .outside "a place nested deeper than its tokens" := funext fun k => withPlace_zero p k
    rw [walk]
    exact .outside (by decide +kernel)
  | succ fuel =>
  cases fuel' with
  | zero =>
    unfold placeActs at found
    cases found
  | succ fuel' =>
  obtain ⟨x, r, steps, kids, scope, cases_⟩ := place_cases found
  obtain ⟨typed, ranged⟩ := walkedOn_steps given is walked kids
  have tail_ : p.kids.drop 1 = steps := by rw [kids] <;> rfl
  rw [tail_]
  have walk : (withPlace (R.params src) (R.source src) f.readAct rd.names (fuel + 1) p :
      (KeyedPlace → Row Q) → Row Q) = withSteps (R.params src) (R.source src) f.readAct rd.names fuel
        { place := Place.binding f.readAct r } steps := funext fun k => withPlace_steps kids scope fuel k
  rw [walk] at stands ⊢
  rcases cases_ with ⟨fl, gives, root, direct, _⟩ | ⟨t, s0, rest, as, rfl, one, gives, rfl, _, through, _⟩ |
    ⟨above, step, rest, run, as, made, tail, rfl, plain, range, borrows, formed, gives, rfl, root, through, _⟩
  · have shapes := steps_shapes gives
    have same : reachedSteps steps = steps := by
      rw [reached_plain fun x hx => (shapes x hx).plain]
      cases steps with
      | nil => rfl
      | cons y ys => exact ite_eq_right (by rw [(shapes y List.mem_cons_self).not_referent]; decide)
    rw [same]
    refine (steps_taken given atoms fuel (by omega) steps typed _ name 0 fl acts at_.path gives later st b held acc k target
      edge placed stands).says_of fun e last taken1 v kp holds covers says => ?_
    exact .inl ⟨r, direct, root, says⟩
  · have shapes := steps_shapes gives
    have same : reachedSteps (s0 :: rest) = rest := by
      rw [reached_plain fun y hy => ?_]
      · refine ite_eq_left ?_
        unfold isReferentStep
        rw [one]
      · rcases List.mem_cons.1 hy with rfl | hy
        · rw [one]
          rfl
        · exact (shapes y hy).plain
    rw [same]
    exact referent_taken given atoms (by omega) scope one gives through
      (fun k hk => typed k (List.mem_cons_of_mem _ hk)) edge placed (needs.past r) stands
  · obtain ⟨W, finish, _, take⟩ := ranged_chain given atoms (fuel := fuel) (by omega) is walked found
      kids scope ⟨step, List.mem_append_right _ List.mem_cons_self, range⟩ edge placed cuts uses
    rw [show (withSteps (R.params src) (R.source src) f.readAct rd.names fuel { place := Place.binding f.readAct r }
      (above ++ step :: rest) : (KeyedPlace → Row Q) → Row Q) = fun j => W fun y => j y.1 from funext finish] at stands ⊢
    exact Evaluated.map (g := Prod.fst) (g' := Prod.fst) (take acc _ stands)
      (fun _ _ _ _ says => says) (fun _ _ same => congrArg Prod.fst same.1)

/-! ## Runs -/

/-- What the walk of a run that an expression borrows needs of its acts. Its base may go
on from a run of its own. -/
structure RunNeeds (K : Walking (R.setting src) Q f.readAct E) (rd : ActReads (R.setting src))
    (name : String) (run : RunBorrow) (bs : List (Act (R.setting src))) (q : PlaceAt) (ls : List (Act (R.setting src))) (lo : String)
    (us : List (Act (R.setting src))) (hi : String) (form later : List (Act (R.setting src))) (st : State (R.setting src))
    (b : ArrivalAt (R.setting src)) (held : SValuation → Prop) : Prop where
  base : UsesAt q (formTarget form)
  apart : EndsApart form (ls ++ us)
  cut : ∀ above, (above = run.base.kids.drop 1 ∨ above = reachedSteps (run.base.kids.drop 1)) →
    belowSteps above = reachedSteps (run.base.kids.drop 1) →
    RunCut K rd name run above q bs ls lo us hi form ([] ++ later) st b held

/-- The name stands for the run found. -/
def RunHeld {σ : StateSetting} (name : String) : Says σ Held := fun st _ v h =>
  (∃ b es ks, h = .range b es ks) ∧ contentIn (evalAll σ v st) (st.canon name) = some h

/-- A run that a typed expression borrows is the one its acts name. -/
theorem run_taken (given : OperandPremises env start received m prior s f K fn rd q written) {n : Nat}
    (atoms : AtomsTo K fn rd q written n) {fuel : Nat} (le : fuel ≤ n + 1) {e : Tree} {run : RunBorrow}
    (borrowed : borrowedRun e = some run) (is : e.prod = "expr") (mem : (q, written e) ∈ typedExprs fn) (origin : RowOrigin R src f fn rd q written e) {fuel' : Nat}
    {name : String} {bs ls us form : List (Act (R.setting src))} {at1 : PlaceAt} {lo hi : String} {ty : (R.setting src).Ty}
    {made : RunSource} (parts : RunActsOf rd name fuel' run e bs at1 ls lo us hi ty made form) {later st b held acc}
    {k : Held → Row Q} {target : List ActPath} (edge : K.Edge ((bs ++ ls ++ us ++ form) ++ later) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    (cuts : PlaceCuts K fn rd q written) (needs : RunNeeds K rd name run bs at1 ls lo us hi form later st b held)
    (stands : K.Stands (withRunOf (R.params src) (R.source src) f.readAct rd.names fuel run k) acc st b) :
    Evaluated K (withRunOf (R.params src) (R.source src) f.readAct rd.names fuel run) k (bs ++ ls ++ us ++ form)
      (RunHeld name) Eq target acc st b held := by
  obtain ⟨w, permits, prem⟩ := given.premises
  have split_ : bs ++ ls ++ us ++ form = bs ++ ((ls ++ us) ++ (form ++ [])) := by simp only [List.append_assoc, List.append_nil]
  rw [split_] at edge ⊢
  have edge0 : K.Edge (bs ++ ((ls ++ us) ++ ((form ++ []) ++ later))) st b held := by
    have same : bs ++ ((ls ++ us) ++ (form ++ [])) ++ later = bs ++ ((ls ++ us) ++ ((form ++ []) ++ later)) := by
      simp only [List.append_assoc]
    rw [← same]
    exact edge
  have rootlessBs : Formed.Rootless bs := (Formed.walks_rootless rd fuel').place _ _ _ parts.base
  -- The endpoints and the forming acts, after either kind of base.
  have ending : ∀ (left : Nat), left ≤ n → ∀ above, (above = run.base.kids.drop 1 ∨ above = reachedSteps (run.base.kids.drop 1)) →
      belowSteps above = reachedSteps (run.base.kids.drop 1) → ∀ evs h h' c0 out0, ActsTaken (R.setting src) st bs b c0 held out0 → Alike E h h' →
      (∀ v, out0 v → CoversUnder (R.setting src) (st.applyAll bs) c0 v →
        BaseSays (R.params src) (R.source src) f.readAct at1 above (st.applyAll bs) c0 v h) →
      K.Stands (withEnds (R.params src) (R.source src) f.readAct rd.names left run.step run.lo run.hi k h') (acc ++ evs)
        (st.applyAll bs) c0 →
      Evaluated K (fun k => withEnds (R.params src) (R.source src) f.readAct rd.names left run.step run.lo run.hi k h) k
        ((ls ++ us) ++ (form ++ []))
        (RunHeld name) Eq target (acc ++ evs)
        (st.applyAll bs) c0 out0 := by
    intro left small above of_ below_ evs h h' c0 out0 taken0 alike value0 stands0
    have stands0 : K.Stands (withEnds (R.params src) (R.source src) f.readAct rd.names left run.step run.lo run.hi k h)
        (acc ++ evs) (st.applyAll bs) c0 := by
      cases h with
      | ref => rw [alike.leaf rfl]; exact stands0
      | range => rw [alike.leaf rfl]; exact stands0
      | owned o =>
        cases h' with
        | ref => cases alike.whole rfl
        | range => cases alike.whole rfl
        | owned o' =>
          have same : withEnds (R.params src) (R.source src) f.readAct rd.names left run.step run.lo run.hi k (.owned o) =
              withEnds (R.params src) (R.source src) f.readAct rd.names left run.step run.lo run.hi k (.owned o') := by
            unfold withEnds
            refine congrArg _ (funext fun l => congrArg _ (funext fun u => ?_))
            exact withRun_owned _ _ _ _ _ _
          rw [same]
          exact stands0
    have edge1 := K.edge_after rootlessBs edge0 taken0
    have placed1 := placed.after taken0 rootlessBs
    obtain ⟨lower, upper⟩ := ends_atoms (fuel := left) given atoms small is borrowed mem origin
    refine formed_run given lower upper parts.lower parts.upper parts.forms.rootless
      (V := fun r k => k r) edge1 placed1 stands0 (fun z u c out row evs taken edge2 stands2 stand =>
        needs.cut above of_ below_ h c0 out0 z u c out row evs taken0 value0 ⟨_, _, stands0⟩ taken edge2 stands2 stand) ?_
    intro evs1 r c out taken1 range named edge2 stands2
    exact .here (x := r) (y := r) stands2 rfl (.nil _ _ _) rfl fun v holds covers =>
      ⟨range.imp fun _ => Exists.imp fun _ is_ => ⟨_, is_⟩, named v holds covers⟩
  obtain ⟨o, p, shape, found⟩ := borrowed_shape borrowed
  obtain ⟨last, ends, base_, holds⟩ := run_borrow_parts found
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.fn_
  obtain ⟨tree, top, listed⟩ := given.reads
  obtain ⟨mv, held_, back, _, _⟩ := reading_written prem.reads hf listed
  have seen := run_seen prem.reads hf held_ is borrowed (by rw [← back]; exact mem)
  have basePlace : run.base.prod = "place" := seen.1
  have baseTyped : WalkSource fn q written run.base := .inl (by rw [back]; exact seen.2.1)
  have baseOrigin := (origin_run origin borrowed).1 basePlace
  match fuel, le, stands with
  | 0, _, _ =>
    have walk : (withRunOf (R.params src) (R.source src) f.readAct rd.names 0 run : (Held → Row Q) → Row Q) =
        fun _ => .outside "a place nested deeper than its tokens" := by
      funext k
      rw [withRunOf]
    rw [walk]
    exact .outside (by decide +kernel)
  | 1, _, _ =>
    have walk : (withRunOf (R.params src) (R.source src) f.readAct rd.names 1 run : (Held → Row Q) → Row Q) =
        fun _ => .outside "a place nested deeper than its tokens" := by
      funext k
      rw [withRunOf, withPlace_zero]
    rw [walk]
    exact .outside (by decide +kernel)
  | fuel + 2, le, stands =>
    have base := parts.base
    cases fuel' with
    | zero =>
      unfold placeActs at base
      cases base
    | succ fuel' =>
    obtain ⟨x, r, steps, kids, scope, cases_⟩ := place_cases base
    have below : run.base.kids.drop 1 = steps := by rw [kids] <;> rfl
    have kidsP : p.kids.dropLast = .node "pbase" [.leaf x] :: steps := by
      rw [base_] at kids
      exact kids
    have simple : BaseActs rd name r steps bs at1 →
        Evaluated K (withRunOf (R.params src) (R.source src) f.readAct rd.names (fuel + 2) run) k
          (bs ++ ((ls ++ us) ++ (form ++ [])))
          (RunHeld name) Eq target acc st b held := by
      intro baseParts
      have borrows : runBorrow? (.node p.prod ((.node "pbase" [.leaf x] :: steps) ++ [run.step])) = some run := by
        have whole : p = .node p.prod ((.node "pbase" [.leaf x] :: steps) ++ [run.step]) := by
          have kidsAll : p.kids = (.node "pbase" [.leaf x] :: steps) ++ [run.step] := by
            rw [← kidsP]
            obtain ⟨ys, is_⟩ := List.getLast?_eq_some_iff.1 last
            rw [is_, List.dropLast_concat]
          cases p with
          | leaf t => cases kidsAll
          | node pr ks =>
            have kidsAll : ks = _ := kidsAll
            rw [kidsAll] <;> rfl
        rw [← whole]
        exact found
      have walk : (withRunOf (R.params src) (R.source src) f.readAct rd.names (fuel + 2) run : (Held → Row Q) → Row Q) =
          fun k => withBase (R.params src) (R.source src) f.readAct rd.names (Place.binding f.readAct r) fuel steps
            fun h => withEnds (R.params src) (R.source src) f.readAct rd.names (fuel + 1) run.step run.lo run.hi k h.1 :=
        funext fun k => withRunOf_base borrows baseParts.steps scope fuel k
      rw [walk] at stands ⊢
      obtain ⟨typed, _⟩ := walkedOn_steps given basePlace (.of_walked basePlace baseTyped baseOrigin) kids
      refine (base_taken given atoms (by omega) scope baseParts typed edge0 placed
        ((cuts basePlace (.of_walked basePlace baseTyped baseOrigin) parts.base needs.base edge0 placed).past r) stands).bind_late
        needs.apart (V := fun h k => withEnds (R.params src) (R.source src) f.readAct rd.names (fuel + 1) run.step run.lo
          run.hi k h.1) ?_
      intro evs h h' c0 out0 taken0 _ value0 alike stands0
      have same : belowSteps steps = reachedSteps (run.base.kids.drop 1) := by
        rw [below, reached_plain baseParts.steps.plain]
      exact ending (fuel + 1) (by omega) steps (.inl below.symm) same evs h.1 h'.1 c0 out0 taken0 alike.1 value0 stands0
    rcases cases_ with ⟨fl, gives, root, direct, _⟩ | ⟨t, s0, rest, as, is_, one, gives, acts_, _, through, _⟩ |
      ⟨above, step, rest, run1, as, made1, tail, is_, _, range, _, _, gives, _, _, through, _⟩
    · exact simple (.inl ⟨fl, gives, root, direct⟩)
    · exact simple (.inr ⟨t, s0, rest, as, _, is_, one, gives, acts_, through⟩)
    · have none_ : run.holder = none := by
        rw [holds, kidsP]
        refine ite_eq_right ?_
        show ¬ (steps.getLast?.any isReferentStep = true)
        rw [is_]
        have lastStep : ∀ l, (above ++ step :: rest).getLast? = some l → isReferentStep l = false := by
          intro l hl
          rw [List.getLast?_append] at hl
          cases rest with
          | nil =>
            have hl : some step = some l := hl
            cases hl
            cases no : isReferentStep step with
            | false => rfl
            | true =>
              unfold isReferentStep at no
              split at no
              · next t kid =>
                rw [kid] at range
                exact absurd range (by simp [hasNode, Tree.prod])
              · cases no
          | cons y ys =>
            have in_ : l ∈ y :: ys := by
              rw [List.getLast?_cons_cons] at hl
              cases last_ : (y :: ys).getLast? with
              | none => simp at last_
              | some l' =>
                rw [last_] at hl
                have hl : some l' = some l := hl
                cases hl
                exact List.mem_of_getLast? last_
            exact (steps_shapes gives l in_).not_referent
        cases last_ : (above ++ step :: rest).getLast? with
        | none => simp
        | some l =>
          rw [Option.any_some, lastStep l last_]
          decide
      have walk : (withRunOf (R.params src) (R.source src) f.readAct rd.names (fuel + 2) run : (Held → Row Q) → Row Q) =
          fun k => withPlace (R.params src) (R.source src) f.readAct rd.names (fuel + 1) run.base fun kp =>
            withEnds (R.params src) (R.source src) f.readAct rd.names (fuel + 1) run.step run.lo run.hi k kp.borrowed := by
        funext k
        rw [withRunOf, none_]
        rfl
      rw [walk] at stands ⊢
      refine (place_taken given atoms (by omega) basePlace (.of_walked basePlace baseTyped baseOrigin) parts.base edge0 placed cuts needs.base stands).bind_late
        needs.apart (V := fun kp k => withEnds (R.params src) (R.source src) f.readAct rd.names (fuel + 1) run.step run.lo
          run.hi k (KeyedPlace.borrowed kp)) ?_
      intro evs h h' c0 out0 taken0 _ value0 alike stands0
      subst alike
      have same : belowSteps rest = rest := by
        cases rest with
        | nil => rfl
        | cons y ys => exact ite_eq_right (by rw [(steps_shapes gives y List.mem_cons_self).not_referent]; decide)
      have whole : rest = reachedSteps (run.base.kids.drop 1) := by
        rw [below, is_, reached_ranged range (steps_shapes gives)]
      refine ending (fuel + 1) (by omega) rest (.inr whole) (same.trans whole) evs h.borrowed h.borrowed c0 out0 taken0
        (.refl _) (fun v holds covers => .inr ⟨h, rfl, ?_⟩) stands0
      have says := value0 v holds covers
      rw [same, whole]
      exact says

end Walk

end DescribeProof
end Kernel

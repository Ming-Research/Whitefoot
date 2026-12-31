module

public import Whitefoot.DescribeProof.Expressions.ExchangeCuts
public import Whitefoot.DescribeProof.Expressions.ExchangeStops
public import Whitefoot.DescribeProof.Expressions.Taken

/-!
# Locating one operand of an exchange [OP-11]

An operand is a direct borrow or a reference variable. The acts of either
name the place it refers to (`referredPlace?`), and the row goes on with the
reference (`referred_evaluated`). Where a variable holds no reference, its
read is still taken, since the row evaluates the other operand before it
stops.
-/

@[expose] public section


namespace Kernel.DescribeProof

open StateProof RootTypes

/-- What the acts say of an operand's value where it is a reference. -/
def Refers {σ : StateSetting} (q : PlaceAt) (later : List (Act σ)) : Says σ Held := fun st c v h =>
  ∀ p ks, h = .ref p ks →
    (c.store.placeExists p = true → q.InUse st later → q.Reads st c v ⟨p, ks⟩) ∧ q.Keys st v ks

section Bare

variable {σ : StateSetting} {Q : Type} {prm : RowParams} {source : Source} {act : ActId}

/-- The atom that is the name `x`. -/
def bareAtom (x : Tok) : Tree := .node "atom" [.node "place" [.node "pbase" [.leaf x]]]

/-- The place the reference named `x` leads to. -/
def bareReferent (x : Tok) : Tree :=
  .node "place" [.node "pbase" [.leaf x], .node "psuffix" [wordLeaf "^"]]

private theorem tree_kids (p : String) (ks : List Tree) : (Tree.node p ks).kids = ks := rfl

/-- What the walk of the referent does with the value of the variable. -/
def follow (k : KeyedPlace → Row Q) : Held → Row Q
  | .ref q ks => k { place := q, keys := ks }
  | .range _ _ _ => .outside "a range reference's referent read whole"
  | .owned _ => .outside "a referent step of a value that is no reference"

private theorem withPlace_bare {names : List (String × String)} {x : Tok} {r : String}
    (scope : List.lookup x.text names = some r) (k : KeyedPlace → Row Q) :
    withPlace prm source act names 3 (bareReferent x) k = .read (Place.binding act r) (follow k) := by
  unfold bareReferent
  simp only [withPlace, tree_kids, scope, withSteps, wordLeaf]
  refine congrArg (Row.read (Place.binding act r)) (funext fun h => ?_)
  cases h <;> rfl

private theorem placeActs_bare {rd : ActReads σ} {x : Tok} {r name : String} {fuel : Nat}
    {acts : List (Act σ)} {q : PlaceAt} (scope : List.lookup x.text rd.names = some r)
    (made : placeActs rd name fuel (bareReferent x) = some (acts, q)) :
    acts = [.read (name ++ " reference") r []] := by
  cases fuel with
  | zero => unfold placeActs at made; cases made
  | succ fuel =>
    cases fuel with
    | zero =>
      simp [placeActs, stepsActs, bareReferent, tree_kids, scope, isReferentStep, wordLeaf, hasNode, Tree.prod] at made
    | succ fuel =>
      simp [placeActs, stepsActs, bareReferent, tree_kids, scope, isReferentStep, wordLeaf, hasNode, Tree.prod] at made
      exact made.1.symm

private theorem scope_of_placeActs {rd : ActReads σ} {x : Tok} {name : String} {fuel : Nat}
    {made : List (Act σ) × PlaceAt} (gives : placeActs rd name fuel (bareReferent x) = some made) :
    ∃ r, List.lookup x.text rd.names = some r := by
  cases fuel with
  | zero => unfold placeActs at gives; cases gives
  | succ fuel =>
    cases scope : List.lookup x.text rd.names with
    | some r => exact ⟨r, rfl⟩
    | none => simp [placeActs, bareReferent, tree_kids, scope] at gives

end Bare

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn}
  {rd : ActReads (R.setting src)} {q : SPos} {written : Tree → Tree}

/-- The variable is read whole, whatever it holds. -/
private theorem bare_evaluated {Q : Type} {E : Prop} {K : Walking (R.setting src) Q f.readAct E}
    (given : OperandPremises env start received m prior s f K fn rd q written) {x : Tok} {r name : String}
    (scope : List.lookup x.text rd.names = some r) {fuel : Nat} {later : List (Act (R.setting src))}
    {st : State (R.setting src)} {b : ArrivalAt (R.setting src)} {held : SValuation → Prop}
    {acc : List RowEvent} {k : Held → Row Q}
    (edge : K.Edge ([.read name r []] ++ later) st b held) (placed : NamesPlaced rd.names f.readAct st b held)
    (row : K.Stands (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 3) (bareAtom x) k) acc st b) :
    Evaluated K (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 3) (bareAtom x)) k
      [.read name r []] (fun _ _ _ _ => True) (Alike E) [] acc st b held := by
  obtain ⟨_, _, h⟩ := given.premises
  obtain ⟨_, _, listed⟩ := given.reads
  have along := given.edge edge
  obtain ⟨wf, formed⟩ := along.next.formed h.accepts h.reads h.laws
  have own := (along.named h.accepts h.reads h.laws given.fn_ listed scope).1
  let quiet : ActReads (R.setting src) := { rd with exprTy := fun _ => none, measure := fun _ => none }
  have scope' : List.lookup x.text quiet.names = some r := scope
  have gives : atomActs quiet name 2 (bareAtom x) = some ([.read name r []], name) := by
    have form : atomActs quiet name 2 (bareAtom x) = (do
        let (as, q) ← placeActs quiet name 1 (.node "place" [.node "pbase" [.leaf x]])
        return (as ++ [← q.reading name], name)) := by
      have kids : (bareAtom x).kids = [.node "place" [.node "pbase" [.leaf x]]] := rfl
      rw [atomActs, kids]
      split
      · grind
      · grind
      · grind
      · grind
      · rename_i p same
        simp only [List.cons.injEq, and_true] at same
        subst same
        rfl
      · grind
    rw [form, placeActs_name scope']
    rfl
  have walk := name_evaluated (K := K) (rd := quiet) (fuel := fuel) (fuel' := 0) (k := k) (n := bareAtom x)
    (prm := R.params src) (source := R.source src) h.laws wf rfl scope' rfl rfl gives formed
    (fun _ is => nomatch is) own (fun v hv covers => placed v hv covers x.text r scope) row
  cases walk with
  | stops why ends undefined => exact .stops why ends undefined
  | gives events y z c out ends taken left _ alike stands =>
    exact .gives events y z c out ends taken left (fun _ _ _ => trivial) alike stands

/-- A step translated as an ordinary offset was not a key-set selection. -/
private theorem ordinary_steps {σ : StateSetting} {rd : ActReads σ} {name : String}
    {s : Tree} {o c : Tok} {a : List Tree}
    (kids : s.kids = [.leaf o, .node "atom" a, .leaf c]) (key : rd.key s = some .set) :
    ∀ (fuel j : Nat) (steps : List Tree) (as : List (Act σ)) (path : SPath),
      stepsActs rd name fuel j steps = some (as, path) → s ∉ steps
  | 0, _, _, _, _, h => by unfold stepsActs at h; cases h
  | _ + 1, _, [], _, _, _ => by simp
  | fuel + 1, j, t :: rest, _, _, h => by
    unfold stepsActs at h
    split at h
    · split at h
      · split at h
        · cases h
        · next noKey =>
          split at h
          · next xs i ys path _ tail =>
            intro mem
            rcases List.mem_cons.mp mem with eq | later
            · subst t
              rw [key] at noKey
              cases noKey
            · exact ordinary_steps kids key fuel (j + 1) rest ys path tail later
          · cases h
      · split at h
        · cases h
        · cases h
        · next st notIndex wild =>
          obtain ⟨⟨ys, path⟩, tail, _⟩ := Option.map_eq_some_iff.1 h
          intro mem
          rcases List.mem_cons.mp mem with eq | later
          · subst t
            unfold wildStep at wild
            rw [kids] at wild
            dsimp only at wild
            split at wild
            · cases wild
              exact notIndex _ rfl
            · cases wild
          · exact ordinary_steps kids key fuel (j + 1) rest ys path tail later
    · cases h

/-- A located operand cannot end at the selection of a whole set of
entries. In the range case the last offset is after the range step. -/
private theorem ordinary_operand {σ : StateSetting} {rd : ActReads σ} {name : String} {fuel : Nat}
    {p : Tree} {acts : List (Act σ)} {z : PlaceAt} (made : placeActs rd name fuel p = some (acts, z)) :
    entriesBorrow? rd.key p = none := by
  cases picked : entriesBorrow? rd.key p with
  | none => rfl
  | some pair =>
  exfalso
  obtain ⟨s, o, a, c, last, kids, key⟩ := entriesBorrow?_last picked
  cases fuel with
  | zero => unfold placeActs at made; cases made
  | succ fuel =>
  unfold placeActs at made
  split at made
  · next x steps hk =>
    rw [hk] at last
    obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
    dsimp only at made
    split at made
    · next sub rest hd =>
      obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
      obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
      obtain ⟨⟨bs, path⟩, tail, _⟩ := Option.bind_eq_some_iff.1 made
      obtain ⟨cut, ranged⟩ := cut_first _ _ hd
      rw [cut] at last
      cases rest with
      | nil =>
        rw [← List.cons_append, List.getLast?_concat] at last
        have eq : sub = s := Option.some.inj last
        subst sub
        rw [kids] at ranged
        cases ranged
      | cons t ts =>
        rw [last_after] at last
        exact ordinary_steps kids key _ _ _ _ _ tail (List.mem_of_getLast? last)
    · cases steps with
      | nil =>
        have eq : Tree.node "pbase" [.leaf x] = s := Option.some.inj last
        rw [← eq] at kids
        cases kids
      | cons t rest =>
        dsimp only at made
        split at made
        · next ref =>
          obtain ⟨⟨bs, path⟩, tail, _⟩ := Option.map_eq_some_iff.1 made
          cases rest with
          | nil =>
            have eq : t = s := Option.some.inj last
            subst t
            unfold isReferentStep at ref
            rw [kids] at ref
            cases ref
          | cons u us =>
            have fin : (u :: us).getLast? = some s := by simpa using last
            exact ordinary_steps kids key _ _ _ _ _ tail (List.mem_of_getLast? fin)
        · obtain ⟨⟨bs, path⟩, tail, _⟩ := Option.map_eq_some_iff.1 made
          have fin : (t :: rest).getLast? = some s := by simpa using last
          exact ordinary_steps kids key _ _ _ _ _ tail (List.mem_of_getLast? fin)
  · cases made

/-- Either form of an operand is taken, and its value refers to the place
the acts name. -/
theorem referred_evaluated (places : PlacesStep) (forms : ReferencesForm) (entries : EntriesForm)
    (selections : SelectionForm)
    {h : DescribePremises w permits src env start received} {free : RaceFreeRuns (R.started src start received) env}
    {reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m}
    {ready : Ready m s f} {found : m.strand? s = some strand} {plain : strand.reach.redirect = []}
    {writes : WritesTake R src env start m prior}
    (given : OperandPremises env start received m prior s f
      (cutting (rowWalking (h.runsAt free reach) (h.tries free) ready found plain writes False)) fn rd q written)
    {a p : Tree} (atom : a.prod = "atom") (typed : (q, written (atomExpr a)) ∈ typedExprs fn)
    (origin : RowOrigin R src f fn rd q written a)
    (refers : referredPlace? a = some p)
    (ordinary : runBorrow? p = none ∧ ∀ o, a = .node "atom" [.node "borrow_expr" [o, p]] →
      measured? (R.params src) (R.source src) p = none)
    {fuel fuel' : Nat} {name : String} {acts : List (Act (R.setting src))} {z : PlaceAt}
    (made : placeActs rd name fuel' p = some (acts, z)) {later : List (Act (R.setting src))}
    {st : State (R.setting src)} {b : ArrivalAt (R.setting src)} {held : SValuation → Prop}
    {acc : List RowEvent} {k : Held → Row SourcePt} (edge : EdgeOf R src m prior s f (acts ++ later) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    (row : (cutting (rowWalking (h.runsAt free reach) (h.tries free) ready found plain writes False)).Stands
      (withAtom (R.params src) (R.source src) f.readAct rd.names fuel a k) acc st b) :
    Evaluated (cutting (rowWalking (h.runsAt free reach) (h.tries free) ready found plain writes False))
      (withAtom (R.params src) (R.source src) f.readAct rd.names fuel a) k acts (Refers z later) (Alike False)
      z.paths acc st b held := by
  let K := cutting (rowWalking (h.runsAt free reach) (h.tries free) ready found plain writes False)
  obtain ⟨_, _, listed⟩ := given.reads
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.fn_
  obtain ⟨mv, held_, back, _, _⟩ := reading_written h.reads hf listed
  obtain ⟨ks, rfl⟩ := node_of atom (by decide)
  cases fuel with
  | zero =>
    have walk : (withAtom (R.params src) (R.source src) f.readAct rd.names 0 (.node "atom" ks) :
        (Held → Row SourcePt) → Row SourcePt) = fun _ => .outside "an atom nested deeper than its tokens" := by
      funext k
      rw [withAtom]
    rw [walk]
    exact .outside (by decide +kernel)
  | succ fuel =>
  unfold referredPlace? at refers
  split at refers
  · next o t shape =>
    have shape : ks = [.node "borrow_expr" [o, t]] := shape
    subst ks
    cases refers
    have mem := typed
    rw [back] at mem
    obtain ⟨isPlace, direct⟩ := borrow_back h.reads hf held_ mem
    obtain ⟨_, typedPlace⟩ := direct ordinary.1
    rw [← back] at typedPlace
    have one : entriesBorrow? ((R.params src).key (R.source src)) p = none := by
      rw [← reading_key listed]
      exact ordinary_operand made
    have measure : ∀ e, measured? (R.params src) (R.source src) p ≠ some (e, .entries) := by
      intro e is
      rw [ordinary.2 o rfl] at is
      cases is
    have walk : (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 1)
        (.node "atom" [.node "borrow_expr" [o, p]]) : (Held → Row SourcePt) → Row SourcePt) =
        fun k => withPlace (R.params src) (R.source src) f.readAct rd.names fuel p fun y => k y.borrowed :=
      funext fun k => withAtom_borrow (n := .node "atom" [.node "borrow_expr" [o, p]]) rfl ordinary.1 one measure k
    rw [walk] at row ⊢
    have fromRow : RowOrigin R src f fn rd q written p :=
      (origin.kid (u := .node "borrow_expr" [o, p]) List.mem_cons_self).kid (List.mem_cons_of_mem _ List.mem_cons_self)
    have first := (operands_taken places forms entries selections given fuel).1.places fuel (Nat.le_refl _) p isPlace (.inl typedPlace) fromRow
      fuel' name acts z made later st b held acc _ edge placed row
    exact Evaluated.map (g := KeyedPlace.borrowed) (g' := KeyedPlace.borrowed) first
      (fun st c v place says p' ks' eq => by cases eq; exact says)
      (fun x y eq => by cases eq; exact .refl _)
  · next base shape =>
    have shape : ks = [.node "place" [base]] := shape
    subst ks
    cases refers
    obtain ⟨x, rfl⟩ : ∃ x, base = .node "pbase" [.leaf x] := by
      cases fuel' with
      | zero => unfold placeActs at made; cases made
      | succ fuel' =>
        unfold placeActs at made
        split at made
        · next x steps kids => exact ⟨x, (List.cons.inj kids).1⟩
        · cases made
    obtain ⟨r, scope⟩ := scope_of_placeActs (x := x) made
    obtain rfl := placeActs_bare (x := x) scope made
    cases fuel with
    | zero =>
      have walk : (withAtom (R.params src) (R.source src) f.readAct rd.names (0 + 1) (bareAtom x) :
          (Held → Row SourcePt) → Row SourcePt) = fun _ => .outside "a place nested deeper than its tokens" := by
        funext k
        rw [withAtom_place rfl rfl, withPlace]
      show Evaluated _ (withAtom (R.params src) (R.source src) f.readAct rd.names (0 + 1) (bareAtom x)) _ _ _ _ _ _ _ _ _
      rw [walk]
      exact .outside (by decide +kernel)
    | succ fuel =>
    cases fuel with
    | zero =>
      have walk : (withAtom (R.params src) (R.source src) f.readAct rd.names (0 + 1 + 1) (bareAtom x) :
          (Held → Row SourcePt) → Row SourcePt) = fun _ => .outside "a place nested deeper than its tokens" := by
        funext k
        rw [withAtom_place rfl rfl]
        simp only [withPlace, tree_kids, scope, withSteps]
      show Evaluated _ (withAtom (R.params src) (R.source src) f.readAct rd.names (0 + 1 + 1) (bareAtom x))
        _ _ _ _ _ _ _ _ _
      rw [walk]
      exact .outside (by decide +kernel)
    | succ fuel =>
    have walk : (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 3) (bareAtom x) :
        (Held → Row SourcePt) → Row SourcePt) = fun k => .read (Place.binding f.readAct r) k := by
      funext k
      rw [withAtom_place rfl rfl, withPlace_name scope]
    have whole := bare_evaluated (K := K) given scope (fuel := fuel) (k := k) edge placed row
    change K.Stands (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 3) (bareAtom x) k) acc st b at row
    show Evaluated K (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 3) (bareAtom x)) k _ _ _ _ _ _ _ _
    rw [walk] at whole row ⊢
    rcases K.read row with ⟨why, owner, stop⟩ | ⟨evs, y, y', _, _, ends, _, _, _, _⟩
    · exact .stops why stop fun operation => absurd operation owner
    have same : ∀ {α : Type} {W : (α → Row SourcePt) → Row SourcePt} {e e' : WalkEnd α},
        K.Ends b.store W e → K.Ends b.store W e' → e = e' := by
      intro α W e e' one two
      have one : Walks strand.reach b.store W e := one
      have two : Walks strand.reach b.store W e' := two
      exact Walks.unique one two
    by_cases ref : ∃ p ks, y = .ref p ks
    · obtain ⟨p, ks, rfl⟩ := ref
      have cut : K.Stands (withPlace (R.params src) (R.source src) f.readAct rd.names 3 (bareReferent x)
          fun y => k y.borrowed) acc st b := by
        refine cutting_stands row ?_
        rw [withPlace_bare scope]
        refine .read fun h => ?_
        cases h with
        | ref => exact .same _
        | owned _ => exact .outside _ _ (by decide)
        | range => exact .outside _ _ (by decide)
      have fromRow : RowOrigin R src f fn rd q written (bareReferent x) := by
        apply RowOrigin.node (by decide)
        intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl
        · exact RowOrigin.wrap RowOrigin.leaf (by decide)
        · intro step desc is
          rcases desc.node_inv with rfl | ⟨word, hw, below⟩
          · left
            rw [back]
            exact written_words fun a ha => ⟨_, List.mem_singleton.mp ha⟩
          · have eq := List.mem_singleton.mp hw
            subst word
            rw [below.leaf_inv] at is
            simp [Tree.prod] at is
      have first := (operands_taken places forms entries selections given 3).1.places 3 (Nat.le_refl _) (bareReferent x) rfl (.inr (.inl rfl)) fromRow
        fuel' name _ z made later st b held acc _ edge placed cut
      have there : K.Ends b.store
          (withPlace (R.params src) (R.source src) f.readAct rd.names 3 (bareReferent x) :
            (KeyedPlace → Row SourcePt) → Row SourcePt)
          (.gives b.store evs { place := p, keys := ks }) := by
        have form : (withPlace (R.params src) (R.source src) f.readAct rd.names 3 (bareReferent x) :
            (KeyedPlace → Row SourcePt) → Row SourcePt) = fun k => .read (Place.binding f.readAct r) (follow k) :=
          funext fun k => withPlace_bare scope k
        rw [form]
        intro k acc
        exact ends (follow k) acc
      cases first with
      | stops why stop _ => cases same there stop
      | gives events u u' c out ends' taken left value alike stands =>
        obtain ⟨store, rfl, rfl⟩ := WalkEnd.gives.inj (same there ends')
        cases alike
        refine .gives evs (.ref p ks) (.ref p ks) c out ?_ taken left ?_ (.refl _) stands
        · rw [← store]
          exact ends
        · intro v hv covers p' ks' eq
          cases eq
          exact value v hv covers
    · cases whole with
      | stops why stop _ => cases same ends stop
      | gives events u u' c out ends' taken left _ alike stands =>
        obtain ⟨_, _, rfl⟩ := WalkEnd.gives.inj (same ends ends')
        exact .gives events y u' c out ends' taken left (fun _ _ _ p ks eq => absurd ⟨p, ks, eq⟩ ref) alike stands
  · cases refers

end Kernel.DescribeProof

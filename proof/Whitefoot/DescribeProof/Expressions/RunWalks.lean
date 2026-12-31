module

public import Whitefoot.DescribeProof.Expressions.StepWalks

/-!
# The walk of a run's endpoints and of its elements (part L8, #2200)

A range step evaluates its endpoints, the lower one first, and then forms a run of what
its base is (`ends_taken`, `run_evaluated`); a subscript of the run evaluates its offset
and goes on from the element (`element_taken`). Three of the reasons they stop for are an
operation's: endpoints that are reversed, one past the parent run, and an offset past the
elements. Whoever uses these lemmas shows what the acts say there. The last is
said of the whole walk, whose offset's acts come before the stop
(`Evaluated.bind_either`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs

section Generic

variable {σ : StateSetting} {Q : Type} {act : ActId} {E : Prop} {K : Walking σ Q act E} {α β : Type} {st : State σ}
  {a : ArrivalAt σ} {held : SValuation → Prop} {acc : List RowEvent} {like' : β → β → Prop} {target' : List ActPath}

/-- A walk after a walk, where the second may stop for what the acts of the first are part
of. -/
theorem Evaluated.bind_either {W : (α → Row Q) → Row Q} {V : α → (β → Row Q) → Row Q} {j : α → Row Q} {k : β → Row Q}
    {xs ys : List (Act σ)} {says : Says σ α} {says' : Says σ β} {like : α → α → Prop}
    (first : Evaluated K W j xs says like [] acc st a held)
    (second : ∀ events x y b out, ActsTaken σ st xs a b held out → K.Left acc events st a (st.applyAll xs) b →
      (∀ v, out v → CoversUnder σ (st.applyAll xs) b v → says (st.applyAll xs) b v x) → like x y →
      K.Stands (j y) (acc ++ events) (st.applyAll xs) b →
      (∃ why, K.Ends b.store (V x) (.stops why) ∧
        WalkTaken (α := β) st (xs ++ ys) a held (fun _ _ => True) (fun _ _ _ => True) target' (.stops why)) ∨
      Evaluated K (V x) k ys says' like' target' (acc ++ events) (st.applyAll xs) b out) :
    Evaluated K (fun k => W fun x => V x k) k (xs ++ ys) says' like' target' acc st a held := by
  cases first with
  | stops why walk undefined => exact .stops why (K.bind_stops walk) (undefined.stops_append ys _ _ _)
  | gives events x y b out walk taken left value alike row =>
    rcases second events x y b out taken left value alike row with ⟨why, ends, undefined⟩ | next
    · exact .stops why (K.bind (V := V) (e := .stops why) walk ends) undefined
    · cases next with
      | gives more x' y' c last walk' taken' left' value' alike' row' =>
        refine .gives (events ++ more) x' y' c last (K.bind (V := V) (e := .gives c.store more x') walk walk')
          (taken.append taken') ?_ ?_ alike' ?_
        · rw [State.applyAll_append]
          exact K.left_after left left'
        · rw [State.applyAll_append]
          exact value'
        · rw [State.applyAll_append, ← List.append_assoc]
          exact row'
      | stops why walk' undefined =>
        refine .stops why (K.bind (V := V) (e := .stops why) walk walk') ?_
        exact WalkTaken.after (e := .stops why) events taken undefined

/-! ## The run its endpoints select -/

/-- The run a row forms of `base` from the endpoints `z` and `u`: of a reference to a
place, the slots its subscript cell gives by the words of the store; of a run, a part of
its elements. The key sets are the base's. -/
def RunMade (sub? : Option Subscript) (s : Store) (z u : Int) : Held → Held → Prop
  | .range b es keys, run =>
    u.toNat ≤ es.length ∧ run = .range (b.advance z.toNat) ((es.drop z.toNat).take (u.toNat - z.toNat)) keys
  | .ref q keys, run => ∃ sub, ∃ h c : Int, sub? = some sub ∧
      (sub.reads = true → s.get? ⟨q.root, q.path ++ [Layout.head]⟩ = some (.owned (.int 64 false h)) ∧
        s.get? ⟨q.root, q.path ++ [Layout.cap]⟩ = some (.owned (.int 64 false c))) ∧
      (sub.reads = false → h = 0 ∧ c = 0) ∧
      run = .range (q.run.advance z.toNat) (slotPlaces sub q h.toNat c.toNat (offsets z.toNat u.toNat)) keys
  | .owned _, _ => False

/-- The run is one, with the base's key sets. -/
theorem RunMade.range {sub? : Option Subscript} {s : Store} {z u : Int} {base run : Held}
    (made : RunMade sub? s z u base run) : ∃ b es, run = .range b es base.selectors := by
  cases base with
  | owned => cases made
  | ref q keys =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := made
    exact ⟨_, _, rfl⟩
  | range b es keys =>
    obtain ⟨_, rfl⟩ := made
    exact ⟨_, _, rfl⟩

variable {V : Held → (β → Row Q) → Row Q} {k : β → Row Q} {acts : List (Act σ)} {says' : Says σ β}

/-- The row forms a run of what `base` is, or stops, for an operation's reason where the
endpoints are reversed (`low`) or go past the parent run (`past`). -/
theorem run_evaluated {sub? : Option Subscript} {base l h l' h' : Held}
    (row : K.Stands (withRun sub? base l' h' fun run => V run k) acc st a) (lower : Alike E l l') (upper : Alike E h h')
    (low : ∀ z u, l = .owned (.int 64 false z) → h = .owned (.int 64 false u) → u.toNat < z.toNat →
      WalkTaken (α := β) st acts a held (fun _ _ => True) (fun _ _ _ => True) target'
        (.stops "a run whose lower endpoint is past its upper one"))
    (past : ∀ z u b es keys, l = .owned (.int 64 false z) → h = .owned (.int 64 false u) → z.toNat ≤ u.toNat →
      base = .range b es keys → es.length < u.toNat →
      WalkTaken (α := β) st acts a held (fun _ _ => True) (fun _ _ _ => True) target'
        (.stops "a run past the elements of the run it is taken of"))
    (next : ∀ z u run evs, l = .owned (.int 64 false z) → h = .owned (.int 64 false u) → z.toNat ≤ u.toNat →
      RunMade sub? a.store z u base run → K.Stands (V run k) (acc ++ evs) st a →
      Evaluated K (V run) k acts says' like' target' (acc ++ evs) st a held) :
    Evaluated K (fun k => withRun sub? base l h fun run => V run k) k acts says' like' target' acc st a held := by
  by_cases words : ∃ z u, l = .owned (.int 64 false z) ∧ h = .owned (.int 64 false u)
  case neg =>
    have out : (fun k => withRun sub? base l h fun run => V run k) = fun _ => .outside "a run endpoint that is no u64" := by
      funext k
      unfold withRun
      split
      · exact absurd ⟨_, _, rfl, rfl⟩ words
      · rfl
    rw [out]
    exact .outside (by decide +kernel)
  obtain ⟨z, u, rfl, rfl⟩ := words
  cases lower.leaf rfl
  cases upper.leaf rfl
  by_cases reversed : u.toNat < z.toNat
  · have out : (fun k => withRun sub? base (.owned (.int 64 false z)) (.owned (.int 64 false u)) fun run => V run k) =
        fun _ => .outside "a run whose lower endpoint is past its upper one" := by
      funext k
      exact ite_eq_left reversed
    rw [out]
    exact .stops _ (K.outside _ _) (low z u rfl rfl reversed)
  have ordered : z.toNat ≤ u.toNat := Nat.le_of_not_lt reversed
  cases base with
  | owned w =>
    have out : (fun k => withRun sub? (.owned w) (.owned (.int 64 false z)) (.owned (.int 64 false u)) fun run => V run k) =
        fun _ => .outside "a referent step of a value that is no reference" := by
      funext k
      exact ite_eq_right reversed
    rw [out]
    exact .outside (by decide +kernel)
  | range b es keys =>
    by_cases over : es.length < u.toNat
    · have out : (fun k => withRun sub? (.range b es keys) (.owned (.int 64 false z)) (.owned (.int 64 false u))
          fun run => V run k) = fun _ => .outside "a run past the elements of the run it is taken of" := by
        funext k
        exact (ite_eq_right reversed).trans (ite_eq_left over)
      rw [out]
      exact .stops _ (K.outside _ _) (past z u b es keys rfl rfl ordered rfl over)
    · have walk : (fun k => withRun sub? (.range b es keys) (.owned (.int 64 false z)) (.owned (.int 64 false u))
          fun run => V run k) = V (.range (b.advance z.toNat) ((es.drop z.toNat).take (u.toNat - z.toNat)) keys) := by
        funext k
        exact (ite_eq_right reversed).trans (ite_eq_right over)
      rw [congrFun walk k] at row
      rw [walk]
      have here := next z u _ [] rfl rfl ordered ⟨Nat.le_of_not_lt over, rfl⟩ (by rw [List.append_nil]; exact row)
      rwa [List.append_nil] at here
  | ref q keys =>
    cases sub? with
    | none =>
      have out : (fun k => withRun none (.ref q keys) (.owned (.int 64 false z)) (.owned (.int 64 false u))
          fun run => V run k) = fun _ => .outside "a run of a base with no subscript" := by
        funext k
        exact ite_eq_right reversed
      rw [out]
      exact .outside (by decide +kernel)
    | some sub =>
      let made : Int → Int → Held := fun h c =>
        .range (q.run.advance z.toNat) (slotPlaces sub q h.toNat c.toNat (offsets z.toNat u.toNat)) keys
      cases reads : sub.reads with
      | false =>
        have walk : (fun k => withRun (some sub) (.ref q keys) (.owned (.int 64 false z)) (.owned (.int 64 false u))
            fun run => V run k) = V (made 0 0) := by
          funext k
          exact (ite_eq_right reversed).trans (ite_eq_right (by rw [reads]; decide))
        rw [congrFun walk k] at row
        rw [walk]
        have here := next z u (made 0 0) [] rfl rfl ordered
          ⟨sub, 0, 0, rfl, fun is => (by rw [reads] at is; cases is), fun _ => ⟨rfl, rfl⟩, rfl⟩
          (by rw [List.append_nil]; exact row)
        rwa [List.append_nil] at here
      | true =>
        let last : Int → Held → (β → Row Q) → Row Q := fun h w k =>
          match w with
          | .owned (.int 64 false c) => V (made h c) k
          | _ => .outside "a capacity that is no u64"
        let first : Held → (β → Row Q) → Row Q := fun w k =>
          match w with
          | .owned (.int 64 false h) => .read ⟨q.root, q.path ++ [Layout.cap]⟩ fun w => last h w k
          | _ => .outside "a head that is no u64"
        have walk : (fun k => withRun (some sub) (.ref q keys) (.owned (.int 64 false z)) (.owned (.int 64 false u))
            fun run => V run k) = fun k => .read ⟨q.root, q.path ++ [Layout.head]⟩ fun w => first w k := by
          funext k
          exact (ite_eq_right reversed).trans (ite_eq_left reads)
        rw [congrFun walk k] at row
        rw [walk]
        refine .peek (V := first) row fun evs x y head alike stands => ?_
        by_cases word : ∃ h, x = .owned (.int 64 false h)
        · obtain ⟨h, rfl⟩ := word
          cases alike.leaf rfl
          refine .peek (V := last h) stands fun more x y cap alike stands => ?_
          by_cases word : ∃ c, x = .owned (.int 64 false c)
          · obtain ⟨c, rfl⟩ := word
            cases alike.leaf rfl
            rw [List.append_assoc] at stands ⊢
            exact next z u (made h c) (evs ++ more) rfl rfl ordered
              ⟨sub, h, c, rfl, fun _ => ⟨head, cap⟩, fun is => (by rw [reads] at is; cases is), rfl⟩ stands
          · have out : last h x = fun _ => .outside "a capacity that is no u64" := by
              funext k
              dsimp only [last]
              split
              · exact absurd ⟨_, rfl⟩ word
              · rfl
            rw [out]
            exact .outside (by decide +kernel)
        · have out : first x = fun _ => .outside "a head that is no u64" := by
            funext k
            dsimp only [first]
            split
            · exact absurd ⟨_, rfl⟩ word
            · rfl
          rw [out]
          exact .outside (by decide +kernel)

end Generic

/-! ## An element of the run -/

section Shapes

variable {Q : Type} {prm : RowParams} {source : Source} {act : ActId} {names : List (String × String)} {fuel : Nat}
  {s : Tree} {rest : List Tree}

/-- The row goes on from the value of an offset into the run. -/
def afterElement (prm : RowParams) (source : Source) (act : ActId) (names : List (String × String)) (fuel : Nat)
    (run : Held) (rest : List Tree) (h : Held) (k : KeyedPlace → Row Q) : Row Q :=
  match h with
  | .owned (.int 64 false n) =>
    match derefStep run (.index n.toNat) with
    | some (.inl q) => withSteps prm source act names fuel { place := q, keys := run.selectors } rest k
    | _ => .outside "a subscript past the elements of a range reference"
  | _ => .outside "a subscript offset that is no u64"

theorem withElement_offset {o : Tok} {ak more : List Tree} (kids : s.kids = .leaf o :: .node "atom" ak :: more)
    (plain : hasNode more "range_tail" = false) (run : Held) (k : KeyedPlace → Row Q) :
    withElement prm source act names (fuel + 1) run (s :: rest) k =
      withAtom prm source act names fuel (.node "atom" ak) fun h =>
        afterElement prm source act names fuel run rest h k := by
  rw [withElement, kids]
  dsimp only
  rw [ite_eq_right (by simp [Tree.prod]), ite_eq_right (by rw [plain]; decide)] <;> rfl

/-- The row takes no other step of a run. -/
theorem withElement_other {step : SStep} (wild : wildStep s = some step) (plain : ∀ i, step ≠ .index i) (run : Held)
    (k : KeyedPlace → Row Q) : withElement prm source act names (fuel + 1) run (s :: rest) k =
      .outside "a range reference's referent read by a step other than a subscript" := by
  rcases wild_shape wild plain with ⟨o, f, kids, _⟩ | ⟨o, v, o', f, kids, _⟩
  all_goals
    rw [withElement, kids]
    dsimp only
    rw [ite_eq_left (by simp [Tree.prod])]

end Shapes

section Walk

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

/-- An atom that borrows no place is evaluated. -/
theorem plain_atom_evaluated {fuel : Nat} {a : Tree} (atom : AtomTaken K rd fuel a)
    (plain : borrowedOutright (atomExpr a) = none) {fuel' name acts x} (gives : atomActs rd name fuel' a = some (acts, x))
    {later st b held acc k} (edge : K.Edge (acts ++ later) st b held) (placed : NamesPlaced rd.names f.readAct st b held)
    (stands : K.Stands (withAtom (R.params src) (R.source src) f.readAct rd.names fuel a k) acc st b) :
    Evaluated K (withAtom (R.params src) (R.source src) f.readAct rd.names fuel a) k acts
      (fun st _ v h => StandsFor rd st (atomExpr a) x v h) (Alike E) [] acc st b held :=
  (atom fuel' name acts x gives later st b held acc k edge placed stands).resolve_left fun nothing => nothing.1 plain

/-- Two atoms one after the other, as a range step has its endpoints. Both names stand
for the values found in the state after both. -/
theorem ends_taken (given : OperandPremises env start received m prior s f K fn rd q written) {fuel : Nat} {lo hi : Tree}
    (loTaken : AtomTaken K rd fuel lo) (loPlain : borrowedOutright (atomExpr lo) = none)
    (hiTaken : AtomTaken K rd fuel hi) (hiPlain : borrowedOutright (atomExpr hi) = none)
    {nlo nhi : String} {fl fu : Nat} {ls us : List (Act (R.setting src))} {i j : String}
    (one : atomActs rd nlo fl lo = some (ls, i)) (two : atomActs rd nhi fu hi = some (us, j))
    {β : Type} {V : Held → Held → (β → Row Q) → Row Q} {k : β → Row Q} {ys later : List (Act (R.setting src))}
    {says : Says (R.setting src) β} {like : β → β → Prop} {target : List ActPath} {st b held acc}
    (edge : K.Edge (ls ++ (us ++ (ys ++ later))) st b held) (placed : NamesPlaced rd.names f.readAct st b held)
    (stands : K.Stands (withAtom (R.params src) (R.source src) f.readAct rd.names fuel lo fun l =>
      withAtom (R.params src) (R.source src) f.readAct rd.names fuel hi fun h => V l h k) acc st b)
    (next : ∀ evs l h l' h' c out, ActsTaken (R.setting src) st (ls ++ us) b c held out → Alike E l l' → Alike E h h' →
      (∀ v, out v → CoversUnder (R.setting src) (st.applyAll (ls ++ us)) c v →
        StandsFor rd (st.applyAll (ls ++ us)) (atomExpr lo) i v l ∧
          StandsFor rd (st.applyAll (ls ++ us)) (atomExpr hi) j v h) →
      K.Edge (ys ++ later) (st.applyAll (ls ++ us)) c out →
      K.Stands (V l' h' k) (acc ++ evs) (st.applyAll (ls ++ us)) c →
      Evaluated K (V l h) k ys says like target (acc ++ evs) (st.applyAll (ls ++ us)) c out) :
    Evaluated K (fun k => withAtom (R.params src) (R.source src) f.readAct rd.names fuel lo fun l =>
      withAtom (R.params src) (R.source src) f.readAct rd.names fuel hi fun h => V l h k) k ((ls ++ us) ++ ys) says like
        target acc st b held := by
  obtain ⟨w, permits, h⟩ := given.premises
  have rootless := Formed.atom_rootless one
  have rootless' := Formed.atom_rootless two
  rw [List.append_assoc]
  refine (plain_atom_evaluated loTaken loPlain one edge placed stands).bind
    (V := fun l k => withAtom (R.params src) (R.source src) f.readAct rd.names fuel hi fun h => V l h k) ?_
  intro e1 l l' b1 out1 taken1 _ value1 alike1 stands1
  have edge1 := K.edge_after rootless edge taken1
  refine (plain_atom_evaluated hiTaken hiPlain two edge1 (placed.after taken1 rootless) stands1).bind
    (V := fun h k => V l h k) ?_
  intro e2 x x' c out taken2 _ value2 alike2 stands2
  have edge2 := K.edge_after rootless' edge1 taken2
  obtain ⟨wf, formed⟩ := (given.edge edge1).next.formed h.accepts h.reads h.laws
  have kept : ∀ v, out v → CoversUnder (R.setting src) ((st.applyAll ls).applyAll us) c v →
      StandsFor rd ((st.applyAll ls).applyAll us) (atomExpr lo) i v l := by
    intro v holds covers
    obtain ⟨⟨u, before, covered⟩, _⟩ := acts_back taken2 ⟨v, holds, covers⟩
    exact ⟨rootless_kept h.laws taken2 wf formed rootless' (fun v o c => (value1 v o c).1) v holds covers,
      (value1 u before covered).2⟩
  have state : (st.applyAll ls).applyAll us = st.applyAll (ls ++ us) := (State.applyAll_append st ls us).symm
  rw [state] at stands2 edge2 value2 kept ⊢
  rw [List.append_assoc] at stands2 ⊢
  exact next (e1 ++ e2) l x l' x' c out (taken1.append taken2) alike1 alike2
    (fun v holds covers => ⟨kept v holds covers, value2 v holds covers⟩) edge2 stands2

/-- The element of the run found: the first step's offset, which is below the run's
length, selects it, and the other steps lead on from it. -/
def ElementSays (prm : RowParams) (source : Source) (es keys : List Place) (steps : List Tree) (path : SPath) :
    Says (R.setting src) KeyedPlace := fun st b v q =>
  ∃ s rest i tail z el, steps = s :: rest ∧ path = .index i :: tail ∧
    contentIn (evalAll (R.setting src) v st) (st.canon i) = some (.owned (.int 64 false z)) ∧ ValueTyped st v i ∧
    es[z.toNat]? = some el ∧ StepsSay prm source { place := el, keys } rest tail st b v q

/-- The walk of a place's steps after a run. Where the offset is past the run the whole
walk stops, which `past` says of its acts. -/
theorem element_taken (given : OperandPremises env start received m prior s f K fn rd q written) {n : Nat}
    (atoms : AtomsTo K fn rd q written n) {fuel : Nat} (le : fuel ≤ n) {steps : List Tree}
    (typed : ∀ s ∈ steps, ∀ a ∈ s.kids, a.prod = "atom" → ((q, written (atomExpr a)) ∈ typedExprs fn ∧ RowOrigin R src f fn rd q written a))
    {base : RunBase} {es keys : List Place} {name : String} {j fuel' : Nat} {acts : List (Act (R.setting src))}
    {path : SPath} (gives : stepsActs rd name fuel' j steps = some (acts, path)) {later st b held acc k target}
    (edge : K.Edge (acts ++ later) st b held) (placed : NamesPlaced rd.names f.readAct st b held)
    (stands : K.Stands (withElement (R.params src) (R.source src) f.readAct rd.names fuel (.range base es keys) steps k)
      acc st b)
    (past : ∀ ak name' fuel'' as bs i tail z c out, atomActs rd name' fuel'' (.node "atom" ak) = some (as, i) →
      (q, written (atomExpr (.node "atom" ak))) ∈ typedExprs fn → acts = as ++ bs → path = .index i :: tail → ActsTaken (R.setting src) st as b c held out →
      (∀ v, out v → CoversUnder (R.setting src) (st.applyAll as) c v →
        StandsFor rd (st.applyAll as) (atomExpr (.node "atom" ak)) i v (.owned (.int 64 false z))) →
      es.length ≤ z.toNat →
      WalkTaken (α := KeyedPlace) st acts b held (fun _ _ => True) (fun _ _ _ => True) target
        (.stops "a subscript past the elements of a range reference")) :
    Evaluated K (withElement (R.params src) (R.source src) f.readAct rd.names fuel (.range base es keys) steps) k acts
      (ElementSays (R.params src) (R.source src) es keys steps path) Eq target acc st b held := by
  obtain ⟨w, permits, prem⟩ := given.premises
  cases fuel with
  | zero =>
    have walk : (withElement (R.params src) (R.source src) f.readAct rd.names 0 (.range base es keys) steps :
        (KeyedPlace → Row Q) → Row Q) = fun _ => .outside "a place nested deeper than its tokens" := by
      funext k
      rw [withElement]
    rw [walk]
    exact .outside (by decide +kernel)
  | succ fuel =>
  cases steps with
  | nil =>
    have walk : (withElement (R.params src) (R.source src) f.readAct rd.names (fuel + 1) (.range base es keys) [] :
        (KeyedPlace → Row Q) → Row Q) = fun _ => .outside "a run of elements outside a borrow" := by
      funext k
      rw [withElement]
    rw [walk]
    exact .outside (by decide +kernel)
  | cons t rest =>
  cases fuel' with
  | zero =>
    unfold stepsActs at gives
    cases gives
  | succ fuel' =>
  rcases steps_cons gives with ⟨o, ak, more, as, i, bs, tail, kids, _, plain, _, one, two, rfl, rfl⟩ |
      ⟨step, tail, wild, noOffset, more, rfl⟩
  · have walk : (withElement (R.params src) (R.source src) f.readAct rd.names (fuel + 1) (.range base es keys)
        (t :: rest) : (KeyedPlace → Row Q) → Row Q) =
        fun k => withAtom (R.params src) (R.source src) f.readAct rd.names fuel (.node "atom" ak) fun h =>
          afterElement (R.params src) (R.source src) f.readAct rd.names fuel (.range base es keys) rest h k :=
      funext fun k => withElement_offset kids plain _ k
    rw [walk] at stands ⊢
    have edge_ : K.Edge (as ++ (bs ++ later)) st b held := by rwa [← List.append_assoc]
    have rootless := Formed.atom_rootless one
    have rootless' := (Formed.walks_rootless rd fuel').steps name (j + 1) rest _ two
    have first := atoms fuel (by omega) _ rfl
      (typed t List.mem_cons_self _ (by rw [kids]; exact List.mem_cons_of_mem _ List.mem_cons_self) rfl)
      fuel' _ as i one (bs ++ later) st b held acc _ edge_ placed stands
    rcases first with ⟨_, t', evs, p, ks, ends, _⟩ | first
    · exact .stops _ (K.bind (V := afterElement (R.params src) (R.source src) f.readAct rd.names fuel
        (.range base es keys) rest) ends (K.outside t' "a subscript offset that is no u64"))
        fun operation => absurd operation (by decide +kernel)
    refine first.bind_either (V := afterElement (R.params src) (R.source src) f.readAct rd.names fuel
      (.range base es keys) rest) ?_
    intro events x y b1 out taken left value alike stands1
    have edge1 := K.edge_after rootless edge_ taken
    have placed1 := placed.after taken rootless
    by_cases word : ∃ z, x = .owned (.int 64 false z)
    · obtain ⟨z, rfl⟩ := word
      cases alike.leaf rfl
      cases selected : es[z.toNat]? with
      | none =>
        have out_ : (afterElement (R.params src) (R.source src) f.readAct rd.names fuel (.range base es keys) rest
            (.owned (.int 64 false z)) : (KeyedPlace → Row Q) → Row Q) =
            fun _ => .outside "a subscript past the elements of a range reference" := by
          funext k
          unfold afterElement
          simp only [derefStep, selected, Option.map_none]
        refine .inl ⟨_, by rw [out_]; exact K.outside _ _, ?_⟩
        exact past ak _ fuel' as bs i tail z b1 out one
          (typed t List.mem_cons_self _ (by rw [kids]; exact List.mem_cons_of_mem _ List.mem_cons_self) rfl).1 rfl rfl taken value (List.getElem?_eq_none_iff.1 selected)
      | some el =>
        have walk : (afterElement (R.params src) (R.source src) f.readAct rd.names fuel (.range base es keys) rest
            (.owned (.int 64 false z)) : (KeyedPlace → Row Q) → Row Q) =
            withSteps (R.params src) (R.source src) f.readAct rd.names fuel { place := el, keys } rest := by
          funext k
          unfold afterElement
          simp only [derefStep, selected, Option.map_some, Held.selectors]
        rw [walk] at stands1 ⊢
        refine .inr ((steps_taken given atoms fuel (by omega) rest
          (fun s hs => typed s (List.mem_cons_of_mem _ hs)) _ name (j + 1) fuel' bs tail two later _ _ _ _ k target
          edge1 placed1 stands1).says_of fun e last taken1 v found holds covers says => ?_)
        obtain ⟨wf, formed⟩ := (given.edge edge1).next.formed prem.accepts prem.reads prem.laws
        obtain ⟨tree, top, listed⟩ := given.reads
        obtain ⟨ty, expr, node⟩ := (given.edge edge_).next.given prem.accepts prem.reads prem.laws given.fn_ listed
          (e := atomExpr (.node "atom" ak)) (typed t List.mem_cons_self _ (by
            rw [kids]
            exact List.mem_cons_of_mem _ List.mem_cons_self) rfl).1 (exprActs_atom.trans one)
        have valued := valued_kept prem.laws taken1 wf formed rootless' (fun v o c => ⟨(value v o c).1,
          fun h' t' content type => by
            cases (value v o c).1.symm.trans content
            cases node.symm.trans type
            exact (value v o c).2 _ expr⟩) v holds covers
        exact ⟨t, rest, i, tail, z, el, rfl, rfl, valued.1, valued.2, selected, says⟩
    · have out_ : (afterElement (R.params src) (R.source src) f.readAct rd.names fuel (.range base es keys) rest x :
          (KeyedPlace → Row Q) → Row Q) = fun _ => .outside "a subscript offset that is no u64" := by
        funext k
        unfold afterElement
        split
        · exact absurd ⟨_, rfl⟩ word
        · rfl
      rw [out_]
      exact .inr (.outside (by decide +kernel))
  · have walk : (withElement (R.params src) (R.source src) f.readAct rd.names (fuel + 1) (.range base es keys)
        (t :: rest) : (KeyedPlace → Row Q) → Row Q) =
        fun _ => .outside "a range reference's referent read by a step other than a subscript" :=
      funext fun k => withElement_other wild noOffset _ k
    rw [walk]
    exact .outside (by decide +kernel)

end Walk

end DescribeProof
end Kernel

module

public import Whitefoot.DescribeProof.Expressions.PlaceSteps
public import Whitefoot.DescribeProof.Expressions.StoresLeft
public import Whitefoot.DescribeProof.Expressions.EdgeTypes
public import Whitefoot.DescribeProof.Expressions.Operands

/-!
# The walk of a place's steps (part L8, #2200)

From a base a row takes the steps after it one by one, evaluating each offset and reading
the words that find a slot. `steps_taken` says what the walk finds: the offsets' acts are
taken, and in the store they leave, the place is the base's part that the steps lead to
(`RowLeads`), each offset read where the state has its name. The words were read before
the offsets that follow, which can only empty whole roots (`Emptied`), so where the base
still has a value they are what they were.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs

/-! ## A read that no act names, and what a walk says -/

section Generic

variable {σ : StateSetting} {Q : Type} {act : ActId} {E : Prop} {K : Walking σ Q act E} {α : Type} {st : State σ}
  {a : ArrivalAt σ} {held : SValuation → Prop} {acc : List RowEvent} {acts : List (Act σ)} {says : Says σ α}
  {like : α → α → Prop} {target : List ActPath} {k : α → Row Q}

/-- A walk that reads a place of which its acts say nothing, and goes on. -/
theorem Evaluated.peek {p : Place} {V : Held → (α → Row Q) → Row Q} (row : K.Stands (.read p fun h => V h k) acc st a)
    (next : ∀ evs x y, a.store.get? p = some x → Alike E x y → K.Stands (V y k) (acc ++ evs) st a →
      Evaluated K (V x) k acts says like target (acc ++ evs) st a held) :
    Evaluated K (fun k => .read p fun h => V h k) k acts says like target acc st a held := by
  rcases K.read (k := fun h => V h k) row with ⟨why, owner, walk⟩ | ⟨evs, x, y, there, _, walk, alike, stands, left, _⟩
  · exact .stops why (K.bind_stops (V := V) walk) fun operation => absurd operation owner
  · rw [K.stays] at there
    cases next evs x y there alike stands with
    | gives more x' y' c last walk' taken left' value alike' row' =>
      refine .gives (evs ++ more) x' y' c last (K.bind (V := V) (e := .gives c.store more x') walk walk') taken
        (K.left_after (left st rfl) left') value alike' ?_
      rw [← List.append_assoc]
      exact row'
    | stops why walk' undefined => exact .stops why (K.bind (V := V) (e := .stops why) walk walk') undefined

/-- What is said of a walk's value may be put otherwise, by what its acts leave. -/
theorem Evaluated.says_of {W : (α → Row Q) → Row Q} {says' : Says σ α}
    (h : Evaluated K W k acts says like target acc st a held)
    (to : ∀ c out, ActsTaken σ st acts a c held out → ∀ v x, out v → CoversUnder σ (st.applyAll acts) c v →
      says (st.applyAll acts) c v x → says' (st.applyAll acts) c v x) :
    Evaluated K W k acts says' like target acc st a held := by
  cases h with
  | gives events x y b out walk taken left value alike stands =>
    exact .gives events x y b out walk taken left
      (fun v holds covers => to b out taken v x holds covers (value v holds covers)) alike stands
  | stops why walk undefined => exact .stops why walk undefined

/-- The slot a subscript cell selects, by the words the arrival's store has. -/
theorem slot_evaluated {sub : Subscript} {p : Place} {i : Nat} {V : Place → (α → Row Q) → Row Q}
    (row : K.Stands (withSlot sub p i fun q => V q k) acc st a)
    (next : ∀ (h c : Int) evs,
      (sub.reads = true → a.store.get? ⟨p.root, p.path ++ [Layout.head]⟩ = some (.owned (.int 64 false h)) ∧
        a.store.get? ⟨p.root, p.path ++ [Layout.cap]⟩ = some (.owned (.int 64 false c))) →
      (sub.reads = false → h = 0 ∧ c = 0) →
      K.Stands (V ⟨p.root, p.path ++ Layout.slotPath (sub.slot h.toNat c.toNat i)⟩ k) (acc ++ evs) st a →
      Evaluated K (V ⟨p.root, p.path ++ Layout.slotPath (sub.slot h.toNat c.toNat i)⟩) k acts says like target
        (acc ++ evs) st a held) :
    Evaluated K (fun k => withSlot sub p i fun q => V q k) k acts says like target acc st a held := by
  cases reads : sub.reads with
  | false =>
    have walk : ∀ k, (withSlot sub p i fun q => V q k) =
        V ⟨p.root, p.path ++ Layout.slotPath (sub.slot (0 : Int).toNat (0 : Int).toNat i)⟩ k := fun k => by
      unfold withSlot
      rw [ite_eq_right (by rw [reads]; decide)] <;> rfl
    rw [walk] at row
    rw [funext walk]
    have here := next 0 0 [] (fun is => by rw [reads] at is; cases is) (fun _ => ⟨rfl, rfl⟩)
      (by rw [List.append_nil]; exact row)
    rwa [List.append_nil] at here
  | true =>
    let last : Int → Held → (α → Row Q) → Row Q := fun h w k =>
      match w with
      | .owned (.int 64 false c) => V ⟨p.root, p.path ++ Layout.slotPath (sub.slot h.toNat c.toNat i)⟩ k
      | _ => .outside "a capacity that is no u64"
    let first : Held → (α → Row Q) → Row Q := fun w k =>
      match w with
      | .owned (.int 64 false h) => .read ⟨p.root, p.path ++ [Layout.cap]⟩ fun w => last h w k
      | _ => .outside "a head that is no u64"
    have walk : ∀ k, (withSlot sub p i fun q => V q k) = .read ⟨p.root, p.path ++ [Layout.head]⟩ fun w => first w k :=
      fun k => by
        unfold withSlot
        rw [ite_eq_left reads] <;> rfl
    rw [walk] at row
    rw [funext walk]
    refine .peek (V := first) row fun evs x y head alike stands => ?_
    by_cases word : ∃ h, x = .owned (.int 64 false h)
    · obtain ⟨h, rfl⟩ := word
      cases alike.leaf rfl
      refine .peek (V := last h) stands fun more x y cap alike stands => ?_
      by_cases word : ∃ c, x = .owned (.int 64 false c)
      · obtain ⟨c, rfl⟩ := word
        cases alike.leaf rfl
        rw [List.append_assoc] at stands ⊢
        exact next h c (evs ++ more) (fun _ => ⟨head, cap⟩) (fun is => by rw [reads] at is; cases is) stands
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

/-! ## The forms of a step -/

section Shapes

variable {σ : StateSetting} {rd : ActReads σ} {name : String} {fuel j : Nat} {s : Tree} {rest : List Tree}
  {acts : List (Act σ)} {path : SPath}

/-- A step that is no subscript is a field or a payload field. -/
theorem wild_shape {step : SStep} (h : wildStep s = some step) (plain : ∀ i, step ≠ .index i) :
    (∃ o f, s.kids = [.leaf o, .leaf f] ∧ step = .field f.text) ∨
      ∃ o v o' f, s.kids = [.leaf o, .leaf v, .leaf o', .leaf f] ∧ step = .payload v.text f.text := by
  unfold wildStep at h
  split at h
  · next o f kids =>
    split at h
    · cases h
      exact .inl ⟨o, f, kids, rfl⟩
    · cases h
  · next o v o' f kids =>
    split at h
    · cases h
      exact .inr ⟨o, v, o', f, kids, rfl⟩
    · cases h
  · split at h
    · cases h
      exact absurd rfl (plain _)
    · cases h
  · cases h

/-- The acts of a step and of those after it: an offset's come first. -/
theorem steps_cons (gives : stepsActs rd name (fuel + 1) j (s :: rest) = some (acts, path)) :
    (∃ o ak more as i bs tail, s.kids = .leaf o :: .node "atom" ak :: more ∧ o.text = "[" ∧
        hasNode more "range_tail" = false ∧ rd.key s = none ∧
        atomActs rd s!"{name} offset {j}" fuel (.node "atom" ak) = some (as, i) ∧
        stepsActs rd name fuel (j + 1) rest = some (bs, tail) ∧ acts = as ++ bs ∧ path = .index i :: tail) ∨
      ∃ step tail, rd.throughFrozen s = false ∧ wildStep s = some step ∧ (∀ i, step ≠ .index i) ∧
        stepsActs rd name fuel (j + 1) rest = some (acts, tail) ∧ path = step :: tail := by
  unfold stepsActs at gives
  split at gives
  · next o a more kids =>
    split at gives
    · next is =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at is
      obtain ⟨⟨bracket, atom⟩, plain⟩ := is
      obtain ⟨ak, rfl⟩ := RootTypes.node_of (eq_of_beq atom) (by decide)
      cases key : rd.key s with
      | some _ => rw [key] at gives; cases gives
      | none =>
        rw [key] at gives
        dsimp only at gives
        split at gives
        · next as i bs tail one two =>
          cases gives
          exact .inl ⟨o, ak, more, as, i, bs, tail, kids, eq_of_beq bracket, plain, rfl, one, two, rfl, rfl⟩
        · cases gives
    · split at gives
      · cases gives
      · cases gives
      · next step no wild =>
        obtain ⟨⟨as, tail⟩, more, e⟩ := Option.map_eq_some_iff.1 gives
        cases e
        obtain ⟨localStep, shape⟩ := ActReads.partStep_some wild
        exact .inr ⟨step, tail, localStep, shape, no, more, rfl⟩
  · cases gives

variable {Q : Type} {prm : RowParams} {source : Source} {act : ActId} {names : List (String × String)}

/-- The row goes on from the value of an offset. -/
def afterOffset (prm : RowParams) (source : Source) (act : ActId) (names : List (String × String)) (fuel : Nat)
    (base : KeyedPlace) (s : Tree) (rest : List Tree) (h : Held) (k : KeyedPlace → Row Q) : Row Q :=
  match h with
  | .owned (.int 64 false i) =>
    match prm.subscript source s with
    | some sub =>
      withSlot sub base.place i.toNat fun q => withSteps prm source act names fuel { place := q, keys := base.keys } rest k
    | none => .outside "a subscript waits for part L4"
  | _ => .outside "a subscript offset that is no u64"

theorem withSteps_offset {o : Tok} {ak more : List Tree} (kids : s.kids = .leaf o :: .node "atom" ak :: more)
    (plain : hasNode more "range_tail" = false) (key : prm.key source s = none) (base : KeyedPlace) (k : KeyedPlace → Row Q) :
    withSteps prm source act names (fuel + 1) base (s :: rest) k =
      withAtom prm source act names fuel (.node "atom" ak) fun h =>
        afterOffset prm source act names fuel base s rest h k := by
  rw [withSteps, kids]
  dsimp only
  rw [ite_eq_right (by rw [plain]; decide), key] <;> rfl

/-- The row takes a field, or a payload field, where its parameters give the part. -/
theorem withSteps_part {step : SStep} (wild : wildStep s = some step) (plain : ∀ i, step ≠ .index i)
    (localStep : prm.throughFrozen source s = false) (base : KeyedPlace) :
    (∃ i, prm.step source s = some i ∧ ∀ k : KeyedPlace → Row Q, withSteps prm source act names (fuel + 1) base (s :: rest) k =
        withSteps prm source act names fuel (base.below [i]) rest k) ∨
      ∃ why, stuckOwner why ≠ some .operations ∧
        ∀ k : KeyedPlace → Row Q, withSteps prm source act names (fuel + 1) base (s :: rest) k = .outside why := by
  rcases wild_shape wild plain with ⟨o, f, kids, _⟩ | ⟨o, v, o', f, kids, _⟩
  · cases part : prm.step source s with
    | some i =>
      refine .inl ⟨i, rfl, fun k => ?_⟩
      simp only [withSteps, kids, withField, localStep, Bool.false_eq_true, ↓reduceIte, part]
    | none =>
      refine .inr ⟨"a field place waits for part L4", by decide +kernel, fun k => ?_⟩
      simp only [withSteps, kids, withField, localStep, Bool.false_eq_true, ↓reduceIte, part]
  · cases part : prm.step source s with
    | some i =>
      refine .inl ⟨i, rfl, fun k => ?_⟩
      rw [withSteps, kids]
      dsimp only
      rw [part]
    | none =>
      refine .inr ⟨"a payload field place waits for part L4", by decide +kernel, fun k => ?_⟩
      rw [withSteps, kids]
      dsimp only
      rw [part]

end Shapes

/-! ## What the walk finds -/

/-- The offset a path's subscript names in the state. -/
def offsetAt (σ : StateSetting) (st : State σ) (v : SValuation) (x : String) : Option Int :=
  contentIndex (evalAll σ v st) (st.canon x)

/-- The name `x` is of an offset: a `u64` of the type its node has. -/
def OffsetTyped {σ : StateSetting} (st : State σ) (v : SValuation) (x : String) : Prop :=
  ∃ z : Int, contentIn (evalAll σ v st) (st.canon x) = some (.owned (.int 64 false z)) ∧ ValueTyped st v x

/-- The offsets of a path that begins with another step are those of the rest. -/
theorem subscripts_other {step : SStep} {tail : SPath} (other : ∀ i, step ≠ .index i) :
    SPath.subscripts (step :: tail) = SPath.subscripts tail := by
  cases step with
  | index i => exact absurd rfl (other i)
  | field => rfl
  | payload => rfl

/-- The place found is the base's part that the steps lead to, `path` being the acts'
steps, where the store has a value at the base. It is the base only where the path has no
step. It is reached as the base is, by offsets that are values of their types. -/
def StepsSay {σ : StateSetting} (prm : RowParams) (source : Source) (base : KeyedPlace) (steps : List Tree) (path : SPath) :
    Says σ KeyedPlace := fun st b v q =>
  q.keys = base.keys ∧ ∃ more, q.place = ⟨base.place.root, base.place.path ++ more⟩ ∧
    (more = [] → path = []) ∧ (∀ w, b.store.get? base.place = some (.owned w) →
      RowLeads prm source (offsetAt σ st v) w steps path more) ∧ ∀ x ∈ SPath.subscripts path, OffsetTyped st v x

theorem get_part {s : Store} {p : Place} {w c : Owned} {d : Path} (here : s.get? p = some (.owned w))
    (part : w.at? d = some c) : s.get? ⟨p.root, p.path ++ d⟩ = some (.owned c) := by
  obtain ⟨whole, root, at_⟩ := rel_get?_owned (r := p.root) (path := p.path) here
  exact rel_get?_of_root root (by rw [rel_at?_append, at_, Option.bind_some]; exact part)

theorem part_get {s : Store} {p : Place} {w c : Owned} {d : Path} (here : s.get? p = some (.owned w))
    (part : s.get? ⟨p.root, p.path ++ d⟩ = some (.owned c)) : w.at? d = some c := by
  obtain ⟨whole, root, at_⟩ := rel_get?_owned (r := p.root) (path := p.path) here
  obtain ⟨whole', root', at'⟩ := rel_get?_owned part
  rw [root] at root'
  cases root'
  rwa [rel_at?_append, at_, Option.bind_some] at at'

section Walk

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

/-- The acts of an operand leave the store as it was but for whole roots, on an edge. -/
theorem OperandPremises.emptied (given : OperandPremises env start received m prior s f K fn rd q written)
    {acts later : List (Act (R.setting src))} {st : State (R.setting src)} {b c : ArrivalAt (R.setting src)}
    {held out : SValuation → Prop} (edge : K.Edge (acts ++ later) st b held) (placed : NamesPlaced rd.names f.readAct st b held)
    (taken : ActsTaken (R.setting src) st acts b c held out) (each : EmptiesAll rd.names acts)
    (some_ : ∃ v, out v ∧ CoversUnder (R.setting src) (st.applyAll acts) c v) : Emptied b.store c.store := by
  obtain ⟨w, permits, h⟩ := given.premises
  obtain ⟨tree, top, listed⟩ := given.reads
  have next := (given.edge edge).next
  obtain ⟨wf, formed⟩ := next.formed h.accepts h.reads h.laws
  refine emptied_by_acts taken each (fun pre post split x r scope => ?_) placed some_
  subst split
  rw [actsFormed_append, Bool.and_eq_true] at formed
  rw [BindingKeys.formal_after h.laws r wf formed.1 fun act mem => (each act (List.mem_append_left _ mem)).1]
  exact (next.named h.accepts h.reads h.laws given.fn_ listed scope).1

/-- The walk of a place's steps. -/
theorem steps_taken (given : OperandPremises env start received m prior s f K fn rd q written) {n : Nat}
    (atoms : AtomsTo K fn rd q written n) : ∀ fuel ≤ n, ∀ (steps : List Tree),
    (∀ s ∈ steps, ∀ a ∈ s.kids, a.prod = "atom" → ((q, written (atomExpr a)) ∈ typedExprs fn ∧ RowOrigin R src f fn rd q written a)) →
    ∀ (base : KeyedPlace) name j fuel' acts path, stepsActs rd name fuel' j steps = some (acts, path) →
    ∀ later st b held acc k target, K.Edge (acts ++ later) st b held → NamesPlaced rd.names f.readAct st b held →
    K.Stands (withSteps (R.params src) (R.source src) f.readAct rd.names fuel base steps k) acc st b →
    Evaluated K (withSteps (R.params src) (R.source src) f.readAct rd.names fuel base steps) k acts
      (StepsSay (R.params src) (R.source src) base steps path) Eq target acc st b held := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ steps _ base name j fuel' acts path _ later st b held acc k target _ _ _
    have walk : (withSteps (R.params src) (R.source src) f.readAct rd.names 0 base steps :
        (KeyedPlace → Row Q) → Row Q) = fun _ => .outside "a place nested deeper than its tokens" := by
      funext k
      rw [withSteps]
    rw [walk]
    exact .outside (by decide +kernel)
  | succ fuel ih =>
    intro le steps offsets base name j fuel' acts path gives later st b held acc k target edge placed stands
    cases fuel' with
    | zero =>
      unfold stepsActs at gives
      cases gives
    | succ fuel' =>
    cases steps with
    | nil =>
      unfold stepsActs at gives
      cases gives
      have walk : (withSteps (R.params src) (R.source src) f.readAct rd.names (fuel + 1) base [] :
          (KeyedPlace → Row Q) → Row Q) = fun k => k base := by
        funext k
        rw [withSteps]
      rw [walk] at stands ⊢
      exact .here stands rfl (.nil _ _ _) rfl fun v _ _ =>
        ⟨rfl, [], by rw [List.append_nil], fun _ => rfl, fun w _ => ⟨rfl, rfl⟩, fun _ mem => by cases mem⟩
    | cons s rest =>
    have others : ∀ s ∈ rest, ∀ a ∈ s.kids, a.prod = "atom" → ((q, written (atomExpr a)) ∈ typedExprs fn ∧ RowOrigin R src f fn rd q written a) :=
      fun s hs => offsets s (List.mem_cons_of_mem _ hs)
    rcases steps_cons gives with ⟨o, ak, more, as, i, bs, tail, kids, bracket, plain, key, one, two, rfl, rfl⟩ |
        ⟨step, tail, localStep, wild, noOffset, more, rfl⟩
    · -- a subscript
      obtain ⟨_, _, listedKey⟩ := given.reads
      rw [reading_key listedKey] at key
      have walk : (withSteps (R.params src) (R.source src) f.readAct rd.names (fuel + 1) base (s :: rest) :
          (KeyedPlace → Row Q) → Row Q) = fun k => withAtom (R.params src) (R.source src) f.readAct rd.names fuel
            (.node "atom" ak) fun h => afterOffset (R.params src) (R.source src) f.readAct rd.names fuel base s rest h k :=
        funext fun k => withSteps_offset kids plain key base k
      rw [walk] at stands ⊢
      have edge_ : K.Edge (as ++ (bs ++ later)) st b held := by rwa [← List.append_assoc]
      have rootless := Formed.atom_rootless one
      have rootless' := (Formed.walks_rootless rd fuel').steps name (j + 1) rest _ two
      have first := atoms fuel (by omega) _ rfl
        (offsets s List.mem_cons_self _ (by rw [kids]; exact List.mem_cons_of_mem _ List.mem_cons_self) rfl)
        fuel' _ as i one (bs ++ later) st b held acc _ edge_ placed stands
      rcases first with ⟨_, t, evs, p, ks, ends, _⟩ | first
      · exact .stops _ (K.bind (V := afterOffset (R.params src) (R.source src) f.readAct rd.names fuel base s rest) ends
          (K.outside t "a subscript offset that is no u64")) fun operation => absurd operation (by decide +kernel)
      refine first.bind (V := afterOffset (R.params src) (R.source src) f.readAct rd.names fuel base s rest) ?_
      intro events x y b1 out taken left value alike stands1
      have edge1 := K.edge_after rootless edge_ taken
      have placed1 := placed.after taken rootless
      by_cases word : ∃ z, x = .owned (.int 64 false z)
      · obtain ⟨z, rfl⟩ := word
        cases alike.leaf rfl
        cases cell : (R.params src).subscript (R.source src) s with
        | none =>
          have out_ : (afterOffset (R.params src) (R.source src) f.readAct rd.names fuel base s rest
              (.owned (.int 64 false z)) : (KeyedPlace → Row Q) → Row Q) =
              fun _ => .outside "a subscript waits for part L4" := by
            funext k
            unfold afterOffset
            rw [cell]
            rfl
          rw [out_]
          exact .outside (by decide +kernel)
        | some sub =>
          have slot : (afterOffset (R.params src) (R.source src) f.readAct rd.names fuel base s rest
              (.owned (.int 64 false z)) : (KeyedPlace → Row Q) → Row Q) =
              fun k => withSlot sub base.place z.toNat fun q => withSteps (R.params src) (R.source src) f.readAct rd.names
                fuel { place := q, keys := base.keys } rest k := by
            funext k
            unfold afterOffset
            rw [cell]
            rfl
          rw [slot] at stands1 ⊢
          refine slot_evaluated (V := fun q => withSteps (R.params src) (R.source src) f.readAct rd.names
            fuel { place := q, keys := base.keys } rest) stands1 fun h c evs words fixed stands2 => ?_
          refine (ih (by omega) rest others _ name (j + 1) fuel' bs tail two later _ _ _ _ k target edge1 placed1
            stands2).says_of fun e last taken1 v found holds covers says => ?_
          obtain ⟨keys, below, place, _, leads, offsets_⟩ := says
          obtain ⟨w', permits, prem⟩ := given.premises
          obtain ⟨tree, top, listed⟩ := given.reads
          obtain ⟨wf, formed⟩ := (given.edge edge1).next.formed prem.accepts prem.reads prem.laws
          obtain ⟨ty, expr, node⟩ := (given.edge edge_).next.given prem.accepts prem.reads prem.laws given.fn_ listed
            (e := atomExpr (.node "atom" ak)) (offsets s List.mem_cons_self _ (by
              rw [kids]
              exact List.mem_cons_of_mem _ List.mem_cons_self) rfl).1 (exprActs_atom.trans one)
          have valued := valued_kept prem.laws taken1 wf formed rootless' (fun v o c => ⟨(value v o c).1,
            fun h' t' content type => by
              cases (value v o c).1.symm.trans content
              cases node.symm.trans type
              exact (value v o c).2 _ expr⟩) v holds covers
          refine ⟨keys, Layout.slotPath (sub.slot h.toNat c.toNat z.toNat) ++ below,
            by rw [place, List.append_assoc], fun none_ => absurd none_ (List.cons_ne_nil _ _), fun w here => ?_, fun x mem => ?_⟩
          rotate_left
          · have mem : x ∈ i :: SPath.subscripts tail := mem
            rcases List.mem_cons.1 mem with rfl | mem
            · exact ⟨z, valued⟩
            · exact offsets_ x mem
          refine ⟨_, _, _, _, rfl, rfl, ?_, fun part at_ => leads part (get_part here at_)⟩
          have kept := valued.1
          have emptied := given.emptied edge1 placed1 taken1
            ((operands_empty rd fuel').steps name (j + 1) rest _ two) ⟨v, holds, covers⟩
          have root : (e.store.root? base.place.root).isSome = true := by
            obtain ⟨_, root, _⟩ := rel_get?_owned (r := base.place.root) (path := base.place.path) here
            rw [root] <;> rfl
          refine ⟨o, "atom", ak, more, sub, z, h, c, kids, ?_, ?_, cell, ?_, fun reads => ?_, fixed, rfl⟩
          · unfold wildStep
            rw [kids]
            simp [bracket]
          · rw [kids]
            unfold hasNode at plain ⊢
            rw [List.any_cons, List.any_cons, plain] <;> rfl
          · unfold offsetAt contentIndex contentValue
            rw [kept]
          · obtain ⟨head, cap⟩ := words reads
            exact ⟨part_get here (by rw [emptied.same root]; exact head),
              part_get here (by rw [emptied.same root]; exact cap)⟩
      · have out_ : (afterOffset (R.params src) (R.source src) f.readAct rd.names fuel base s rest x :
            (KeyedPlace → Row Q) → Row Q) = fun _ => .outside "a subscript offset that is no u64" := by
          funext k
          unfold afterOffset
          split
          · exact absurd ⟨_, rfl⟩ word
          · rfl
        rw [out_]
        exact .outside (by decide +kernel)
    · -- a field or a payload field
      obtain ⟨_, _, listedField⟩ := given.reads
      rw [reading_frozen listedField] at localStep
      rcases withSteps_part (Q := Q) (prm := R.params src) (source := R.source src) (act := f.readAct) (names := rd.names)
          (fuel := fuel) (rest := rest) wild noOffset localStep base with ⟨p, part, walk⟩ | ⟨why, owner, walk⟩
      · rw [funext walk]
        rw [walk] at stands
        refine (ih (by omega) rest others (base.below [p]) name (j + 1) fuel' acts tail more later st b held acc k target
          edge placed stands).says_of fun e last taken1 v found holds covers says => ?_
        obtain ⟨keys, below, place, _, leads, offsets_⟩ := says
        refine ⟨keys, [p] ++ below, by rw [place]; simp only [KeyedPlace.below, List.append_assoc],
          fun none_ => absurd none_ (List.cons_ne_nil _ _), fun w here => ?_,
          by rw [subscripts_other noOffset]; exact offsets_⟩
        refine ⟨_, _, _, _, rfl, rfl, ?_, fun c at_ => leads c (get_part here at_)⟩
        rcases wild_shape wild noOffset with ⟨o, f', kids, rfl⟩ | ⟨o, v', o', f', kids, rfl⟩
        · exact ⟨o, f', p, kids, wild, part, rfl⟩
        · exact ⟨o, v', o', f', p, kids, wild, part, rfl⟩
      · rw [funext walk]
        exact .outside owner

end Walk

end DescribeProof
end Kernel

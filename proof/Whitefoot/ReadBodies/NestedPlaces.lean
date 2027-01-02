module

public import Whitefoot.ReadBodies.RunCuts

/-!
# Places with operands inside

A subscript's offset is an atom, which may itself name a place with subscripts.
`NamesPlace`, `NamesSteps` and `NamesOffset` say what the row's tables and the
body's records answer for the trees of one place, at every depth. From them
`names_follow` proves that the accesses the row attempts while it goes through
the place are those `resolveAccesses` lists, in order, and that both end at one
place. The offsets come first: each is evaluated before the descriptor words of
its slot are read [GRAM-13, OP-4].

What the store must hold at the cut is apart from what the trees name:
`Supplies` gives the words an offset reads, the descriptor a subscript or a range
step selects by, the reference a variable holds and the entry a map's key names.

A range step, and a range reference read through, leave a run of elements, and
the steps after it are `NamesRun`'s until a subscript takes one element
[REF-4].
-/

@[expose] public section

namespace Kernel.ReadBodies

variable {Ty Q : Type}

/-- What a place of a node is read with: the row's tables, the body's records
and the state its event is judged in. The predicates are the questions the
place asks of the store: a slot taken of a place, a word read at a place for a
symbol, the length of the run a variable names, a variable that refers to one
place, one that refers to a run, a run taken of a place, and a key a map's
subscript reads through a variable. -/
structure Naming (Ty : Type) where
  prm : RowParams
  src : Source
  scope : List (String × String)
  c : Ctx Ty
  kw : ReadWidths
  st : AState Ty
  val : Valuation
  Slot : RPlace Ty → Ty → Sym → Prop
  Word : RPlace Ty → Sym → Prop
  Count : String → Sym → Prop
  Through : String → Prop
  Runs : String → Prop
  Span : RPlace Ty → Ty → Sym → Sym → Prop
  Bytes : RPlace Ty → String → Sym → Prop

mutual
/-- A `place` node and the path its event holds. -/
inductive NamesPlace (N : Naming Ty) : Tree → RPlace Ty → Prop where
  | binding {name b : String} {x : Tok} {steps : List Tree} {es : List (StepR Ty)}
      (found : N.scope.lookup x.text = some b) (tail : NamesSteps N ⟨.binding b, []⟩ steps es) :
      NamesPlace N (.node name (.node "pbase" [.leaf x] :: steps)) ⟨.binding b, es⟩
  | constant {name : String} {x : Tok} {v : Owned} {steps : List Tree} {es : List (StepR Ty)}
      (free : N.scope.lookup x.text = none) (found : N.prm.constant N.src x.text = some v)
      (tail : NamesSteps N ⟨.constant x.text, []⟩ steps es) :
      NamesPlace N (.node name (.node "pbase" [.leaf x] :: steps)) ⟨.constant x.text, es⟩

/-- The steps after the place `p`, each with the step of its path. -/
inductive NamesSteps (N : Naming Ty) : RPlace Ty → List Tree → List (StepR Ty) → Prop where
  | nil {p : RPlace Ty} : NamesSteps N p [] []
  | field {p : RPlace Ty} {s : Tree} {dot x : Tok} {i : Nat} {rest : List Tree} {es : List (StepR Ty)}
      (shape : s.kids = [.leaf dot, .leaf x]) (row : N.prm.step N.src s = some i)
      (root : N.prm.throughFrozen N.src s = false) (tail : NamesSteps N (p.extend [.field i]) rest es) :
      NamesSteps N p (s :: rest) (.field i :: es)
  | payload {p : RPlace Ty} {s : Tree} {dot tag dot' x : Tok} {v i : Nat} {rest : List Tree}
      {es : List (StepR Ty)}
      (shape : s.kids = [.leaf dot, .leaf tag, .leaf dot', .leaf x]) (row : N.prm.step N.src s = some i)
      (tail : NamesSteps N (p.extend [.payload v i]) rest es) :
      NamesSteps N p (s :: rest) (.payload v i :: es)
  | index {p : RPlace Ty} {s : Tree} {br : Tok} {an : String} {ak more : List Tree} {t : Ty} {i : Sym}
      {rest : List Tree} {es : List (StepR Ty)}
      (shape : s.kids = .leaf br :: .node an ak :: more) (single : hasNode more "range_tail" = false)
      (key : N.prm.key N.src s = none) (row : N.prm.subscript N.src s = some (N.c.tc.subscript t))
      (whole : N.c.tc.segmented t = false)
      (flat : (N.c.tc.subscript t).reads = false →
        ∀ a b j, (N.c.tc.subscript t).slot a b j = (N.c.tc.subscript t).slot 0 0 j)
      (one : (resolve N.st p).any Loc.elems = false) (slot : N.Slot p t i)
      (offset : NamesOffset N (.node an ak) i) (tail : NamesSteps N (p.extend [.index t i]) rest es) :
      NamesSteps N p (s :: rest) (.index t i :: es)
  | deref {b : String} {s : Tree} {up : Tok} {rest : List Tree} {es : List (StepR Ty)}
      (shape : s.kids = [.leaf up]) (ref : N.c.body.isRef b = true) (through : N.Through b)
      (tail : NamesSteps N ⟨.binding b, [.deref]⟩ rest es) :
      NamesSteps N ⟨.binding b, []⟩ (s :: rest) (.deref :: es)
  | run {b : String} {s : Tree} {up : Tok} {rest : List Tree} {es : List (StepR Ty)}
      (shape : s.kids = [.leaf up]) (ref : N.c.body.isRef b = true) (runs : N.Runs b)
      (tail : NamesRun N ⟨.binding b, [.deref]⟩ rest es) :
      NamesSteps N ⟨.binding b, []⟩ (s :: rest) (.deref :: es)
  | slice {p : RPlace Ty} {s a b : Tree} {br : Tok} {an : String} {ak more : List Tree} {t : Ty} {lo hi : Sym}
      {rest : List Tree} {es : List (StepR Ty)}
      (shape : s.kids = .leaf br :: .node an ak :: more) (ranged : hasNode more "range_tail" = true)
      (ends : rangeEnds? s = some (a, b)) (row : N.prm.subscript N.src s = some (N.c.tc.subscript t))
      (whole : N.c.tc.segmented t = false)
      (flat : (N.c.tc.subscript t).reads = false →
        ∀ a b j, (N.c.tc.subscript t).slot a b j = (N.c.tc.subscript t).slot 0 0 j)
      (one : (resolve N.st p).any Loc.elems = false) (span : N.Span p t lo hi)
      (low : NamesOffset N a lo) (high : NamesOffset N b hi)
      (tail : NamesRun N (p.extend [.range t lo hi]) rest es) :
      NamesSteps N p (s :: rest) (.range t lo hi :: es)
  | key {p : RPlace Ty} {s : Tree} {br : Tok} {name b : String} {ks more : List Tree} {i : Sym}
      {rest : List Tree} {es : List (StepR Ty)}
      (shape : s.kids = .leaf br :: .node name [.node "place" ks] :: more)
      (single : hasNode more "range_tail" = false) (key : N.prm.key N.src s = some .bytes)
      (plain : measured? N.prm N.src (.node "place" ks) = none)
      (place : NamesPlace N (.node "place" ks) ⟨.binding b, []⟩) (sym : N.c.body.keyVar? i = some b)
      (bytes : N.Bytes p b i) (tail : NamesSteps N (p.extend [.key i]) rest es) :
      NamesSteps N p (s :: rest) (.key i :: es)

/-- The steps after the run `p`: the first takes one element, or a run of it. -/
inductive NamesRun (N : Naming Ty) : RPlace Ty → List Tree → List (StepR Ty) → Prop where
  | element {p : RPlace Ty} {s : Tree} {br : Tok} {ak more : List Tree} {t : Ty} {i : Sym}
      {rest : List Tree} {es : List (StepR Ty)}
      (shape : s.kids = .leaf br :: .node "atom" ak :: more) (single : hasNode more "range_tail" = false)
      (silent : (!(resolve N.st p).any Loc.elems && (N.c.tc.subscript t).reads) = false)
      (offset : NamesOffset N (.node "atom" ak) i) (tail : NamesSteps N (p.extend [.index t i]) rest es) :
      NamesRun N p (s :: rest) (.index t i :: es)
  | slice {p : RPlace Ty} {s a b : Tree} {t : Ty} {lo hi : Sym} {rest : List Tree} {es : List (StepR Ty)}
      (ranged : hasNode s.kids "range_tail" = true) (ends : rangeEnds? s = some (a, b))
      (silent : (!(resolve N.st p).any Loc.elems && (N.c.tc.subscript t).reads) = false)
      (low : NamesOffset N a lo) (high : NamesOffset N b hi)
      (tail : NamesRun N (p.extend [.range t lo hi]) rest es) :
      NamesRun N p (s :: rest) (.range t lo hi :: es)

/-- The atom of an offset and the symbol that records it. -/
inductive NamesOffset (N : Naming Ty) : Tree → Sym → Prop where
  | literal {name : String} {t : Tok} {v : Int} {i : Sym} (value : literalValue t = .ok (.int 64 false v))
      (num : v.toNat = N.val i) (slot : N.c.body.offset? i = none)
      (sym : N.c.body.syms.find? (·.1 == i) = none) : NamesOffset N (.node name [.leaf t]) i
  | named {name b : String} {ks : List Tree} {i : Sym}
      (plain : measured? N.prm N.src (.node "place" ks) = none)
      (place : NamesPlace N (.node "place" ks) ⟨.binding b, []⟩) (slot : N.c.body.offset? i = none)
      (sym : N.c.body.syms.find? (·.1 == i) = some (i, b)) (word : N.Word ⟨.binding b, []⟩ i) :
      NamesOffset N (.node name [.node "place" ks]) i
  | place {name : String} {ks : List Tree} {p : RPlace Ty} {n : Nat}
      (plain : measured? N.prm N.src (.node "place" ks) = none) (place : NamesPlace N (.node "place" ks) p)
      (slot : N.c.body.offset? (.at n) = some (p, .bare)) (full : lengthOmitted N.kw N.c p = false)
      (word : N.Word p (.at n)) : NamesOffset N (.node name [.node "place" ks]) (.at n)
  | measure {name : String} {ks : List Tree} {base : Tree} {p : RPlace Ty} {w n : Nat}
      (measured : measured? N.prm N.src (.node "place" ks) = some (base, .word [w])) (place : NamesPlace N base p)
      (slot : N.c.body.offset? (.at n) = some (p.extend [.measure w], .bare))
      (full : lengthOmitted N.kw N.c (p.extend [.measure w]) = false)
      (word : N.Word (p.extend [.measure w]) (.at n)) : NamesOffset N (.node name [.node "place" ks]) (.at n)
  | length {name b : String} {ks : List Tree} {base holder : Tree} {n : Nat}
      (measured : measured? N.prm N.src (.node "place" ks) = some (base, .elements))
      (direct : runBorrow? base = none) (held : referentHolder? base = some holder)
      (place : NamesPlace N holder ⟨.binding b, []⟩) (ref : N.c.body.isRef b = true)
      (slot : N.c.body.offset? (.at n) = some (⟨.binding b, [.deref, .measure Layout.len]⟩, .bare))
      (omitted : lengthOmitted N.kw N.c ⟨.binding b, [.deref, .measure Layout.len]⟩ = true)
      (count : N.Count b (.at n)) : NamesOffset N (.node name [.node "place" ks]) (.at n)
  | held {name b x : String} {w : Tok} {p : Tree} {n : Nat} (saved : savedOffset? w p = some x)
      (found : N.scope.lookup x = some b) (slot : N.c.body.offset? (.at n) = some (⟨.binding b, []⟩, .bare))
      (full : lengthOmitted N.kw N.c ⟨.binding b, []⟩ = false) (word : N.Word ⟨.binding b, []⟩ (.at n)) :
      NamesOffset N (.node name [.leaf w, p]) (.at n)
end

/-! ## The list of a place, from its steps -/

/-- What one step adds to the list, the read of a reference variable included. -/
def stepAdds (off : Sym → List (SAccess Ty)) (kw : ReadWidths) (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) :
    StepR Ty → List (SAccess Ty)
  | .deref =>
    match p.root with
    | .binding b => [⟨.read, [bindingLoc b], false, none, none⟩]
    | _ => []
  | e => stepReads off kw c st p e

/-- What more steps add, one after the other. -/
def moreReads (off : Sym → List (SAccess Ty)) (kw : ReadWidths) (c : Ctx Ty) (st : AState Ty) :
    RPlace Ty → List (StepR Ty) → List (SAccess Ty)
  | _, [] => []
  | p, e :: es => stepAdds off kw c st p e ++ moreReads off kw c st (p.extend [e]) es

/-- The place ends in no step that selects a whole run. -/
def Ends (p : RPlace Ty) : Prop :=
  ∀ x, p.steps.getLast? = some x → (∀ t i, x ≠ .segment t i) ∧ ∀ t, x ≠ .segAll t

variable {N : Naming Ty} {p : RPlace Ty} {e : StepR Ty} {steps : List Tree} {es : List (StepR Ty)}

theorem extend_cons : p.extend (e :: es) = (p.extend [e]).extend es := by
  simp only [RPlace.extend, List.append_assoc, List.singleton_append]

theorem extend_nil : p.extend [] = p := by
  simp only [RPlace.extend, List.append_nil]

theorem ends_snoc (on : goesOn e = true ∨ e = .deref) : Ends (p.extend [e]) := by
  intro x last
  have eq : e = x := by simpa only [RPlace.extend, List.getLast?_concat, Option.some.injEq] using last
  subst eq
  rcases on with on | rfl
  · constructor
    · rintro t i rfl
      cases on
    · rintro t rfl
      cases on
  · exact ⟨fun _ _ eq => (by cases eq), fun _ eq => (by cases eq)⟩

theorem ends_root {r : SRoot} : Ends (⟨r, []⟩ : RPlace Ty) := fun _ last => by cases last

theorem resolveWith_binding {off : Sym → List (SAccess Ty)} {kw : ReadWidths} {c : Ctx Ty} {st : AState Ty}
    {b : String} : resolveWith off kw c st ⟨.binding b, []⟩ = [] := rfl

theorem resolveWith_constant {off : Sym → List (SAccess Ty)} {kw : ReadWidths} {c : Ctx Ty} {st : AState Ty}
    {x : String} : resolveWith off kw c st ⟨.constant x, []⟩ = [] := rfl

theorem resolveWith_deref {off : Sym → List (SAccess Ty)} {kw : ReadWidths} {c : Ctx Ty} {st : AState Ty}
    {b : String} (ref : c.body.isRef b = true) :
    resolveWith off kw c st ⟨.binding b, [.deref]⟩ = [⟨.read, [bindingLoc b], false, none, none⟩] := by
  have held : holderOf c ⟨.binding b, [.deref]⟩ = some b := by
    simp only [holderOf, ref, ↓reduceIte]
  unfold resolveWith writtenSteps
  rw [held]
  rfl

private theorem both_list {off : Sym → List (SAccess Ty)} :
    (NamesSteps N p steps es → Ends p → resolveWith off N.kw N.c N.st (p.extend es) =
      resolveWith off N.kw N.c N.st p ++ moreReads off N.kw N.c N.st p es) ∧
    (NamesRun N p steps es → Ends p → resolveWith off N.kw N.c N.st (p.extend es) =
      resolveWith off N.kw N.c N.st p ++ moreReads off N.kw N.c N.st p es) := by
  induction steps generalizing p es with
  | nil =>
    refine ⟨fun h _ => ?_, fun h _ => by cases h⟩
    cases h
    rw [extend_nil, moreReads, List.append_nil]
  | cons s rest ih =>
    have more : ∀ {e : StepR Ty} {es : List (StepR Ty)}, goesOn e = true → Ends p →
        (NamesSteps N (p.extend [e]) rest es ∨ NamesRun N (p.extend [e]) rest es) →
        resolveWith off N.kw N.c N.st (p.extend (e :: es)) =
          resolveWith off N.kw N.c N.st p ++ (stepReads off N.kw N.c N.st p e ++
            moreReads off N.kw N.c N.st (p.extend [e]) es) := by
      intro e es on ends tail
      rw [extend_cons, tail.elim (fun h => ih.1 h (ends_snoc (.inl on))) (fun h => ih.2 h (ends_snoc (.inl on))),
        resolveWith_snoc on ends, List.append_assoc]
    refine ⟨fun h ends => ?_, fun h ends => ?_⟩
    · cases h with
      | field _ _ _ tail => exact more rfl ends (.inl tail)
      | payload _ _ tail => exact more rfl ends (.inl tail)
      | index _ _ _ _ _ _ _ _ _ tail => exact more rfl ends (.inl tail)
      | slice _ _ _ _ _ _ _ _ _ _ tail => exact more rfl ends (.inr tail)
      | key _ _ _ _ _ _ _ tail => exact more rfl ends (.inl tail)
      | @deref b _ _ _ es _ ref _ tail =>
        have whole := (ih (p := ⟨.binding b, [.deref]⟩) (es := es)).1 tail (ends_snoc (p := ⟨.binding b, []⟩) (.inr rfl))
        rw [resolveWith_deref ref] at whole
        exact whole
      | @run b _ _ _ es _ ref _ tail =>
        have whole := (ih (p := ⟨.binding b, [.deref]⟩) (es := es)).2 tail (ends_snoc (p := ⟨.binding b, []⟩) (.inr rfl))
        rw [resolveWith_deref ref] at whole
        exact whole
    · cases h with
      | element _ _ _ _ tail => exact more rfl ends (.inl tail)
      | slice _ _ _ _ _ tail => exact more rfl ends (.inr tail)

/-- The list of the whole place is that of its steps, in their order. -/
theorem NamesSteps.list {off : Sym → List (SAccess Ty)} (h : NamesSteps N p steps es) (ends : Ends p) :
    resolveWith off N.kw N.c N.st (p.extend es) =
      resolveWith off N.kw N.c N.st p ++ moreReads off N.kw N.c N.st p es := both_list.1 h ends

private theorem both_ends : (NamesSteps N p steps es → Ends p → Ends (p.extend es)) ∧
    (NamesRun N p steps es → Ends (p.extend es)) := by
  induction steps generalizing p es with
  | nil =>
    refine ⟨fun h ends => ?_, fun h => by cases h⟩
    cases h
    rwa [extend_nil]
  | cons s rest ih =>
    refine ⟨fun h ends => ?_, fun h => ?_⟩
    · cases h with
      | field _ _ _ tail => exact extend_cons ▸ ih.1 tail (ends_snoc (.inl rfl))
      | payload _ _ tail => exact extend_cons ▸ ih.1 tail (ends_snoc (.inl rfl))
      | index _ _ _ _ _ _ _ _ _ tail => exact extend_cons ▸ ih.1 tail (ends_snoc (.inl rfl))
      | slice _ _ _ _ _ _ _ _ _ _ tail => exact extend_cons ▸ ih.2 tail
      | key _ _ _ _ _ _ _ tail => exact extend_cons ▸ ih.1 tail (ends_snoc (.inl rfl))
      | @deref b _ _ _ es _ _ _ tail =>
        exact (ih (p := ⟨.binding b, [.deref]⟩) (es := es)).1 tail (ends_snoc (p := ⟨.binding b, []⟩) (.inr rfl))
      | @run b _ _ _ es _ _ _ tail => exact (ih (p := ⟨.binding b, [.deref]⟩) (es := es)).2 tail
    · cases h with
      | element _ _ _ _ tail => exact extend_cons ▸ ih.1 tail (ends_snoc (.inl rfl))
      | slice _ _ _ _ _ tail => exact extend_cons ▸ ih.2 tail

theorem NamesSteps.ends (h : NamesSteps N p steps es) (ends : Ends p) : Ends (p.extend es) := both_ends.1 h ends

theorem NamesPlace.ends {m : Tree} (h : NamesPlace N m p) : Ends p := by
  cases h with
  | binding _ tail => exact tail.ends ends_root
  | constant _ _ tail => exact tail.ends ends_root

/-! ## The row at an atom -/

section
variable {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)} {fuel : Nat}
  {name : String} {ks : List Tree} {k : Held → Row Q}

theorem withAtom_place (plain : measured? prm src (.node "place" ks) = none) :
    withAtom prm src act scope (fuel + 1) (.node name [.node "place" ks]) k =
      withPlace prm src act scope fuel (.node "place" ks) fun q => .read q.place k := by
  rw [withAtom]
  dsimp only [Tree.kids]
  split
  · next e => cases e
  · next e => cases e
  · next e => simp at e
  · next e =>
    obtain rfl := (List.cons.inj e).1
    simp only [plain]
  · next _ _ _ none_ => exact absurd rfl (none_ _)

theorem withAtom_word {base : Tree} {path : List Nat}
    (measured : measured? prm src (.node "place" ks) = some (base, .word path)) :
    withAtom prm src act scope (fuel + 1) (.node name [.node "place" ks]) k =
      withPlace prm src act scope fuel base fun q => .read (q.below path).place k := by
  rw [withAtom]
  dsimp only [Tree.kids]
  split
  · next e => cases e
  · next e => cases e
  · next e => simp at e
  · next e =>
    obtain rfl := (List.cons.inj e).1
    simp only [measured]
  · next _ _ _ none_ => exact absurd rfl (none_ _)

theorem withAtom_length {base holder : Tree}
    (measured : measured? prm src (.node "place" ks) = some (base, .elements))
    (direct : runBorrow? base = none) (held : referentHolder? base = some holder) :
    withAtom prm src act scope (fuel + 1) (.node name [.node "place" ks]) k =
      withPlace prm src act scope fuel holder fun q => .read q.place (withCount k) := by
  rw [withAtom]
  dsimp only [Tree.kids]
  split
  · next e => cases e
  · next e => cases e
  · next e => simp at e
  · next e =>
    obtain rfl := (List.cons.inj e).1
    simp only [measured, direct, held]
  · next _ _ _ none_ => exact absurd rfl (none_ _)

end

/-! ## Both together -/

section
variable [DecidableEq Ty] {entry s : Store} {act : ActId} {r : StrandReach}

/-- What the store holds for the questions a place asks. None says that the
row succeeds: each speaks of a value the row has found, or of a place both
sides have reached. -/
structure Supplies (N : Naming Ty) (entry s : Store) (act : ActId) : Prop where
  kept : ∀ root q, (formationStore entry s act root).get? q = s.get? q
  room : ∀ p t i q, N.Slot p t i → Stands N.c.tc N.val entry s act N.st p q →
    ∃ n hd cp, descriptor s q = some (n, hd, cp) ∧ N.val i < n ∧ n ≤ cp
  word : ∀ p i q v, N.Word p i → Stands N.c.tc N.val entry s act N.st p q → s.get? q = some v →
    ∃ n : Int, v = .owned (.int 64 false n) ∧ n.toNat = N.val i
  count : ∀ b i v, N.Count b i → s.get? (Place.binding act b) = some v →
    ∃ base es keys, v = .range base es keys ∧ es.length = N.val i
  leads : ∀ b v, N.Through b → s.get? (Place.binding act b) = some v →
    ∃ q keys, v = .ref q keys ∧ Stands N.c.tc N.val entry s act N.st ⟨.binding b, [.deref]⟩ q
  runs : ∀ b v, N.Runs b → s.get? (Place.binding act b) = some v →
    ∃ from_ els keys, v = .range from_ els keys ∧ from_.keyed = false ∧
      Along N.c.tc N.val entry s act N.st ⟨.binding b, [.deref]⟩ (.elems from_ els)
  span : ∀ p t i j q, N.Span p t i j → Stands N.c.tc N.val entry s act N.st p q →
    ∃ n hd cp, descriptor s q = some (n, hd, cp) ∧ N.val j ≤ n ∧ n ≤ cp
  bytes : ∀ p b i v, N.Bytes p b i → s.get? (Place.binding act b) = some v →
    ∃ from_ els keys, v = .range from_ els keys ∧ els.length = N.kw.key i ∧
      Along N.c.tc N.val entry s act N.st (keyPlace b) (.elems from_ els) ∧
      ∀ q key, Stands N.c.tc N.val entry s act N.st p q → HoldsBytes s els key →
        Stands N.c.tc N.val entry s act N.st (p.extend [.key i]) (q.entry key)

omit [DecidableEq Ty] in
theorem stands_binding {tc : TypeCells Ty} {val : Valuation} {st : AState Ty} {b : String} :
    Stands tc val entry s act st ⟨.binding b, []⟩ (Place.binding act b) :=
  ⟨.path ⟨.binding b, []⟩, List.mem_singleton.mpr rfl, rfl, rfl⟩

omit [DecidableEq Ty] in
theorem stands_constant {tc : TypeCells Ty} {val : Valuation} {st : AState Ty} {x : String} :
    Stands tc val entry s act st ⟨.constant x, []⟩ ⟨.constant x, []⟩ :=
  ⟨.path ⟨.constant x, []⟩, List.mem_singleton.mpr rfl, rfl, rfl⟩

omit [DecidableEq Ty] in
/-- A binding is at one place. -/
theorem Stands.at_binding {tc : TypeCells Ty} {val : Valuation} {st : AState Ty} {b : String} {q : Place}
    (h : Stands tc val entry s act st ⟨.binding b, []⟩ q) : q = Place.binding act b := by
  obtain ⟨l, mem, _, sel⟩ := h
  obtain rfl : l = .path ⟨.binding b, []⟩ := List.mem_singleton.mp mem
  have eq : some (Sel.one (Place.binding act b)) = some (Sel.one q) := sel
  cases eq
  rfl

omit [DecidableEq Ty] in
theorem readAt_straight (straight : r.redirect = []) (q : Place) : readAt r q = { kind := .read, place := q } := by
  unfold readAt
  rw [straight]
  rfl

/-- What a range step is taken of, as the row has it and as the node names it:
the storage at a place, or a run. -/
inductive RunOf (N : Naming Ty) (entry s : Store) (act : ActId) (p : RPlace Ty) (step : Tree) (t : Ty) (i j : Sym) :
    Held → Prop where
  | storage {q : Place} {keys : List Place} (row : N.prm.subscript N.src step = some (N.c.tc.subscript t))
      (whole : N.c.tc.segmented t = false)
      (flat : (N.c.tc.subscript t).reads = false →
        ∀ a b j, (N.c.tc.subscript t).slot a b j = (N.c.tc.subscript t).slot 0 0 j)
      (one : (resolve N.st p).any Loc.elems = false) (span : N.Span p t i j)
      (here : Stands N.c.tc N.val entry s act N.st p q) : RunOf N entry s act p step t i j (.ref q keys)
  | run {b : RunBase} {els keys : List Place} (plain : b.keyed = false)
      (silent : (!(resolve N.st p).any Loc.elems && (N.c.tc.subscript t).reads) = false)
      (here : Along N.c.tc N.val entry s act N.st p (.elems b els)) : RunOf N entry s act p step t i j (.range b els keys)

/-- The row through a place, its steps or an offset attempts what the static
list names, in order, and goes on at the one place or with the one word. -/
theorem names_follow (formed : N.c.body.offsetsFormed = true) (straight : r.redirect = [])
    (sup : Supplies N entry s act) : ∀ fuel : Nat,
    (∀ a i (k : Held → Row Q), NamesOffset N a i →
      Follows (Matches N.c N.val entry act) r
        (fun row now => now = s ∧ ∃ n : Int, n.toNat = N.val i ∧ row = k (.owned (.int 64 false n)))
        (withAtom N.prm N.src act N.scope fuel a k) s (offsetReads N.kw N.c N.st i)) ∧
    (∀ m p (k : KeyedPlace → Row Q), NamesPlace N m p →
      Follows (Matches N.c N.val entry act) r
        (fun row now => now = s ∧ ∃ q, Stands N.c.tc N.val entry s act N.st p q.place ∧ row = k q)
        (withPlace N.prm N.src act N.scope fuel m k) s (resolveAccesses N.kw N.c N.st p)) ∧
    (∀ steps p es q (k : KeyedPlace → Row Q), NamesSteps N p steps es →
      Stands N.c.tc N.val entry s act N.st p q.place →
      Follows (Matches N.c N.val entry act) r
        (fun row now => now = s ∧ ∃ q', Stands N.c.tc N.val entry s act N.st (p.extend es) q'.place ∧ row = k q')
        (withSteps N.prm N.src act N.scope fuel q steps k) s
        (moreReads (offsetReads N.kw N.c N.st) N.kw N.c N.st p es)) ∧
    (∀ steps p es b els keys (k : KeyedPlace → Row Q), NamesRun N p steps es →
      Along N.c.tc N.val entry s act N.st p (.elems b els) →
      Follows (Matches N.c N.val entry act) r
        (fun row now => now = s ∧ ∃ q', Stands N.c.tc N.val entry s act N.st (p.extend es) q'.place ∧ row = k q')
        (withElement N.prm N.src act N.scope fuel (.range b els keys) steps k) s
        (moreReads (offsetReads N.kw N.c N.st) N.kw N.c N.st p es)) ∧
    (∀ step steps p es t i j a b h (k : KeyedPlace → Row Q), rangeEnds? step = some (a, b) →
      NamesOffset N a i → NamesOffset N b j → NamesRun N (p.extend [.range t i j]) steps es →
      RunOf N entry s act p step t i j h →
      Follows (Matches N.c N.val entry act) r
        (fun row now => now = s ∧ ∃ q', Stands N.c.tc N.val entry s act N.st (p.extend (.range t i j :: es)) q'.place ∧
          row = k q')
        (withRangeStep N.prm N.src act N.scope fuel h step steps k) s
        (moreReads (offsetReads N.kw N.c N.st) N.kw N.c N.st p (.range t i j :: es))) ∧
    (∀ name ks b key (k : Held → Row Q), measured? N.prm N.src (.node "place" ks) = none →
      NamesPlace N (.node "place" ks) ⟨.binding b, []⟩ →
      Follows (Matches N.c N.val entry act) r
        (fun row now => now = s ∧ ∃ v, s.get? (Place.binding act b) = some v ∧ row = k v)
        (withAtom N.prm N.src act N.scope fuel (.node name [.node "place" ks]) k) s
        [⟨.read, [bindingLoc b], false, none, some (.key key)⟩]) := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨fun a i k _ => ?_, fun m p k _ => ?_, fun steps p es q k _ _ => ?_, fun steps p es b els keys k _ _ => ?_,
      fun step steps p es t i j a b h k _ _ _ _ _ => ?_, fun name ks b key k _ _ => ?_⟩
    · rw [withAtom]
      exact .stop
    · rw [withPlace]
      exact .stop
    · rw [withSteps]
      exact .stop
    · rw [withElement]
      exact .stop
    · rw [withRangeStep]
      exact .stop
    · rw [withAtom]
      exact .stop
  | succ fuel ih =>
    obtain ⟨offsets, places, walks, elements, slices, wholes⟩ := ih
    refine ⟨fun a i k h => ?_, fun m p k h => ?_, fun steps p es q k h here => ?_, fun steps p es b els keys k h here => ?_,
      fun step steps p es t i j a b h k ends low high tail here => ?_, fun name ks b key k plain place => ?_⟩
    · cases h with
      | @literal name t v _ value num slot sym =>
        rw [withAtom, offset_literal slot sym]
        simp only [Tree.kids, value]
        exact .done ⟨rfl, v, num, rfl⟩
      | @named name b ks _ plain place slot sym word =>
        rw [withAtom_place plain, offset_variable slot sym]
        have all := (places _ _ (fun q => .read q.place k) place).append
          (L' := [⟨.read, [bindingLoc b], false, none, none⟩])
          (K' := fun row now => now = s ∧ ∃ n : Int, n.toNat = N.val i ∧ row = k (.owned (.int 64 false n)))
          fun row now at_ => by
            obtain ⟨rfl, q, stands, rfl⟩ := at_
            refine .read (by rw [readAt_straight straight]; exact stands.reads) fun v got => ?_
            rw [readAt_straight straight] at got
            obtain ⟨n, rfl, num⟩ := sup.word _ _ _ _ word stands got
            exact .done ⟨rfl, n, num, rfl⟩
        exact all
      | place plain place slot full word =>
        rw [withAtom_place plain, offset_composite formed slot]
        refine (places _ _ (fun q => .read q.place k) place).append fun row now at_ => ?_
        obtain ⟨rfl, q, stands, rfl⟩ := at_
        simp only [valueRead, full, Bool.false_eq_true, ↓reduceIte]
        refine .read (by rw [readAt_straight straight]; exact stands.reads) fun v got => ?_
        rw [readAt_straight straight] at got
        obtain ⟨n, rfl, num⟩ := sup.word _ _ _ _ word stands got
        exact .done ⟨rfl, n, num, rfl⟩
      | @measure name ks base p w n measured place slot full word =>
        rw [withAtom_word measured, offset_composite formed slot]
        have list : resolveAccesses N.kw N.c N.st (p.extend [.measure w]) = resolveAccesses N.kw N.c N.st p :=
          (resolveWith_snoc rfl place.ends).trans (List.append_nil _)
        rw [list]
        refine (places _ _ (fun q => .read (q.below [w]).place k) place).append fun row now at_ => ?_
        obtain ⟨rfl, q, stands, rfl⟩ := at_
        simp only [valueRead, full, Bool.false_eq_true, ↓reduceIte]
        have at_ := stands.below (e := .measure w) (i := w) (.inr (.inr rfl))
        refine .read (by rw [readAt_straight straight]; exact at_.reads) fun v got => ?_
        rw [readAt_straight straight] at got
        obtain ⟨n, rfl, num⟩ := sup.word _ _ _ _ word at_ got
        exact .done ⟨rfl, n, num, rfl⟩
      | @length name b ks base holder n measured direct held place ref slot omitted count =>
        rw [withAtom_length measured direct held, offset_composite formed slot]
        have list : resolveAccesses N.kw N.c N.st ⟨.binding b, [.deref, .measure Layout.len]⟩ =
            [⟨.read, [bindingLoc b], false, none, none⟩] :=
          (resolveWith_snoc (p := ⟨.binding b, [.deref]⟩) (e := .measure Layout.len) rfl
            (ends_snoc (p := ⟨.binding b, []⟩) (.inr rfl))).trans
            ((List.append_nil _).trans (resolveWith_deref ref))
        rw [list]
        simp only [valueRead, omitted, ↓reduceIte, List.append_nil]
        have all := (places _ _ (fun q => .read q.place (withCount k)) place).append
          (L' := [⟨.read, [bindingLoc b], false, none, none⟩])
          (K' := fun row now => now = s ∧ ∃ m : Int, m.toNat = N.val (.at n) ∧ row = k (.owned (.int 64 false m)))
          fun row now at_ => by
            obtain ⟨rfl, q, stands, rfl⟩ := at_
            refine .read (by rw [readAt_straight straight]; exact stands.reads) fun v got => ?_
            rw [readAt_straight straight, stands.at_binding] at got
            obtain ⟨from_, es, keys, rfl, num⟩ := sup.count _ _ _ count got
            exact .done ⟨rfl, es.length, num, rfl⟩
        exact all
      | @held name b x w p n saved found slot full word =>
        rw [withAtom, offset_composite formed slot]
        have list : resolveAccesses N.kw N.c N.st ⟨.binding b, []⟩ = [] := resolveWith_binding
        rw [list]
        simp only [Tree.kids, saved, found, valueRead, full, Bool.false_eq_true, ↓reduceIte, List.nil_append]
        have stands : Stands N.c.tc N.val entry s act N.st ⟨.binding b, []⟩ (Place.binding act b) := stands_binding
        refine .read (by rw [readAt_straight straight]; exact stands.reads) fun v got => ?_
        rw [readAt_straight straight] at got
        obtain ⟨n, rfl, num⟩ := sup.word _ _ _ _ word stands got
        exact .done ⟨rfl, n, num, rfl⟩
    · cases h with
      | @binding name b x steps es found tail =>
        rw [withPlace]
        simp only [Tree.kids, found]
        have list := tail.list (off := offsetReads N.kw N.c N.st) ends_root
        rw [resolveWith_binding, List.nil_append] at list
        have whole : resolveAccesses N.kw N.c N.st ⟨.binding b, es⟩ =
            moreReads (offsetReads N.kw N.c N.st) N.kw N.c N.st ⟨.binding b, []⟩ es := list
        rw [whole]
        exact walks _ _ _ _ k tail stands_binding
      | @constant name x v steps es free found tail =>
        rw [withPlace]
        simp only [Tree.kids, free, found]
        have list := tail.list (off := offsetReads N.kw N.c N.st) ends_root
        rw [resolveWith_constant, List.nil_append] at list
        have whole : resolveAccesses N.kw N.c N.st ⟨.constant x.text, es⟩ =
            moreReads (offsetReads N.kw N.c N.st) N.kw N.c N.st ⟨.constant x.text, []⟩ es := list
        rw [whole]
        exact walks _ _ _ _ k tail stands_constant
    · cases h with
      | nil =>
        rw [withSteps, extend_nil]
        exact .done ⟨rfl, q, here, rfl⟩
      | @field _ _ _ _ i rest es shape row root tail =>
        simp only [withSteps, shape, withField, root, row, Bool.false_eq_true, ↓reduceIte]
        rw [extend_cons]
        exact walks _ _ _ _ k tail (here.below (.inl rfl))
      | @payload _ _ _ _ _ _ v i rest es shape row tail =>
        simp only [withSteps, shape, row]
        rw [extend_cons]
        exact walks _ _ _ _ k tail (here.below (.inr (.inl ⟨v, rfl⟩)))
      | @index _ _ br an ak more t i rest es shape single key row whole flat one slot offset tail =>
        simp only [withSteps, shape, single, key, row, Bool.false_eq_true, ↓reduceIte]
        rw [extend_cons]
        show Follows _ _ _ _ _ ((offsetReads N.kw N.c N.st i ++ _) ++ _)
        rw [List.append_assoc]
        refine (offsets _ _ _ offset).append fun row' now at_ => ?_
        obtain ⟨rfl, n, num, rfl⟩ := at_
        obtain ⟨len, hd, cp, desc, below, fits⟩ := sup.room _ _ _ _ slot here
        show Follows _ _ _ (withSlot (N.c.tc.subscript t) q.place n.toNat fun q' =>
          withSteps N.prm N.src act N.scope fuel { place := q', keys := q.keys } rest k) _ _
        rw [num]
        refine (here.subscript (k := fun q' => withSteps N.prm N.src act N.scope fuel { place := q', keys := q.keys } rest k)
          straight sup.kept desc below fits whole flat one).append fun row' now at_ => ?_
        obtain ⟨rfl, q', rfl, next⟩ := at_
        exact walks _ _ _ _ k tail next
      | @deref b _ up rest es shape ref through tail =>
        simp only [withSteps, shape]
        rw [here.at_binding]
        refine .read (by rw [readAt_straight straight]; exact (stands_binding (st := N.st)).reads) fun v got => ?_
        rw [readAt_straight straight] at got
        obtain ⟨q', keys, rfl, next⟩ := sup.leads _ _ through got
        exact walks _ _ _ ⟨q', _⟩ k tail next
      | @run b _ up rest es shape ref runs tail =>
        simp only [withSteps, shape]
        rw [here.at_binding]
        refine .read (by rw [readAt_straight straight]; exact (stands_binding (st := N.st)).reads) fun v got => ?_
        rw [readAt_straight straight] at got
        obtain ⟨from_, els, keys, rfl, plain, next⟩ := sup.runs _ _ runs got
        cases tail with
        | @element _ s' br ak more t i rest es shape' single silent offset tail =>
          have word : hasNode s'.kids "range_tail" = false := by
            rw [shape']
            exact single
          simp only [word, Bool.false_eq_true, ↓reduceIte]
          exact elements _ _ _ _ _ _ k (.element shape' single silent offset tail) next
        | @slice _ s' a b' t lo hi rest es ranged ends silent low high tail =>
          simp only [ranged, ↓reduceIte]
          exact slices _ _ _ _ _ _ _ _ _ _ k ends low high tail (.run plain silent next)
      | @slice _ _ a b br an ak more t lo hi rest es shape ranged ends row whole flat one span low high tail =>
        simp only [withSteps, shape, ranged, ↓reduceIte]
        exact slices _ _ _ _ _ _ _ _ _ _ k ends low high tail (.storage row whole flat one span here)
      | @key _ _ br name b ks more i rest es shape single key plain place sym bytes tail =>
        simp only [withSteps, shape, single, key, Bool.false_eq_true, ↓reduceIte]
        rw [extend_cons]
        show Follows _ _ _ _ _ (keyAccesses N.kw N.c.body N.st i ++ _)
        unfold keyAccesses
        rw [sym]
        refine (wholes name ks b ⟨b, i, none⟩ _ plain place).append (L' := _) fun row' now at_ => ?_
        obtain ⟨rfl, v, got, rfl⟩ := at_
        obtain ⟨from_, els, keys, rfl, count, along, entry_⟩ := sup.bytes _ _ _ _ bytes got
        refine (Follows.bytes (K := fun row u => u = now ∧ ∃ key, HoldsBytes now els key ∧
            row = withSteps N.prm N.src act N.scope fuel { q with place := q.place.entry key } rest k)
          straight (by simp [count]) (fun n p' sa at_ listed => ?_) fun key holds => ⟨rfl, key, holds, rfl⟩).append
          fun row' now at_ => ?_
        · obtain ⟨m, _, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? listed)
          unfold Matches
          rw [readAt_straight straight]
          exact along.reads (List.mem_of_getElem? at_)
        · obtain ⟨rfl, key, holds, rfl⟩ := at_
          exact walks _ _ _ _ k tail (entry_ _ _ here holds)
    · cases h with
      | @element _ s' br ak more t i rest es shape single silent offset tail =>
        rw [withElement]
        simp only [shape, single, Tree.prod, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        show Follows _ _ _ _ _ ((offsetReads N.kw N.c N.st i ++ _) ++ _)
        rw [silent, extend_cons]
        simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
        refine (offsets _ _ _ offset).append fun row' now at_ => ?_
        obtain ⟨rfl, n, num, rfl⟩ := at_
        cases hit : els[n.toNat]? with
        | none =>
          simp only [derefStep, hit, Option.map_none]
          exact .stop
        | some q' =>
          simp only [derefStep, hit, Option.map_some]
          exact walks _ _ _ ⟨q', _⟩ k tail (here.element (num ▸ hit))
      | @slice _ s' a b' t lo hi rest es ranged ends silent low high tail =>
        rw [withElement]
        split
        · next l head_ more kids =>
          split
          · exact .stop
          · next atom_ =>
            split
            · exact .stop
            · next single =>
              have name : head_.prod = "atom" := by simpa using atom_
              rw [kids] at ranged
              unfold hasNode at ranged single
              rw [List.any_cons, List.any_cons, name] at ranged
              exact (single ranged).elim
        · exact .stop
    · rw [withRangeStep, ends]
      dsimp only
      rw [extend_cons]
      show Follows _ _ _ _ _ (((offsetReads N.kw N.c N.st i ++ offsetReads N.kw N.c N.st j) ++ _) ++ _)
      rw [List.append_assoc, List.append_assoc]
      refine (offsets _ _ _ low).append fun row' now at_ => ?_
      obtain ⟨rfl, lo, numLo, rfl⟩ := at_
      refine (offsets _ _ _ high).append fun row' now at_ => ?_
      obtain ⟨rfl, hi, numHi, rfl⟩ := at_
      cases here with
      | @storage q keys row whole flat one span here =>
        obtain ⟨len, hd, cp, desc, bound, fits⟩ := sup.span _ _ _ _ _ span here
        rw [row]
        refine (here.sliced numLo numHi straight sup.kept desc bound fits whole flat one).append fun row' now at_ => ?_
        obtain ⟨rfl, from_, els, rfl, next⟩ := at_
        exact elements _ _ _ _ _ _ k tail next
      | @run from_ els keys plain silent here =>
        rw [silent]
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine (Follows.rerun (K := fun row u => u = now ∧ ∃ b es, row = withElement N.prm N.src act N.scope fuel
            (.range b es keys) steps k ∧ Along N.c.tc N.val entry now act N.st (p.extend [.range t i j]) (.elems b es))
          fun order bound => ?_).append fun row' now at_ => ?_
        · rw [numLo, numHi] at order
          rw [numHi] at bound
          rw [numLo, numHi]
          exact ⟨rfl, _, _, rfl, here.slice plain order bound⟩
        · obtain ⟨rfl, from_, els, rfl, next⟩ := at_
          exact elements _ _ _ _ _ _ k tail next
    · rw [withAtom_place plain]
      have all := (places _ _ (fun q => .read q.place k) place).append
        (L' := [⟨.read, [bindingLoc b], false, none, some (.key key)⟩])
        (K' := fun row now => now = s ∧ ∃ v, s.get? (Place.binding act b) = some v ∧ row = k v)
        fun row now at_ => by
          obtain ⟨rfl, q, stands, rfl⟩ := at_
          refine .read (by
            rw [readAt_straight straight]
            exact stands.along.reads (List.mem_singleton.mpr rfl)) fun v got => ?_
          rw [readAt_straight straight, stands.at_binding] at got
          exact .done ⟨rfl, v, got, rfl⟩
      exact all

/-- A place read by value, whatever its subscripts hold: the row makes the
accesses its leaf lists, and goes on with the value found there. -/
theorem NamesPlace.copies {name : String} {ks : List Tree} {p : RPlace Ty} {fuel : Nat} {k : Held → Row Q}
    (h : NamesPlace N (.node "place" ks) p) (formed : N.c.body.offsetsFormed = true) (straight : r.redirect = [])
    (sup : Supplies N entry s act) (plain : measured? N.prm N.src (.node "place" ks) = none)
    (full : lengthOmitted N.kw N.c p = false) :
    Follows (Matches N.c N.val entry act) r
      (fun row now => now = s ∧ ∃ q v, Stands N.c.tc N.val entry s act N.st p q ∧ s.get? q = some v ∧ row = k v)
      (withAtom N.prm N.src act N.scope fuel (.node name [.node "place" ks]) k) s
      (leafAccesses N.kw N.c N.st (.use p .bare)) := by
  cases fuel with
  | zero =>
    rw [withAtom]
    exact .stop
  | succ fuel =>
    rw [withAtom_place plain]
    simp only [leafAccesses, valueRead, full, Bool.false_eq_true, ↓reduceIte]
    refine ((names_follow formed straight sup fuel).2.1 _ _ (fun q => .read q.place k) h).append fun row now at_ => ?_
    obtain ⟨rfl, q, stands, rfl⟩ := at_
    refine .read (by rw [readAt_straight straight]; exact stands.reads) fun v got => ?_
    rw [readAt_straight straight] at got
    exact .done ⟨rfl, q.place, v, stands, got, rfl⟩

end

#print axioms NamesSteps.list
#print axioms names_follow
#print axioms NamesPlace.copies

end Kernel.ReadBodies

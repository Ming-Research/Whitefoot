module

public import Whitefoot.ReadBodies.PlaceCuts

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
`Supplies` gives the words an offset reads, the descriptor a subscript selects
by and the reference a variable holds.
-/

@[expose] public section

namespace Kernel.ReadBodies

variable {Ty Q : Type}

/-- What a place of a node is read with: the row's tables, the body's records
and the state its event is judged in. The predicates are the questions the
place asks of the store: a slot taken of a place, a word read at a place for a
symbol, the length of the run a variable names, and a variable read through. -/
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

/-- The list of the whole place is that of its steps, in their order. -/
theorem NamesSteps.list {off : Sym → List (SAccess Ty)} (h : NamesSteps N p steps es) (ends : Ends p) :
    resolveWith off N.kw N.c N.st (p.extend es) =
      resolveWith off N.kw N.c N.st p ++ moreReads off N.kw N.c N.st p es := by
  induction steps generalizing p es with
  | nil =>
    cases h
    rw [extend_nil, moreReads, List.append_nil]
  | cons s rest ih =>
    cases h with
    | field _ _ _ tail =>
      rw [extend_cons, ih tail (ends_snoc (.inl rfl)), resolveWith_snoc rfl ends, List.append_assoc]
      rfl
    | payload _ _ tail =>
      rw [extend_cons, ih tail (ends_snoc (.inl rfl)), resolveWith_snoc rfl ends, List.append_assoc]
      rfl
    | index _ _ _ _ _ _ _ _ _ tail =>
      rw [extend_cons, ih tail (ends_snoc (.inl rfl)), resolveWith_snoc rfl ends, List.append_assoc]
      rfl
    | @deref b _ _ _ es _ ref _ tail =>
      have whole := ih (p := ⟨.binding b, [.deref]⟩) (es := es) tail (ends_snoc (p := ⟨.binding b, []⟩) (.inr rfl))
      rw [resolveWith_deref ref] at whole
      exact whole

theorem NamesSteps.ends (h : NamesSteps N p steps es) (ends : Ends p) : Ends (p.extend es) := by
  induction steps generalizing p es with
  | nil =>
    cases h
    rwa [extend_nil]
  | cons s rest ih =>
    cases h with
    | field _ _ _ tail => exact extend_cons ▸ ih tail (ends_snoc (.inl rfl))
    | payload _ _ tail => exact extend_cons ▸ ih tail (ends_snoc (.inl rfl))
    | index _ _ _ _ _ _ _ _ _ tail => exact extend_cons ▸ ih tail (ends_snoc (.inl rfl))
    | @deref b _ _ _ es _ _ _ tail =>
      exact ih (p := ⟨.binding b, [.deref]⟩) (es := es) tail (ends_snoc (p := ⟨.binding b, []⟩) (.inr rfl))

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
        (moreReads (offsetReads N.kw N.c N.st) N.kw N.c N.st p es)) := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨fun a i k _ => ?_, fun m p k _ => ?_, fun steps p es q k _ _ => ?_⟩
    · rw [withAtom]
      exact .stop
    · rw [withPlace]
      exact .stop
    · rw [withSteps]
      exact .stop
  | succ fuel ih =>
    obtain ⟨offsets, places, walks⟩ := ih
    refine ⟨fun a i k h => ?_, fun m p k h => ?_, fun steps p es q k h here => ?_⟩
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

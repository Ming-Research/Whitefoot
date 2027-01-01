module

public import Whitefoot.TypingStatements
public import Whitefoot.OwnProofs.OffsetReads

/-! # The widths of an ordered access list

The relation compares whole accesses, including their locations. Only
the single byte marker of each source occurrence can change its length.
-/

@[expose] public section

namespace Kernel
variable {T : Type} {kw : KeyWidths}

inductive AccessBlocks (kw : KeyWidths) : List (SAccess T) → List (SAccess T) → Prop where
  | nil : AccessBlocks kw [] []
  | plain (a : SAccess T) (h : ∀ r, a.subject = some (.key r) → r.byte = none) :
      AccessBlocks kw [a] [a]
  | bytes (x : Option String) (i : Sym) (ls : List (Loc T)) :
      AccessBlocks kw [KeyFormation.byteAccess x i ls 0]
        ((List.range (kw i)).map (KeyFormation.byteAccess x i ls))
  | append {a b c d} : AccessBlocks kw a b → AccessBlocks kw c d → AccessBlocks kw (a ++ c) (b ++ d)

namespace AccessBlocks

theorem flatMap {α : Type} {xs : List α} {f g : α → List (SAccess T)}
    (each : ∀ x, AccessBlocks kw (f x) (g x)) : AccessBlocks kw (xs.flatMap f) (xs.flatMap g) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .append (each x) ih

theorem cons {a : SAccess T} {xs ys} (h : ∀ r, a.subject = some (.key r) → r.byte = none)
    (tail : AccessBlocks kw xs ys) : AccessBlocks kw (a :: xs) (a :: ys) :=
  .append (.plain a h) tail

theorem map {α : Type} {xs : List α} {f : α → SAccess T}
    (each : ∀ x r, (f x).subject = some (.key r) → r.byte = none) :
    AccessBlocks kw (xs.map f) (xs.map f) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (each x) ih

theorem saved (b : Body T) (st : AState T) (i : Sym) :
    AccessBlocks kw (keyAccesses ⟨sourceWidths, false⟩ b st i) (keyAccesses ⟨kw, false⟩ b st i) := by
  unfold keyAccesses
  split
  · rename_i x _
    exact .cons (by intro r eq; cases eq; rfl) (.bytes (some x) i (resolve st (keyPlace x)))
  · exact .nil

private theorem sym (b : Body T) (i : Sym) : AccessBlocks kw (symRead b i) (symRead b i) := by
  unfold symRead
  split
  · exact .plain _ (fun _ => nofun)
  · exact .nil

/-- The walk of a written place keeps the relation of its operands. -/
theorem walk {offset offset' nested nested' : Sym → List (SAccess T)}
    (offsets : ∀ i, AccessBlocks kw (offset i) (offset' i)) (inner : ∀ i, AccessBlocks kw (nested i) (nested' i))
    (c : Ctx T) (st : AState T) (p : RPlace T) :
    AccessBlocks kw (resolveWith offset nested ⟨sourceWidths, false⟩ c st p)
      (resolveWith offset' nested' ⟨kw, false⟩ c st p) := by
  unfold resolveWith
  generalize writtenSteps c p = w
  obtain ⟨d, ss⟩ := w
  dsimp only
  refine .append ?_ (.flatMap fun n => ?_)
  · split <;> first | exact .nil | exact .plain _ (fun _ => nofun)
  · split
    all_goals
      repeat' first
        | exact offsets _
        | exact inner _
        | exact saved _ _ _
        | exact .nil
        | apply AccessBlocks.append
        | refine AccessBlocks.cons (fun _ => nofun) ?_
        | split

theorem value (c : Ctx T) (st : AState T) (p : RPlace T) :
    AccessBlocks kw (valueRead ⟨sourceWidths, false⟩ c st p) (valueRead ⟨kw, false⟩ c st p) := by
  unfold valueRead lengthOmitted
  simp only
  split
  · exact .nil
  · exact .plain _ (fun _ => nofun)

theorem operand (c : Ctx T) (st : AState T) (i : Sym) (p : RPlace T) :
    AccessBlocks kw (operandRead ⟨sourceWidths, false⟩ c st i p) (operandRead ⟨kw, false⟩ c st i p) := by
  have same : keyByte st i p = KeyFormation.byteAccess none i (resolve st p) := by
    funext n
    rfl
  cases range : p.formsRange with
  | true =>
    simp only [operandRead, range, ↓reduceIte, same]
    exact .bytes none i (resolve st p)
  | false =>
    simp only [operandRead, range, Bool.false_eq_true, ↓reduceIte]
    exact value c st p

/-- The accesses of an operand, those of its own operands included. -/
theorem nested (c : Ctx T) (st : AState T) (i : Sym) :
    AccessBlocks kw (nestedReads c st i ⟨sourceWidths, false⟩) (nestedReads c st i ⟨kw, false⟩) := by
  refine nestedReads_induct (c := c) (st := st)
    (fun f => AccessBlocks kw (f ⟨sourceWidths, false⟩) (f ⟨kw, false⟩)) .nil ?_ i
  intro j p child ih
  exact .append (walk (fun i => .append (sym c.body i) (ih i)) ih c st p) (operand c st j p)

theorem resolution (c : Ctx T) (st : AState T) (p : RPlace T) :
    AccessBlocks kw (resolveAccesses ⟨sourceWidths, false⟩ c st p) (resolveAccesses ⟨kw, false⟩ c st p) :=
  walk (fun i => .append (sym c.body i) (nested c st i)) (nested c st) c st p

theorem leaf (c : Ctx T) (st : AState T) (l : Leaf T) :
    AccessBlocks kw (leafAccesses ⟨sourceWidths, false⟩ c st l) (leafAccesses ⟨kw, false⟩ c st l) := by
  cases l with
  | lit => exact .nil
  | use p m =>
    cases m
    · exact .append (resolution c st p) (value c st p)
    · exact .append (resolution c st p) (.plain _ (fun _ => nofun))

variable [DecidableEq T]

theorem event (c : Ctx T) (st : AState T) (k : Nat) (e : Ev T) :
    AccessBlocks kw (evAccesses ⟨sourceWidths, false⟩ c st k e) (evAccesses ⟨kw, false⟩ c st k e) := by
  cases e <;> simp only [evAccesses]
  all_goals
    repeat' first
      | exact leaf _ _ _
      | exact resolution _ _ _
      | exact value _ _ _
      | exact .nil
      | apply AccessBlocks.append
      | (apply AccessBlocks.flatMap; intro x; try dsimp only)
      | exact .map (fun _ _ => nofun)
      | refine AccessBlocks.cons (fun _ => nofun) ?_
      | split

theorem node (c : Ctx T) (st : AState T) (es : List (Ev T)) (k : Nat) :
    AccessBlocks kw (nodeAccessesFrom ⟨sourceWidths, false⟩ c k st es)
      (nodeAccessesFrom ⟨kw, false⟩ c k st es) := by
  induction es generalizing k st with
  | nil => exact .nil
  | cons e es ih => exact .append (event c st k e) (ih _ _)

theorem guard (c : Ctx T) (st : AState T) (n : Node T) :
    AccessBlocks kw (guardReads ⟨sourceWidths, false⟩ c st n) (guardReads ⟨kw, false⟩ c st n) := by
  unfold guardReads
  split
  · rename_i e _
    cases e <;> first | exact .nil | exact .flatMap fun p => .append (resolution c _ p) (value c _ p)
  · exact .nil

omit [DecidableEq T] in
private theorem binding (c : Ctx T) (runs : String → Option Bool) (x : String) :
    bindingKind c.body runs x ≠ some .keyByte := by
  simp only [bindingKind]
  cases c.body.decl? x with
  | none => nofun
  | some d =>
    obtain ⟨t, m⟩ := d
    cases m <;> cases runs x <;> simp

private theorem ordinary (c : Ctx T) (runs : String → Option Bool) (a : SAccess T)
    (h : ∀ r, a.subject = some (.key r) → r.byte = none) :
    accessKind c runs a ≠ some .keyByte ∧ keySymbols [a] = [] := by
  constructor
  · unfold accessKind
    split
    · split
      · exact binding _ _ _
      · split
        · nofun
        · simp
    · cases e : a.subject with
      | none => split <;> first | exact binding _ _ _ | contradiction | simp_all
      | some subj =>
        cases subj with
        | word => nofun
        | preparation _ => split <;> first | exact binding _ _ _ | contradiction | simp_all
        | key r =>
          obtain ⟨x, i, b⟩ := r
          have no : b = none := h _ e
          subst b
          split <;> first | exact binding _ _ _ | contradiction | simp_all
  · cases e : a.subject with
    | none => simp [keySymbols, e]
    | some subj =>
      cases subj with
      | word => simp [keySymbols, e]
      | preparation _ => simp [keySymbols, e]
      | key r =>
        obtain ⟨x, i, b⟩ := r
        have no : b = none := h _ e
        subst b
        simp [keySymbols, e]

theorem suffix (c : Ctx T) (runs : String → Option Bool) {xs ys : List (SAccess T)}
    (h : AccessBlocks kw xs ys) (tail : Tape T) (ns : List Nat) :
    expandBlocks (tapeOf c runs xs ++ tail) ((keySymbols xs).map kw ++ ns) =
      (expandBlocks tail ns).map (tapeOf c runs ys ++ ·) := by
  induction h generalizing tail ns with
  | nil => simp [tapeOf, keySymbols]
  | plain a h =>
    obtain ⟨ne, empty⟩ := ordinary c runs a h
    rw [empty, List.map_nil, List.nil_append]
    simp only [tapeOf, List.filter_cons, List.filter_nil]
    split
    · simp only [List.map_cons, List.map_nil, List.singleton_append]
      cases e : accessKind c runs a with
      | none => rfl
      | some k => cases k <;> first | rfl | exact absurd e ne
    · simp
  | bytes x i ls =>
    have block : ∀ l : List Nat, tapeOf c runs (l.map (KeyFormation.byteAccess x i ls)) =
        List.replicate l.length (some .keyByte) := by
      intro l
      induction l with
      | nil => rfl
      | cons n l ih =>
        rw [List.length_cons, List.replicate_succ, ← ih]
        rfl
    rw [block, List.length_range]
    rfl
  | @append a b d e _ _ left right =>
    have tape (x y : List (SAccess T)) : tapeOf c runs (x ++ y) =
        tapeOf c runs x ++ tapeOf c runs y := by simp [tapeOf]
    have symbols : keySymbols (a ++ d) = keySymbols a ++ keySymbols d := by simp [keySymbols]
    rw [tape, tape, List.append_assoc, symbols, List.map_append,
      List.append_assoc]
    rw [left, right]
    cases expandBlocks tail ns <;> simp

theorem expands (c : Ctx T) (runs : String → Option Bool) {xs ys : List (SAccess T)}
    (h : AccessBlocks kw xs ys) :
    expandBlocks (tapeOf c runs xs) ((keySymbols xs).map kw) = some (tapeOf c runs ys) := by
  simpa only [List.append_nil, expandBlocks, Option.map_some] using h.suffix c runs [] []

theorem nodeTape_expands (c : Ctx T) (runs : String → Option Bool) (st : AState T) (n : Node T) :
    expandBlocks (nodeTape sourceWidths c runs st n)
      ((keySymbols (nodeAccesses ⟨sourceWidths, false⟩ c st n.evs)).map kw) =
        some (nodeTape kw c runs st n) :=
  (node c st n.evs 0).expands c runs

theorem guardTape_expands (c : Ctx T) (runs : String → Option Bool) (st : AState T) (n : Node T) :
    expandBlocks (guardTape sourceWidths c runs st n)
      ((keySymbols (guardReads ⟨sourceWidths, false⟩ c st n)).map kw) =
        some (guardTape kw c runs st n) :=
  (guard c st n).expands c runs

/-- The expansion field follows from the ordered access lists and the
capture correspondence. This construction does not require any assumption
about the types of the values returned by the machine. -/
theorem aligned {origins : KeyOrigins} {m : Machine SourcePt} {f : Frame SourcePt}
    {fn : Nat} {guarded : Bool} {r : StrandReach} {c : Ctx T} {runs : String → Option Bool}
    {source actual : List (SAccess T)} {sites : List KeySite} {inputs : List (Access × Held)}
    (ordered : AccessBlocks kw source actual)
    (capture : ∀ n block, (n, block) ∈ KeySite.formations f.point f.act (inputs.map Prod.snd) sites [] →
      let syms := keySymbols source
      let captures := (origins.captures fn).filter fun e => syms.contains e.1
      block.prefixReads r (((inputs.drop n).take block.places.length).map Prod.fst) ∧
      ∃ i x locs tail, syms[block.ordinal]? = some i ∧
        captures[block.ordinal]? = some (i, block.point.pos, block.point.phase, block.operand) ∧
        origins.rangeAt m f guarded n i = some (.range block.base block.places block.selectors) ∧
        kw i = block.places.length ∧
        ((actual.filter (·.kind != .write)).drop n) = block.expansion x i locs ++ tail) :
    KeysAligned origins m f fn guarded r c runs kw source actual sites inputs := by
  refine ⟨⟨ordered.expands c runs, ?_⟩, ?_⟩
  · intro n block mem
    obtain ⟨_, i, _, _, _, sym, _, _, width, _⟩ := capture n block mem
    rw [List.getElem?_map, sym, Option.map_some, width]
  · intro n block mem
    obtain ⟨reads, i, x, ls, tail, sym, at_, places, width, bytes⟩ := capture n block mem
    exact ⟨⟨i, at_, places, width⟩, reads, i, x, ls, tail, sym, at_, bytes⟩

end AccessBlocks

namespace KeyFormation

/-- The walk of a place consults its operands only at the captures of its steps. -/
theorem walk_congr {offset offset' nested nested' : Sym → List (SAccess T)} {widths : ReadWidths}
    {c : Ctx T} {st : AState T} {p : RPlace T}
    (same : ∀ i ∈ p.steps.flatMap StepR.syms, offset i = offset' i ∧ nested i = nested' i) :
    resolveWith offset nested widths c st p = resolveWith offset' nested' widths c st p := by
  unfold resolveWith
  generalize hw : writtenSteps c p = w
  obtain ⟨d, written⟩ := w
  dsimp only
  congr 1
  congr 1
  funext n
  cases hs : written[n]? with
  | none => rfl
  | some s =>
    have ms : s ∈ p.steps := PlaceReads.written_sub (c := c) (by rw [hw]; exact List.mem_of_getElem? hs)
    have here (i : Sym) (hi : i ∈ s.syms) := same i (List.mem_flatMap.mpr ⟨s, ms, hi⟩)
    cases s with
    | index _ i | segment _ i | page _ i => simp only [(here i (by simp [StepR.syms])).1]
    | range _ i j =>
      simp only [(here i (by simp [StepR.syms])).1, (here j (by simp [StepR.syms])).1]
    | key i => simp only [(here i (by simp [StepR.syms])).2]
    | _ => rfl

/-- A range written as a key resolves its own place from the operands
before it, then reads the selected bytes [OP-4]. It reads no reference
variable of its own, and an empty range reads no byte. -/
theorem direct_expansion (block : KeyFormation) (c : Ctx T) (st : AState T) (n : Nat) (p : RPlace T)
    (sp : Spell) (kw : KeyWidths) (formed : c.body.offsetsFormed = true)
    (slot : c.body.offset? (.at n) = some (p, sp)) (range : p.formsRange = true)
    (width : kw (.at n) = block.places.length) :
    nestedReads c st (.at n) ⟨kw, false⟩ =
      resolveAccesses ⟨kw, false⟩ c st p ++ block.expansion none (.at n) (resolve st p) := by
  have bytes : operandRead ⟨kw, false⟩ c st (.at n) p = block.expansion none (.at n) (resolve st p) := by
    simp only [operandRead, range, ↓reduceIte, expansion, width]
    exact List.map_congr_left fun _ _ => rfl
  rw [← bytes]
  unfold nestedReads
  rw [Body.foldOffset]
  simp only [slot]
  congr 1
  unfold resolveAccesses
  apply walk_congr
  intro i hi
  cases i with
  | header l h r q e =>
    have none_ : nestedReads c st (.header l h r q e) ⟨kw, false⟩ = [] := by
      unfold nestedReads
      rw [Body.foldOffset]
    exact ⟨by rw [offsetReads, none_], none_.symm⟩
  | «at» m =>
    have lt := OffsetReads.dependency_lt formed slot hi
    simp only [dite_eq_left lt]
    exact ⟨rfl, rfl⟩

end KeyFormation
end Kernel

namespace Kernel.AccessBlocks
variable {T : Type} {kw : KeyWidths}

theorem exact_list {xs ys : List (SAccess T)} (ordered : AccessBlocks kw xs ys) :
    ys = xs.flatMap (materialize kw) := by
  induction ordered with
  | nil => rfl
  | plain a ok =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    unfold materialize
    split
    · rename_i x i n h
      cases ok _ h
    · rfl
  | bytes x i ls =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  | append _ _ left right => rw [left, right, List.flatMap_append]

/-- The machine offset is the number of reads before this source
occurrence. Its entire byte suffix then follows from the source alone. -/
theorem alignedAt [DecidableEq T] {origins : KeyOrigins} {m : Machine SourcePt}
    {f : Frame SourcePt} {fn : Nat} {guarded : Bool} {r : StrandReach}
    {c : Ctx T} {runs : String → Option Bool} {source actual : List (SAccess T)}
    {sites : List KeySite} {inputs : List (Access × Held)}
    (ordered : AccessBlocks kw source actual)
    (capture : KeyCaptures origins m f fn guarded r kw source sites inputs) :
    KeysAligned origins m f fn guarded r c runs kw source actual sites inputs := by
  apply ordered.aligned
  intro n block mem
  obtain ⟨reads, i, x, ls, pre, post, src, ord, off, hit, range, width⟩ := capture n block mem
  refine ⟨reads, i, x, ls, (post.flatMap (materialize kw)).filter (·.kind != .write),
    ?_, hit, range, width, ?_⟩
  · have eq : keySymbols source = keySymbols pre ++ i :: keySymbols post := by
      rw [src, keySymbols, List.filterMap_append]
      rfl
    rw [eq, ord, List.getElem?_append_right (by omega), Nat.sub_self]
    rfl
  · have bytes : materialize kw (KeyFormation.byteAccess x i ls 0) = block.expansion x i ls := by
      unfold KeyFormation.expansion
      rw [← width]
      rfl
    have keep : (block.expansion x i ls).filter (·.kind != .write) = block.expansion x i ls := by
      apply List.filter_eq_self.mpr
      intro a ha
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
      rfl
    rw [ordered.exact_list, src, List.flatMap_append, List.flatMap_cons, bytes,
      List.filter_append, List.filter_append, keep, off, List.drop_left]

end Kernel.AccessBlocks

namespace Kernel.KeySite

/-- A stop leaves a prefix of the journal. Every reached block, including
an empty one, has exactly the ordinal and operand of that occurrence. -/
theorem occurrence {pt : SourcePt} {act : ActId} {answers : List Held}
    {sites : List KeySite} {prior : List (Nat × Nat)} {j n : Nat} {b : KeyFormation}
    (found : (formations pt act answers sites prior)[j]? = some (n,b)) :
    b.ordinal = prior.length + j ∧ b.point = pt ∧
      ∃ s, sites[j]? = some s ∧ b.operand = s.operand := by
  induction sites generalizing prior j with
  | nil => simp [formations] at found
  | cons site rest ih =>
    rw [formations] at found
    split at found
    · simp at found
    · rename_i block made
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at found
        obtain ⟨_, rfl⟩ := found
        unfold formation at made
        obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.mp made
        obtain ⟨v, _, made⟩ := Option.bind_eq_some_iff.mp made
        cases v <;> cases made
        exact ⟨rfl, rfl, site, rfl, rfl⟩
      | succ j =>
        rw [List.getElem?_cons_succ] at found
        obtain ⟨ord, point, s, here, op⟩ := ih found
        refine ⟨?_, point, s, here, op⟩
        simp only [List.length_append, List.length_singleton] at ord
        omega

end Kernel.KeySite

namespace Kernel

/-- The node and guard expansions follow from ownership resolution. Only
the correspondence of the reached captures is required from the source. -/
theorem keysFollowTheirNode_of {T : Type} [DecidableEq T] {b : Started SiteCode} {env : Env}
    {tc : TypeCells T} {pr : Nat → Nat → Query T → Bool} {bodies : OwnProgram T}
    {nodeOf : SourcePt → Option (Nat × Nat)} {types : SourceTypes T}
    {val : Machine SourcePt → Frame SourcePt → Valuation} {origins : KeyOrigins}
    (captures : CapturesFollowTheirNode b env tc pr bodies nodeOf types val origins) :
    KeysFollowTheirNode b env tc pr bodies nodeOf types val origins := by
  intro m s x f fs fn j c a node reach live strand active pending frames point found
  obtain ⟨rows, guards⟩ := captures m s x f fs fn j c a node reach live strand active pending frames point found
  constructor
  · intro run
    have ordered := AccessBlocks.node (kw := (keyWidths (val m f)).key) c a node.evs 0
    exact ⟨ordered.alignedAt (rows run).1, fun k eq => ordered.alignedAt ((rows run).2 k eq)⟩
  · intro o h seen next mode ready free
    exact (AccessBlocks.guard (kw := (keyWidths (val m f)).key) c a node).alignedAt
      (guards o h seen next mode ready free)

end Kernel

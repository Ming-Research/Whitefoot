import Std

namespace TerminationResearch

variable {C F S R : Type}

inductive Wait where
  | host | atomic | join
  deriving DecidableEq

inductive Cmd (F S : Type) where
  | done
  | update (change : S → S)
  | seq (first thenDo : Cmd F S)
  | branch (test : S → Bool) (yes no : Cmd F S)
  | loop (test : S → Bool) (body : Cmd F S)
  | call (callee : F) (actual : S → S)
  | await (reason : Wait)
  | atomic (guard : Cmd F S) (ready : S → Bool) (body : Cmd F S)

abbrev Config (F S : Type) := Cmd F S × S
abbrev Outcomes (S : Type) := Wait → S → Option S

def spin {F S : Type} : Cmd F S := .loop (fun _ => true) .done

/-- A step reads no ranking evidence. An atomic grant represents successful
acquisition. Guard attempts before the grant are separate finite regions. -/
def step (body : F → Cmd F S) (resume : Outcomes S) :
    Cmd F S → S → Option (Config F S)
  | .done, _ => none
  | .update change, s => some (.done, change s)
  | .seq .done b, s => some (b, s)
  | .seq a b, s => (step body resume a s).map fun (a', s') => (.seq a' b, s')
  | .branch test yes no, s => some ((if test s then yes else no), s)
  | .loop test b, s =>
      some ((if test s then .seq b (.loop test b) else .done), s)
  | .call f actual, s => some (body f, actual s)
  | .await reason, s => (resume reason s).map fun s' => (.done, s')
  | .atomic guard ready block, s =>
      some (.seq (.await .atomic) (.seq guard (.branch ready block (.atomic guard ready block))), s)

def advance (body : F → Cmd F S) (resume : Outcomes S)
    (config : Config F S) : Option (Config F S) :=
  step body resume config.1 config.2

inductive Steps (next : C → Option C) : C → C → Prop where
  | refl (start : C) : Steps next start start
  | more : next start = some middle → Steps next middle finish → Steps next start finish

theorem Steps.trans (left : Steps next a b) (right : Steps next b c) :
    Steps next a c := by
  induction left with
  | refl => exact right
  | more h _ ih => exact .more h (ih right)

theorem Steps.excludesInfinite {next : C → Option C}
    (path : Steps next a b) (halt : next b = none) :
    ¬ ∃ trace : Nat → C, trace 0 = a ∧ ∀ i, next (trace i) = some (trace (i + 1)) := by
  induction path with
  | refl =>
      rintro ⟨trace, start, moves⟩
      have first := moves 0
      rw [start, halt] at first
      contradiction
  | more move _ ih =>
      rintro ⟨trace, start, moves⟩
      apply ih halt
      refine ⟨fun i => trace (i + 1), ?_, fun i => moves (i + 1)⟩
      have first := moves 0
      rw [start, move] at first
      exact (Option.some.inj first).symm

def Finishes (body : F → Cmd F S) (resume : Outcomes S) (c : Cmd F S) (a b : S) : Prop :=
  Steps (advance body resume) (c, a) (.done, b)

theorem finishesSeq {body : F → Cmd F S} {resume : Outcomes S}
    (first : Finishes body resume a s t)
    (second : Finishes body resume b t u) :
    Finishes body resume (.seq a b) s u := by
  have lift (start finish : Config F S)
      (h : Steps (advance body resume) start finish) :
      Steps (advance body resume) (.seq start.1 b, start.2) (.seq finish.1 b, finish.2) := by
    induction h with
    | refl => exact .refl _
    | @more start mid endPoint move _ ih =>
        apply Steps.more _ ih
        obtain ⟨command, store⟩ := start
        obtain ⟨newCommand, newStore⟩ := mid
        cases command <;> simp_all [advance, step]
        all_goals exact move.2 ▸ move.1
  exact (lift _ _ first).trans (.more rfl second)

structure Book (F S R : Type) where
  body : F → Cmd F S
  rank : F → S → R
  waits : F → Bool
  marked : F → Bool
  pre : F → S → Prop
  post : F → S → S → Prop

/-- Obligations for a finite region. Heap and host primitives appear as
total updates or explicit waits. This judgment does not define execution. -/
inductive Checked (book : Book F S R) (lt : R → R → Prop) (resume : Outcomes S)
    (entry : R) : Bool → Cmd F S → (S → Prop) → (S → Prop) → Prop where
  | done : (∀ s, P s → Q s) → Checked book lt resume entry w .done P Q
  | update : (∀ s, P s → Q (change s)) →
      Checked book lt resume entry w (.update change) P Q
  | seq : Checked book lt resume entry w a P M → Checked book lt resume entry w b M Q →
      Checked book lt resume entry w (.seq a b) P Q
  | branch {yes no : Cmd F S} {test : S → Bool} {P Q : S → Prop} {w : Bool} :
      Checked book lt resume entry w yes (fun s => P s ∧ test s = true) Q →
      Checked book lt resume entry w no (fun s => P s ∧ test s = false) Q →
      Checked book lt resume entry w (.branch test yes no) P Q
  | loop {b : Cmd F S} {test : S → Bool} {P Q : S → Prop} {w : Bool} (rank : S → R) :
      (∀ before, Checked book lt resume entry w b
        (fun s => P s ∧ test s = true ∧ rank s = before)
        (fun s => P s ∧ lt (rank s) before)) →
      (∀ s, P s → test s = false → Q s) →
      Checked book lt resume entry w (.loop test b) P Q
  | call : book.marked f = false → (book.waits f = true → w = true) →
      (∀ s, P s → book.pre f (actual s) ∧ lt (book.rank f (actual s)) entry) →
      (∀ s t, P s → book.post f (actual s) t → Q t) →
      Checked book lt resume entry w (.call f actual) P Q
  | await : (∀ s, P s → ∃ t, resume reason s = some t ∧ Q t) →
      Checked book lt resume entry true (.await reason) P Q
  | atomic {g block : Cmd F S} {ready : S → Bool} {P G M Q : S → Prop} :
      (∀ s, P s → ∃ t, resume .atomic s = some t ∧ G t) →
      Checked book lt resume entry false g G M →
      (∀ s, M s → ready s = true) →
      Checked book lt resume entry false block M Q →
      Checked book lt resume entry true (.atomic g ready block) P Q

variable {book : Book F S R} {lt : R → R → Prop} {resume : Outcomes S}

def Callees (book : Book F S R) (lt : R → R → Prop) (resume : Outcomes S)
    (entry : R) (waits : Bool) :=
  ∀ f s, book.marked f = false → (book.waits f = true → waits = true) →
    book.pre f s → lt (book.rank f s) entry →
    ∃ t, Finishes book.body resume (book.body f) s t ∧ book.post f s t

theorem finiteRegion (wf : WellFounded lt)
    (checked : Checked book lt resume entry w c P Q) (callees : Callees book lt resume entry w) :
    ∀ s, P s → ∃ t, Finishes book.body resume c s t ∧ Q t := by
  induction checked with
  | done keep =>
      exact fun s hs => ⟨s, .refl _, keep s hs⟩
  | update keep =>
      exact fun s hs => ⟨_, .more rfl (.refl _), keep s hs⟩
  | seq _ _ first second =>
      intro s hs
      obtain ⟨t, ht, hm⟩ := first callees s hs
      obtain ⟨u, hu, hq⟩ := second callees t hm
      exact ⟨u, finishesSeq ht hu, hq⟩
  | @branch yes no test P Q _ _ _ onTrue onFalse =>
      intro s hs
      cases decision : test s
      · obtain ⟨t, ht, hq⟩ := onFalse callees s ⟨hs, decision⟩
        exact ⟨t, .more (by simp [advance, step, decision]) ht, hq⟩
      · obtain ⟨t, ht, hq⟩ := onTrue callees s ⟨hs, decision⟩
        exact ⟨t, .more (by simp [advance, step, decision]) ht, hq⟩
  | @loop b test P Q w rank _ exit bodyRuns =>
      have runFrom (r : R) : ∀ s, P s → rank s = r →
          ∃ t, Finishes book.body resume (.loop test b) s t ∧ Q t := by
        induction r using wf.induction with
        | h r ih =>
            intro s hs heq
            cases decision : test s
            · exact ⟨s, .more (by simp [advance, step, decision]) (.refl _), exit s hs decision⟩
            · obtain ⟨mid, bodyPath, inv, decreases⟩ := bodyRuns r callees s ⟨hs, decision, heq⟩
              obtain ⟨t, loopPath, hq⟩ := ih (rank mid) decreases mid inv rfl
              exact ⟨t, .more (by simp [advance, step, decision]) (finishesSeq bodyPath loopPath), hq⟩
      exact fun s hs => runFrom (rank s) s hs rfl
  | call unmarked allowed transfer keep =>
      intro s hs
      obtain ⟨hpre, hlt⟩ := transfer s hs
      obtain ⟨t, path, post⟩ := callees _ _ unmarked allowed hpre hlt
      exact ⟨t, .more rfl path, keep s t hs post⟩
  | await resolve =>
      intro s hs
      obtain ⟨t, ht, hq⟩ := resolve s hs
      exact ⟨t, .more (by simp [advance, step, ht]) (.refl _), hq⟩
  | @atomic g block ready P G M Q granted _ readyTrue _ guardRuns blockRuns =>
      intro s hs
      have localCalls : Callees book lt resume entry false := by
        intro f a hm _ hp hl
        exact callees f a hm (fun _ => rfl) hp hl
      obtain ⟨t, ht, hg⟩ := granted s hs
      obtain ⟨mid, guardPath, hm⟩ := guardRuns localCalls t hg
      obtain ⟨u, blockPath, hq⟩ := blockRuns localCalls mid hm
      have chose : Finishes book.body resume (.branch ready block (.atomic g ready block)) mid u :=
        .more (by simp [advance, step, readyTrue mid hm]) blockPath
      have acquired : Finishes book.body resume (.await .atomic) s t :=
        .more (by simp [advance, step, ht]) (.refl _)
      exact ⟨u, .more rfl (finishesSeq acquired (finishesSeq guardPath chose)), hq⟩

def CheckedBook (book : Book F S R) (lt : R → R → Prop) (resume : Outcomes S)
    (maxWait : Bool) :=
  ∀ f s, book.marked f = false → (book.waits f = true → maxWait = true) → book.pre f s →
    Checked book lt resume (book.rank f s) (book.waits f) (book.body f) (· = s) (book.post f s)

theorem unmarkedReturns (wf : WellFounded lt) (all : CheckedBook book lt resume maxWait)
    (unmarked : book.marked f = false)
    (allowed : book.waits f = true → maxWait = true) (pre : book.pre f s) :
    ∃ t, Finishes book.body resume (book.body f) s t ∧ book.post f s t := by
  have calls (r : R) : ∀ f s, book.rank f s = r → book.marked f = false →
      (book.waits f = true → maxWait = true) → book.pre f s →
      ∃ t, Finishes book.body resume (book.body f) s t ∧ book.post f s t := by
    induction r using wf.induction with
    | h r ih =>
        intro f s hr hm ha hp
        refine finiteRegion wf (all f s hm ha hp) ?_ s rfl
        intro g a hg allowedHere hpre hlt
        have smaller : lt (book.rank g a) r := by simpa only [hr] using hlt
        exact ih (book.rank g a) smaller g a rfl hg (ha ∘ allowedHere) hpre
  exact calls (book.rank f s) f s rfl unmarked allowed pre

theorem A (wf : WellFounded lt) (all : CheckedBook book lt resume true)
    (unmarked : book.marked f = false) (pre : book.pre f s) :
    (∃ t, Finishes book.body resume (.call f (fun x => x)) s t ∧ book.post f s t) ∧
    ¬ ∃ trace : Nat → Config F S, trace 0 = (.call f (fun x => x), s) ∧
      ∀ i, advance book.body resume (trace i) = some (trace (i + 1)) := by
  obtain ⟨t, path, post⟩ := unmarkedReturns wf all unmarked (fun _ => rfl) pre
  have call : Finishes book.body resume (.call f (fun x => x)) s t := .more rfl path
  exact ⟨⟨t, call, post⟩, call.excludesInfinite rfl⟩

theorem B (wf : WellFounded lt) (all : CheckedBook book lt resume false)
    (region : Checked book lt resume entry false c P Q) (pre : P s) :
    (∃ t, Finishes book.body resume c s t ∧ Q t) ∧
    ¬ ∃ trace : Nat → Config F S, trace 0 = (c, s) ∧
      ∀ i, advance book.body resume (trace i) = some (trace (i + 1)) := by
  have callees : Callees book lt resume entry false := by
    intro f a hm allowed hp _
    exact unmarkedReturns wf all hm allowed hp
  obtain ⟨t, path, post⟩ := finiteRegion wf region callees s pre
  exact ⟨⟨t, path, post⟩, path.excludesInfinite rfl⟩

section Numeric

/-- Each operand is a bit pattern and a fixed offset (zero for unsigned
operands, half the range for signed operands). Relations use exact arithmetic. -/
structure IntegerDomain where
  bits : Nat
  offset : Int

def IntegerDomain.values (d : IntegerDomain) : List Int :=
  (List.range (2 ^ d.bits)).map (fun i => Int.ofNat i - d.offset)

def IntegerDomain.read (d : IntegerDomain) (bits : Fin (2 ^ d.bits)) : Int :=
  Int.ofNat bits.val - d.offset

theorem IntegerDomain.read_mem_values (d : IntegerDomain) (bits : Fin (2 ^ d.bits)) :
    d.read bits ∈ d.values :=
  List.mem_map.mpr ⟨bits.val, List.mem_range.mpr bits.isLt, rfl⟩

inductive Expr (n : Nat) where
  | constant (value : Int)
  | read (operand : Fin n)
  | binary (op : Int → Int → Int) (left right : Expr n)

def Expr.eval (args : Fin n → Int) : Expr n → Int
  | .constant i => i
  | .read i => args i
  | .binary op l r => op (l.eval args) (r.eval args)

def Expr.image (domains : Fin n → IntegerDomain) : Expr n → List Int
  | .constant i => [i]
  | .read i => (domains i).values
  | .binary op l r => (l.image domains).flatMap fun x => (r.image domains).map (op x)

theorem Expr.eval_mem_image (e : Expr n) (domains : Fin n → IntegerDomain)
    (args : Fin n → Int) (bounded : ∀ i, args i ∈ (domains i).values) :
    e.eval args ∈ e.image domains := by
  induction e with
  | constant => simp [eval, image]
  | read i => exact bounded i
  | binary op l r hl hr =>
      exact List.mem_flatMap.mpr ⟨l.eval args, hl, List.mem_map.mpr ⟨r.eval args, hr, rfl⟩⟩

theorem Expr.fixedWidthFinite (e : Expr n) (domains : Fin n → IntegerDomain) :
    ∃ image : List Int, ∀ bits : (i : Fin n) → Fin (2 ^ (domains i).bits),
      e.eval (fun i => (domains i).read (bits i)) ∈ image :=
  ⟨e.image domains, fun bits => e.eval_mem_image domains _
    (fun i => (domains i).read_mem_values (bits i))⟩

def imageFloor : List Int → Int := List.foldr min 0

theorem imageFloor_le {xs : List Int} (present : x ∈ xs) : imageFloor xs ≤ x := by
  induction xs with
  | nil => simp at present
  | cons a rest ih =>
      rcases List.mem_cons.mp present with h | h
      · subst x
        exact Int.min_le_left _ _
      · exact Int.le_trans (Int.min_le_right _ _) (ih h)

def Expr.coordinate (domains : Fin n → IntegerDomain) (e : Expr n) (args : Fin n → Int) :
    Nat :=
  (e.eval args - imageFloor (e.image domains)).toNat

theorem commonCoordinate_lt {image : List Int} {old current : Int}
    (currentInImage : current ∈ image) (decreases : current < old) :
    (current - imageFloor image).toNat < (old - imageFloor image).toNat := by
  have lower := imageFloor_le currentInImage
  omega

theorem Expr.coordinate_lt (e : Expr n) (domains : Fin n → IntegerDomain)
    (args nextArgs : Fin n → Int) (nextBounded : ∀ i, nextArgs i ∈ (domains i).values)
    (decreases : e.eval nextArgs < e.eval args) :
    e.coordinate domains nextArgs < e.coordinate domains args := by
  exact commonCoordinate_lt (e.eval_mem_image domains nextArgs nextBounded) decreases

theorem Expr.coordinate_eq (e : Expr n) (domains : Fin n → IntegerDomain)
    (args nextArgs : Fin n → Int) (equal : e.eval nextArgs = e.eval args) :
    e.coordinate domains nextArgs = e.coordinate domains args := by
  simp [coordinate, equal]

def Tuple : Nat → Type
  | 0 => Unit
  | n + 1 => Nat × Tuple n

def tupleLex : (arity : Nat) → Tuple arity → Tuple arity → Prop
  | 0 => fun _ _ => False
  | n + 1 => Prod.Lex (· < ·) (tupleLex n)

theorem prodLex_wf {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop}
    (wfA : WellFounded r) (wfB : WellFounded s) : WellFounded (Prod.Lex r s) := by
  refine ⟨?_⟩
  rintro ⟨a, b⟩
  induction a using wfA.induction generalizing b with
  | h a outer =>
      induction b using wfB.induction with
      | h b inner =>
          refine .intro _ ?_
          rintro ⟨c, d⟩ less
          cases less with
          | left _ _ h => exact outer _ h _
          | right _ h => exact inner _ h

theorem tupleLex_wf (arity : Nat) : WellFounded (tupleLex arity) := by
  induction arity with
  | zero => exact ⟨fun _ => .intro _ (fun _ h => False.elim h)⟩
  | succ _ ih => exact prodLex_wf Nat.lt_wfRel.wf ih

def tupleCoordinates (domains : Fin n → IntegerDomain) (args : Fin n → Int) :
    (es : List (Expr n)) → Tuple es.length
  | [] => ()
  | e :: es => (e.coordinate domains args, tupleCoordinates domains args es)

inductive ExprLex (before after : Fin n → Int) : List (Expr n) → Prop where
  | first {e : Expr n} {es : List (Expr n)} :
      e.eval after < e.eval before → ExprLex before after (e :: es)
  | later {e : Expr n} {es : List (Expr n)} :
      e.eval after = e.eval before → ExprLex before after es → ExprLex before after (e :: es)

theorem ExprLex.ranked {before after : Fin n → Int} (less : ExprLex before after es)
    (domains : Fin n → IntegerDomain) (bounded : ∀ i, after i ∈ (domains i).values) :
    tupleLex es.length (tupleCoordinates domains after es) (tupleCoordinates domains before es) := by
  induction less with
  | @first e es lower =>
      exact Prod.Lex.left _ _ (e.coordinate_lt domains before after bounded lower)
  | @later e es equal _ ih =>
      have eq := e.coordinate_eq domains before after equal
      simp only [tupleCoordinates, List.length_cons, tupleLex]
      rw [eq]
      exact Prod.Lex.right _ ih

/-- Component order is the first coordinate. All ranks inside a recursive
component use a common tuple schema. -/
def componentOrder (arity : Nat) : (Nat × Tuple arity) → (Nat × Tuple arity) → Prop :=
  Prod.Lex (· < ·) (tupleLex arity)

theorem componentOrder_wf (arity : Nat) : WellFounded (componentOrder arity) :=
  prodLex_wf Nat.lt_wfRel.wf (tupleLex_wf arity)

theorem ExprLex.componentRanked {before after : Fin n → Int} (less : ExprLex before after es)
    (domains : Fin n → IntegerDomain) (bounded : ∀ i, after i ∈ (domains i).values) :
    componentOrder es.length
      (component, tupleCoordinates domains after es) (component, tupleCoordinates domains before es) :=
  Prod.Lex.right _ (less.ranked domains bounded)

end Numeric

section Structural

/-- The identity is part of a modeled owned value. The child list contains
only owned parts, never reference targets or the states of shared handles. -/
inductive Tree where
  | node (identity : Nat) (children : List Tree)

def Tree.select : List Nat → Tree → Option Tree
  | [], t => some t
  | i :: path, .node _ trees => trees[i]?.bind (select path)

theorem Tree.select_size (path : List Nat) {root item : Tree}
    (found : root.select path = some item) :
    sizeOf item ≤ sizeOf root ∧ (path ≠ [] → sizeOf item < sizeOf root) := by
  induction path generalizing root with
  | nil =>
      have equal : root = item := Option.some.inj found
      subst root
      exact ⟨Nat.le_refl _, fun impossible => (impossible rfl).elim⟩
  | cons i rest ih =>
      cases root with
      | node id trees =>
          cases child : trees[i]? with
          | none => simp [select, child] at found
          | some t =>
              have mem := List.mem_of_getElem? child
              have small := List.sizeOf_lt_of_mem mem
              have within := (ih (by simpa [select, child] using found)).1
              have strict : sizeOf item < sizeOf (Tree.node id trees) := by
                simp only [Tree.node.sizeOf_spec]
                omega
              exact ⟨Nat.le_of_lt strict, fun _ => strict⟩

structure Part where
  path : List Nat
  value : Tree

def Part.original (entry : Tree) (part : Part) : Prop :=
  part.path ≠ [] ∧ entry.select part.path = some part.value

theorem Part.smaller {part : Part} {entry : Tree}
    (origin : part.original entry) : sizeOf part.value < sizeOf entry :=
  (Tree.select_size part.path origin.2).2 origin.1

/-- Listed last slot first. A take moves the existing part and its origin,
leaving the identities of surviving slots available for later selection. -/
def takeBack : List Part → Option (Part × List Part)
  | [] => none
  | last :: rest => some (last, rest)

theorem takeBack_keepsOrigins (h : takeBack window = some (part, rest))
    (origins : ∀ p ∈ window, Part.original entry p) :
    part.original entry ∧ ∀ p ∈ rest, Part.original entry p := by
  cases window with
  | nil => simp [takeBack] at h
  | cons last tail =>
      have equal := Option.some.inj h
      rcases Prod.mk.inj equal with ⟨rfl, rfl⟩
      exact ⟨origins _ (by simp), fun p hp => origins p (by simp [hp])⟩

private def leaf (id : Nat) : Tree := .node id []
private def entryTree : Tree := .node 0 [leaf 1, leaf 2]
private def leftPart : Part := ⟨[0], leaf 1⟩
private def rightPart : Part := ⟨[1], leaf 2⟩

-- Interior projection after a sibling replacement, and the same part moved.
example : (Tree.node 0 [leaf 1, leaf 3]).select [0] = some leftPart.value ∧
    leftPart.original entryTree := by
  simp [Part.original, Tree.select, leftPart, entryTree]

example : sizeOf leftPart.value < sizeOf entryTree :=
  Part.smaller (part := leftPart) (entry := entryTree) (by
    simp [Part.original, Tree.select, leftPart, entryTree])

-- The removed parts retain their entry positions after repeated takes.
example : takeBack [rightPart, leftPart] = some (rightPart, [leftPart]) ∧
    takeBack [leftPart] = some (leftPart, []) ∧ rightPart.original entryTree ∧
    leftPart.original entryTree := by
  simp [takeBack, Part.original, Tree.select, leftPart, rightPart, entryTree]
example : ¬ (Part.mk [0] (leaf 9)).original entryTree := by
  simp [Part.original, Tree.select, entryTree, leaf]
example : ¬ (Part.mk [] entryTree).original entryTree := by simp [Part.original]
example : ¬ (Part.mk [1] (leaf 1)).original entryTree := by
  simp [Part.original, Tree.select, entryTree, leaf]
example : ¬ (Part.mk [0] (leaf 1)).original (leaf 0) := by
  simp [Part.original, Tree.select, leaf]

end Structural

section Composition

inductive Evidence where
  | missing | failed | decreases
  deriving DecidableEq, Repr

inductive Target (functions formals : Nat) where
  | named (id : Fin functions)
  | formal (id : Fin formals)
  deriving DecidableEq

/-- A local call site records evidence against the declared target. The
caller records this even when the eventual target lies outside a cycle. -/
structure LocalEdge (functions formals : Nat) where
  caller : Fin functions
  callee : Target functions formals
  evidence : Evidence
  deriving DecidableEq

structure Edge (functions : Nat) where
  caller : Fin functions
  callee : Fin functions
  evidence : Evidence
  deriving DecidableEq

def LocalEdge.resolve (binding : Fin formals → Fin functions)
    (edge : LocalEdge functions formals) : Edge functions :=
  let target := match edge.callee with
    | .named id => id
    | .formal id => binding id
  ⟨edge.caller, target, edge.evidence⟩

/-- Each round extends known paths by one edge. A reachable node has a simple
path, so the size of the concrete inventory suffices. -/
def reaches (edges : List (Edge n)) (goal : Fin n → Bool) : Fin n → Bool :=
  Nat.rec (motive := fun _ => Fin n → Bool) goal (fun _ prior source =>
    prior source || edges.any (fun e => e.caller == source && prior e.callee)) n

def recursive (edges : List (Edge n)) (edge : Edge n) : Bool :=
  reaches edges (· == edge.caller) edge.callee

def compositionFailure (edges : List (Edge n)) (marked : Fin n → Bool) : Option (Edge n) :=
  edges.find? fun edge =>
    recursive edges edge && match edge.evidence with
      | .decreases => false
      | .missing => !(marked edge.caller)
      | .failed => true

def groundedMarks (edges : List (Edge n)) (marked declaredCause : Fin n → Bool) : Bool :=
  let markedEdges := edges.filter fun e => marked e.callee
  let seed := fun f => declaredCause f ||
    edges.any (fun e => e.caller == f && e.evidence == .missing && recursive edges e)
  (List.finRange n).all fun f => marked f == reaches markedEdges seed f

def acceptsActual (formalMarked actualMarked : Bool) : Bool := formalMarked || !actualMarked

def acceptsMark (marked unmeasuredLoop unmeasuredCall calledMarked : Bool) : Bool :=
  marked == (unmeasuredLoop || unmeasuredCall || calledMarked)

def acceptsLoop (marked : Bool) (measure : Option Bool) : Bool :=
  measure.getD marked

def acceptsAtomic (guardCallsMarked bodyCallsMarked : Bool) (loops : List (Option Bool)) : Bool :=
  !guardCallsMarked && !bodyCallsMarked && loops.all (acceptsLoop false)

private def librarySite : LocalEdge 2 1 := ⟨0, .formal 0, .failed⟩
private def bindClient : Fin 1 → Fin 2 := fun _ => 1
private def clientBack : Edge 2 := ⟨1, 0, .decreases⟩
private def forwarding := librarySite.resolve bindClient
private def descending := ({librarySite with evidence := .decreases}).resolve bindClient

-- One library edge and binding in both variants. Only composition sees the
-- extra back edge in the new client body.
example : compositionFailure [forwarding] (fun _ => false) = none := by decide
example : compositionFailure [forwarding, clientBack] (fun _ => false) =
    some forwarding := by decide
example : compositionFailure [descending, clientBack] (fun _ => false) = none := by decide
example : compositionFailure [forwarding, clientBack] (fun _ => true) =
    some forwarding := by decide

example : groundedMarks [descending, clientBack] (fun _ => true) (fun _ => false) =
    false := by decide
example : groundedMarks [descending, clientBack] (fun _ => true) (· == 1) =
    true := by decide
example : groundedMarks [descending] (· == 1) (· == 1) = false := by decide
example : groundedMarks [{descending with evidence := .missing}, clientBack]
    (fun _ => true) (fun _ => false) = true := by decide
example : compositionFailure [{descending with evidence := .missing}, clientBack]
    (fun _ => false) = some {descending with evidence := .missing} := by decide

-- Separate form checks for use through a callable and mark propagation
-- through a direct or spawned call. Counted loops have no loop obligation.
example : acceptsLoop false none = false := by decide
example : acceptsLoop true (some false) = false := by decide
example : acceptsLoop false (some true) = true := by decide
example : acceptsLoop true none = true := by decide
-- Resetting to 32 and then decrementing looks smaller at the call site,
-- but the new activation enters at 31, exactly the caller's entry rank.
example : acceptsLoop true (some (decide (32 - 1 < (32 : Nat)))) = true ∧
    acceptsLoop true (some (decide (32 - 1 < (31 : Nat)))) = false := by decide
example : acceptsActual false true = false ∧ acceptsActual true false = true := by decide
example : acceptsMark false false false true = false ∧
    acceptsMark true false false true = true := by decide
example : acceptsMark true false false false = false := by decide
example : acceptsAtomic false false [some true] = true := by decide
example : acceptsAtomic false false [none] = false := by decide
example : acceptsAtomic true false [] = false ∧ acceptsAtomic false true [] = false := by decide

end Composition

section ExecutionExamples

private def resolvedWait : Outcomes Nat := fun _ s => some s

private abbrev Counter := Fin (2 ^ (8 : Nat))

private def counterDomain : Fin 1 → IntegerDomain := fun _ => ⟨8, 0⟩

private def counterRead (n : Counter) : Fin 1 → Int := fun i => (counterDomain i).read n

-- Adding 256 makes the measure exceed the width of its operand.
private def counterMeasure : Expr 1 := .binary (· + ·) (.constant 256) (.read 0)

private def counterRank (n : Counter) : Nat × Tuple 1 :=
  (0, tupleCoordinates counterDomain (counterRead n) [counterMeasure])

private def decrement (n : Counter) : Counter :=
  ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩

private theorem decrementRank (n : Counter) (positive : 0 < n.val) :
    componentOrder 1 (counterRank (decrement n)) (counterRank n) := by
  have smaller : (decrement n).val < n.val := by
    simp only [decrement]
    omega
  have lifted : ((decrement n).val : Int) < (n.val : Int) := Int.ofNat_lt.mpr smaller
  have strict : counterMeasure.eval (counterRead (decrement n)) <
      counterMeasure.eval (counterRead n) := by
    change (256 : Int) + (↑(decrement n).val - 0) < 256 + (↑n.val - 0)
    omega
  have less : ExprLex (counterRead n) (counterRead (decrement n)) [counterMeasure] :=
    .first strict
  exact less.componentRanked counterDomain (fun i =>
    (counterDomain i).read_mem_values (decrement n))

private def counterNoWait : Outcomes Counter := fun _ _ => none

private def countdown : Book Unit Counter (Nat × Tuple 1) where
  body := fun _ => .branch (fun n => decide (0 < n.val)) (.call () decrement) .done
  rank := fun _ => counterRank
  waits := fun _ => false
  marked := fun _ => false
  pre := fun _ _ => True
  post := fun _ _ n => n = 0

private theorem countdownChecked :
    CheckedBook countdown (componentOrder 1) counterNoWait true := by
  intro f start _ _ _
  apply Checked.branch
  · refine .call rfl (by simp [countdown]) ?_ (fun _ _ _ h => h)
    intro n hn
    have positive : 0 < n.val := of_decide_eq_true hn.2
    have same : n = start := hn.1
    rw [← same]
    exact ⟨True.intro, decrementRank n positive⟩
  · apply Checked.done
    intro n hn
    have zero : ¬ 0 < n.val := of_decide_eq_false hn.2
    change n = 0
    apply Fin.ext
    change n.val = 0
    omega

example (n : Counter) : ∃ t, Finishes countdown.body counterNoWait (.call () id) n t ∧ t = 0 :=
  (A (componentOrder_wf 1) countdownChecked rfl (by trivial)).1

private def noFunctions : Book Empty Counter (Nat × Tuple 1) where
  body := Empty.elim
  rank := Empty.elim
  waits := Empty.elim
  marked := Empty.elim
  pre := Empty.elim
  post := Empty.elim

private def countLoop : Cmd Empty Counter := .loop (fun n => decide (0 < n.val)) (.update decrement)

private theorem countLoopChecked :
    Checked noFunctions (componentOrder 1) counterNoWait (0, 0, ()) false
      countLoop (fun _ => True) (· = 0) := by
  apply Checked.loop counterRank
  · intro before
    apply Checked.update
    intro n hn
    have positive : 0 < n.val := of_decide_eq_true hn.2.1
    rw [← hn.2.2]
    exact ⟨True.intro, decrementRank n positive⟩
  · intro n _ test
    have zero : ¬ 0 < n.val := of_decide_eq_false test
    apply Fin.ext
    change n.val = 0
    omega

example (n : Counter) : ∃ t, Finishes noFunctions.body counterNoWait countLoop n t ∧ t = 0 :=
  (B (componentOrder_wf 1) (fun f => f.elim) countLoopChecked (by trivial)).1

/-- Two trips through an enclosing counted region. The same inner loop
begins again with a fresh state after the first run has exhausted its rank. -/
private def twoTrips : Cmd Empty Counter :=
  .seq countLoop (.seq (.update (fun _ => 3)) countLoop)

example : Finishes noFunctions.body counterNoWait twoTrips 2 0 := by
  have checked : Checked noFunctions (componentOrder 1) counterNoWait (0, 0, ()) false
      twoTrips (fun _ => True) (· = 0) :=
    .seq countLoopChecked (.seq (.update (fun _ _ => True.intro)) countLoopChecked)
  obtain ⟨t, path, rfl⟩ :=
    (B (componentOrder_wf 1) (fun f => f.elim) checked (s := 2) True.intro).1
  exact path

private def spinTrace (i : Nat) : Config Empty Counter :=
  (if i % 2 == 0 then spin else .seq .done spin, 0)

example : ¬ Checked noFunctions (componentOrder 1) counterNoWait (0, 0, ()) false
    spin (fun _ => True) (fun _ => True) := by
  intro checked
  apply (B (componentOrder_wf 1) (fun f => f.elim) checked (s := 0) True.intro).2
  refine ⟨spinTrace, rfl, ?_⟩
  intro i
  by_cases even : i % 2 = 0
  · have odd : (i + 1) % 2 ≠ 0 := by omega
    simp [spinTrace, spin, advance, step, even, odd]
  · have nextEven : (i + 1) % 2 = 0 := by omega
    simp [spinTrace, advance, step, even, nextEven]

private def awaitingBody : Cmd Unit Nat :=
  .seq (.await .host) (.seq (.await .join) (.atomic .done (fun _ => true) .done))

private def awaiting : Book Unit Nat (Nat × Tuple 1) where
  body := fun _ => awaitingBody
  rank := fun _ _ => (0, 0, ())
  waits := fun _ => true
  marked := fun _ => false
  pre := fun _ _ => True
  post := fun _ s t => s = t

private theorem awaitingChecked :
    CheckedBook awaiting (componentOrder 1) resolvedWait true := by
  intro f start _ _ _
  have receives (reason : Wait) :
      ∀ s : Nat, s = start → ∃ t, resolvedWait reason s = some t ∧ t = start :=
    fun s h => ⟨s, rfl, h⟩
  exact .seq (.await (receives .host)) (.seq (.await (receives .join))
    (.atomic (receives .atomic) (.done (fun _ h => h)) (fun _ _ => rfl)
      (.done (fun _ h => h.symm))))

example (n : Nat) : ∃ t, Finishes awaiting.body resolvedWait (.call () id) n t ∧ n = t :=
  (A (componentOrder_wf 1) awaitingChecked rfl (by trivial)).1

example : advance noFunctions.body counterNoWait (.await .host, 0) = none := by rfl
example : advance awaiting.body resolvedWait (.await .join, 2) = some (.done, 2) := by rfl

end ExecutionExamples

#print axioms A
#print axioms B
#print axioms Expr.fixedWidthFinite
#print axioms ExprLex.componentRanked
#print axioms Part.smaller

end TerminationResearch

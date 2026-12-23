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

/-- A step reads no ranking evidence. An atomic acquisition allows one
guard evaluation. A false result returns to the acquisition phase. -/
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
  | atomic {g block : Cmd F S} {ready : S → Bool} {P M Q : S → Prop} (remaining : S → Nat) :
      (∀ s, P s → ∃ t, resume .atomic s = some t) →
      (∀ before, Checked book lt resume entry false g
        (fun t => ∃ s, P s ∧ remaining s = before ∧ resume .atomic s = some t)
        (fun t => if ready t then M t else P t ∧ remaining t < before)) →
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
  | @atomic g block ready P M Q remaining granted _ _ guardRuns blockRuns =>
      have localCalls : Callees book lt resume entry false := by
        intro f a hm _ hp hl
        exact callees f a hm (fun _ => rfl) hp hl
      have runFrom (before : Nat) : ∀ s, P s → remaining s = before →
          ∃ t, Finishes book.body resume (.atomic g ready block) s t ∧ Q t := by
        induction before using Nat.lt_wfRel.wf.induction with
        | h before ih =>
            intro s hs count
            obtain ⟨t, ht⟩ := granted s hs
            obtain ⟨mid, guardPath, reaches⟩ := guardRuns before localCalls t ⟨s, hs, count, ht⟩
            have acquired : Finishes book.body resume (.await .atomic) s t :=
              .more (by simp [advance, step, ht]) (.refl _)
            have selected : ∃ u, Finishes book.body resume
                (.branch ready block (.atomic g ready block)) mid u ∧ Q u := by
              cases decision : ready mid
              · have next : P mid ∧ remaining mid < before := by simpa [decision] using reaches
                obtain ⟨u, path, hq⟩ := ih (remaining mid) next.2 mid next.1 rfl
                exact ⟨u, .more (by simp [advance, step, decision]) path, hq⟩
              · have hm : M mid := by simpa [decision] using reaches
                obtain ⟨u, path, hq⟩ := blockRuns localCalls mid hm
                exact ⟨u, .more (by simp [advance, step, decision]) path, hq⟩
            obtain ⟨u, path, hq⟩ := selected
            exact ⟨u, .more rfl (finishesSeq acquired (finishesSeq guardPath path)), hq⟩
      exact fun s hs => runFrom (remaining s) s hs rfl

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

theorem commonCoordinate_lt {image : List Int} {old current : Int}
    (currentInImage : current ∈ image) (decreases : current < old) :
    (current - imageFloor image).toNat < (old - imageFloor image).toNat := by
  have lower := imageFloor_le currentInImage
  omega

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

def Expr.asCoordinate {image : List Int}
    (e : Expr n) (domains : Fin n → IntegerDomain) (args : Fin n → Int)
    (bounded : ∀ i, args i ∈ (domains i).values)
    (covered : ∀ x ∈ e.image domains, x ∈ image) : {v : Int // v ∈ image} :=
  ⟨e.eval args, covered _ (e.eval_mem_image domains args bounded)⟩

/-- Each coordinate uses the same list of possible values throughout its
component. A list can contain the union of several expressions' images. -/
inductive ImageTuple : List (List Int) → Type where
  | nil : ImageTuple []
  | cons : {v : Int // v ∈ image} → ImageTuple tail → ImageTuple (image :: tail)

def ImageTuple.ranks : ImageTuple images → Tuple images.length
  | .nil => ()
  | .cons (image := image) v rest => ((v.val - imageFloor image).toNat, rest.ranks)

inductive ImageTuple.Lex : {images : List (List Int)} → ImageTuple images → ImageTuple images → Prop where
  | first {current old : {v : Int // v ∈ image}} {after before : ImageTuple tail} :
      current.val < old.val → Lex (.cons current after) (.cons old before)
  | later {current old : {v : Int // v ∈ image}} {after before : ImageTuple tail} :
      current.val = old.val → Lex after before → Lex (.cons current after) (.cons old before)

theorem ImageTuple.Lex.ranked {after before : ImageTuple images} (less : ImageTuple.Lex after before) :
    tupleLex images.length after.ranks before.ranks := by
  induction less with
  | @first image _ current _ _ _ lower =>
      exact Prod.Lex.left _ _ (commonCoordinate_lt (image := image) current.property lower)
  | later equal _ ih =>
      simp only [ImageTuple.ranks, List.length_cons, tupleLex]
      rw [equal]
      exact Prod.Lex.right _ ih

/-- Component order is the first coordinate. All ranks inside a recursive
component use a common tuple schema. -/
def componentOrder (arity : Nat) : (Nat × Tuple arity) → (Nat × Tuple arity) → Prop :=
  Prod.Lex (· < ·) (tupleLex arity)

theorem componentOrder_wf (arity : Nat) : WellFounded (componentOrder arity) :=
  prodLex_wf Nat.lt_wfRel.wf (tupleLex_wf arity)

theorem ImageTuple.Lex.componentRanked {after before : ImageTuple images}
    (less : ImageTuple.Lex after before) :
    componentOrder images.length (component, after.ranks) (component, before.ranks) :=
  Prod.Lex.right _ less.ranked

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
  origin : Option (List Nat)
  value : Tree

def Part.original (entry : Tree) (part : Part) : Prop :=
  ∃ path, part.origin = some path ∧ path ≠ [] ∧ entry.select path = some part.value

theorem Part.smaller {part : Part} {entry : Tree}
    (origin : part.original entry) : sizeOf part.value < sizeOf entry := by
  obtain ⟨path, _, proper, selected⟩ := origin
  exact (Tree.select_size path selected).2 proper

def Part.atEntry (tree : Tree) : Part := ⟨some [], tree⟩

def Part.withoutOrigin (tree : Tree) : Part := ⟨none, tree⟩

def Part.project (owner : Part) (path : List Nat) : Option Part :=
  (owner.value.select path).map (fun value => ⟨owner.origin.map (· ++ path), value⟩)

theorem Tree.select_append (root : Tree) (basePath suffix : List Nat) :
    root.select (basePath ++ suffix) = (root.select basePath).bind (Tree.select suffix) := by
  induction basePath generalizing root with
  | nil => rfl
  | cons i basePath ih =>
      cases root with
      | node identity children =>
          cases selected : children[i]? with
          | none => simp [Tree.select, selected]
          | some child => simpa [Tree.select, selected] using ih child

theorem Part.project_original {owner part : Part} (origin : owner.origin = some basePath)
    (entryPart : entry.select basePath = some owner.value) (proper : basePath ++ path ≠ [])
    (projected : owner.project path = some part) : part.original entry := by
  cases found : owner.value.select path with
  | none => simp [Part.project, found] at projected
  | some value =>
      simp [Part.project, origin, found] at projected
      subst part
      exact ⟨basePath ++ path, rfl, proper, by rw [entry.select_append, entryPart]; exact found⟩

/-- A reference captures a selection in its owner and its entry origin. -/
structure InteriorRef where
  path : List Nat
  origin : Option (List Nat)

def borrowPart (owner : Part) (path : List Nat) : Option InteriorRef :=
  (owner.project path).map (fun part => ⟨path, part.origin⟩)

/-- `current` is the current tree of the same owner. Validity of the
reference at this read is the ordinary source ownership premise. -/
def InteriorRef.readActual (reference : InteriorRef) (current : Tree) : Option Part :=
  (current.select reference.path).map (fun value => ⟨reference.origin, value⟩)

/-- The transfer receives this child while the destructuring consumes the
owner. Sibling disposal and reference invalidation are abstracted. -/
def moveField (owner : Part) (field : Nat) : Option Part := owner.project [field]

def windowParts (owner : Part) (lastFirst : List Nat) : List Part :=
  lastFirst.filterMap (fun slot => owner.project [slot])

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

theorem windowParts_original (entry : Tree) (slots : List Nat) :
    ∀ part ∈ windowParts (Part.atEntry entry) slots, part.original entry := by
  intro part found
  obtain ⟨slot, _, selected⟩ := List.mem_filterMap.mp found
  exact Part.project_original rfl rfl (by simp) selected

private def leaf (id : Nat) : Tree := .node id []
private def entryTree : Tree := .node 0 [leaf 1, leaf 2]

private def writeChild (root : Tree) (slot : Nat) (value : Tree) : Tree :=
  match root with
  | .node identity children => .node identity (children.set slot value)

example (r : InteriorRef) (borrowed : borrowPart (Part.atEntry entryTree) [0] = some r) :
    r.readActual (writeChild entryTree 1 (leaf 3)) = some ⟨some [0], leaf 1⟩ ∧
    sizeOf (leaf 1) < sizeOf entryTree ∧
    r.readActual (writeChild entryTree 0 (leaf 9)) = some ⟨some [0], leaf 9⟩ ∧
    ¬ (Part.mk (some [0]) (leaf 9)).original entryTree := by
  have fromEntry : InteriorRef.mk [0] (some [0]) = r := Option.some.inj borrowed
  subst r
  refine ⟨rfl, Part.smaller (part := ⟨some [0], leaf 1⟩) ?_, rfl, ?_⟩
  · exact ⟨[0], rfl, by simp, rfl⟩
  · simp [Part.original, Tree.select, entryTree, leaf]

example : ∃ part, moveField (Part.atEntry entryTree) 0 = some part ∧
    sizeOf part.value < sizeOf entryTree := by
  refine ⟨_, rfl, Part.smaller ?_⟩
  exact Part.project_original (owner := Part.atEntry entryTree) (basePath := []) (path := [0])
    rfl rfl (by simp) rfl

-- Two transfers out of an entry window deliver separate smaller actuals.
example : ∃ p firstRest q,
    takeBack (windowParts (Part.atEntry entryTree) [1, 0]) = some (p, firstRest) ∧
    takeBack firstRest = some (q, []) ∧
    sizeOf p.value < sizeOf entryTree ∧ sizeOf q.value < sizeOf entryTree := by
  refine ⟨_, _, _, rfl, rfl, ?_⟩
  have first := takeBack_keepsOrigins (part := ⟨some [1], leaf 2⟩) rfl
    (windowParts_original entryTree [1, 0])
  have second := takeBack_keepsOrigins (part := ⟨some [0], leaf 1⟩) rfl first.2
  exact ⟨Part.smaller first.1, Part.smaller second.1⟩

-- Clearing the origin of a moved value and creating a same-shape replacement
-- send the same unproved argument to the recursive transfer.
example (part : Part) (moved : moveField (Part.atEntry entryTree) 0 = some part) :
    Part.withoutOrigin part.value = Part.withoutOrigin (leaf 1) ∧
    ¬ (Part.withoutOrigin part.value).original entryTree := by
  have same : (⟨some [0], leaf 1⟩ : Part) = part := Option.some.inj moved
  subst part
  exact ⟨rfl, by simp [Part.original, Part.withoutOrigin]⟩

example (r : InteriorRef) (selected : borrowPart (Part.atEntry entryTree) [] = some r)
    (read : r.readActual entryTree = some part) : ¬ part.original entryTree := by
  have same : InteriorRef.mk [] (some []) = r := Option.some.inj selected
  subst r
  have actual : Part.atEntry entryTree = part := Option.some.inj read
  subst part
  simp [Part.original, Part.atEntry]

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

-- This example inventory has one fixed-width parameter and a measure n + k.
abbrev Argument := Fin 4

def measureAt (offset : Int) (argument : Argument) : Int := (argument.val : Int) + offset

abbrev MeasureSignature := Option Int

def localComparison (caller callee : MeasureSignature)
    (actual : Argument → Option Argument) : Evidence :=
  match caller, callee with
  | some before, some after =>
      if (List.finRange 4).all (fun n =>
        (actual n).elim true (fun v => decide (measureAt after v < measureAt before n))) then
        .decreases
      else .failed
  | _, _ => .missing

def checkSite (declared : Fin functions → MeasureSignature) (formal : Fin formals → MeasureSignature)
    (caller : Fin functions) (target : Target functions formals)
    (actual : Argument → Option Argument) : LocalEdge functions formals :=
  let callee := match target with
    | .named id => declared id
    | .formal id => formal id
  ⟨caller, target, localComparison (declared caller) callee actual⟩

def measureBinding (formal actual : MeasureSignature) : Bool :=
  match formal with
  | none => true
  | some offset => actual == some offset

theorem measureBinding_preserves {offset : Int} {actual : MeasureSignature}
    (accepted : measureBinding (some offset) actual = true) : actual = some offset := by
  exact eq_of_beq accepted

def LocalEdge.resolve (declared : Fin functions → MeasureSignature)
    (formal : Fin formals → MeasureSignature) (binding : Fin formals → Fin functions)
    (edge : LocalEdge functions formals) : Option (Edge functions) :=
  match edge.callee with
  | .named id => some ⟨edge.caller, id, edge.evidence⟩
  | .formal id =>
      let actual := binding id
      if measureBinding (formal id) (declared actual) then
        some ⟨edge.caller, actual, edge.evidence⟩
      else none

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

private def declared : Fin 2 → MeasureSignature := fun _ => some 0
private def formal : Fin 1 → MeasureSignature := fun _ => some 0
private def bindClient : Fin 1 → Fin 2 := fun _ => 1

private def smallerActual (n : Argument) : Option Argument :=
  if n.val = 0 then none else some ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩

private def librarySite : LocalEdge 2 1 := checkSite declared formal 0 (.formal 0) some
private def librarySmaller : LocalEdge 2 1 := checkSite declared formal 0 (.formal 0) smallerActual
private def clientSite : LocalEdge 2 1 := checkSite declared formal 1 (.named 0) smallerActual

private def forwarding := (librarySite.resolve declared formal bindClient).get (by decide)
private def descending := (librarySmaller.resolve declared formal bindClient).get (by decide)
private def clientBack := (clientSite.resolve declared formal bindClient).get (by decide)

def cyclicJudgment (declared : Fin n → MeasureSignature) (formal : Fin m → MeasureSignature)
    (binding : Fin m → Fin n) (sites : List (LocalEdge n m)) (marked : Fin n → Bool) : Bool :=
  match sites.mapM (LocalEdge.resolve declared formal binding) with
  | none => false
  | some edges => (compositionFailure edges marked).isNone

-- One library edge and binding in both variants. Only composition sees the
-- extra back edge in the new client body.
example : compositionFailure [forwarding] (fun _ => false) = none := by decide
example : compositionFailure [forwarding, clientBack] (fun _ => false) =
    some forwarding := by decide
example : compositionFailure [descending, clientBack] (fun _ => false) = none := by decide
example : compositionFailure [forwarding, clientBack] (fun _ => true) =
    some forwarding := by decide
example : cyclicJudgment declared formal bindClient [librarySite] (fun _ => false) = true ∧
    cyclicJudgment declared formal bindClient [librarySite, clientSite] (fun _ => false) = false ∧
    cyclicJudgment declared formal bindClient [librarySmaller, clientSite] (fun _ => false) =
      true := by decide

-- Both local comparisons hold on 2 → 1 → 2 if the client substitutes n + 3
-- for the formal n. At binding that would change the first edge's callee rank.
private def shiftedClient : Fin 2 → MeasureSignature := fun f => if f == 1 then some 3 else some 0
private def shiftsUp (n : Argument) : Option Argument := if n == 1 then some 2 else none
private def shiftsDown (n : Argument) : Option Argument := if n == 2 then some 1 else none
private def shiftedLibrarySite := checkSite declared formal 0 (.formal 0) shiftsDown
private def shiftedClientSite := checkSite shiftedClient formal 1 (.named 0) shiftsUp

example : shiftedLibrarySite.evidence = .decreases ∧ shiftedClientSite.evidence = .decreases :=
  by decide
example : cyclicJudgment shiftedClient formal bindClient [shiftedLibrarySite, shiftedClientSite]
    (fun _ => false) = false := by decide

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
example : acceptsActual false true = false ∧ acceptsActual true false = true := by decide
example : acceptsMark false false false true = false ∧
    acceptsMark true false false true = true := by decide
example : acceptsMark true false false false = false := by decide
example : acceptsAtomic false false [some true] = true := by decide
example : acceptsAtomic false false [none] = false := by decide
example : acceptsAtomic true false [] = false ∧ acceptsAtomic false true [] = false := by decide

end Composition

section ExecutionExamples

private def resolvedWait : Outcomes Nat
  | .atomic, 0 => some 1
  | .atomic, _ + 1 => some 2
  | .host, s | .join, s => some s

private abbrev Counter := Fin (2 ^ (8 : Nat))

private def counterDomain : Fin 1 → IntegerDomain := fun _ => ⟨8, 0⟩

private def counterRead (n : Counter) : Fin 1 → Int := fun i => (counterDomain i).read n

-- Adding 256 makes the measure exceed the width of its operand.
private def counterMeasure : Expr 1 := .binary (· + ·) (.constant 256) (.read 0)

private def counterTuple (n : Counter) : ImageTuple [counterMeasure.image counterDomain] :=
  .cons (counterMeasure.asCoordinate counterDomain (counterRead n)
    (fun i => (counterDomain i).read_mem_values n) (fun _ h => h)) .nil

private def counterRank (n : Counter) : Nat × Tuple 1 :=
  (0, (counterTuple n).ranks)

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
  have less : ImageTuple.Lex (counterTuple (decrement n)) (counterTuple n) := .first strict
  exact less.componentRanked

private def constantDomain : Fin 0 → IntegerDomain := Fin.elim0

private def highMeasure : Expr 0 := .constant (-1)
private def lowMeasure : Expr 0 := .constant (-2)

private def callImages : List (List Int) :=
  [highMeasure.image constantDomain ++ lowMeasure.image constantDomain]

private def highTuple : ImageTuple callImages :=
  .cons (highMeasure.asCoordinate constantDomain Fin.elim0 (fun i => i.elim0)
    (fun _ h => List.mem_append.mpr (.inl h))) .nil

private def lowTuple : ImageTuple callImages :=
  .cons (lowMeasure.asCoordinate constantDomain Fin.elim0 (fun i => i.elim0)
    (fun _ h => List.mem_append.mpr (.inr h))) .nil

private def mixedMeasures : Book Bool Unit (Nat × Tuple 1) where
  body := fun f => if f then .call false id else .done
  rank := fun f _ => (0, if f then highTuple.ranks else lowTuple.ranks)
  waits := fun _ => false
  marked := fun _ => false
  pre := fun _ _ => True
  post := fun _ _ _ => True

private theorem mixedMeasuresChecked :
    CheckedBook mixedMeasures (componentOrder 1) (fun _ _ => none) true := by
  intro f s _ _ _
  cases f
  · exact .done (fun _ _ => True.intro)
  · have less : ImageTuple.Lex lowTuple highTuple := by
      apply ImageTuple.Lex.first
      decide
    exact .call rfl (by simp [mixedMeasures]) (fun _ _ => ⟨True.intro, less.componentRanked⟩)
      (fun _ _ _ _ => True.intro)

example : ∃ t, Finishes mixedMeasures.body (fun _ _ => none) (.call true id) () t := by
  obtain ⟨t, path, _⟩ := (A (componentOrder_wf 1) mixedMeasuresChecked rfl True.intro).1
  exact ⟨t, path⟩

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

private def resetBody : Cmd Unit Counter :=
  .seq (.update (fun _ => 32)) (.call () decrement)

private def resetBook : Book Unit Counter Nat where
  body := fun _ => resetBody
  rank := fun _ n => n.val
  waits := fun _ => false
  marked := fun _ => false
  pre := fun _ _ => True
  post := fun _ _ _ => True

example : Steps (advance resetBook.body counterNoWait)
    (resetBook.body (), 31) (resetBook.body (), 31) :=
  .more rfl (.more rfl (.more rfl (.refl _)))

-- The reset establishes 32 at the call, but the call's obligation compares
-- the evaluated actual with the entry rank carried through the sequence.
example : ¬ Checked resetBook (· < ·) counterNoWait (resetBook.rank () 31) false
    (resetBook.body ()) (· = 31) (fun _ => True) := by
  intro checked
  change Checked resetBook (· < ·) counterNoWait (resetBook.rank () 31) false
    resetBody (· = 31) (fun _ => True) at checked
  unfold resetBody at checked
  cases checked with
  | seq updated called =>
      cases updated with
      | update reset =>
          cases called with
          | call _ _ transfer _ =>
              have smaller := (transfer 32 (reset 31 rfl)).2
              change (31 : Nat) < 31 at smaller
              exact Nat.lt_irrefl 31 smaller

private def resetControlEntry : Counter := 32

-- The same body checks for one activation whose entry is 32.
example : Checked resetBook (· < ·) counterNoWait (resetBook.rank () resetControlEntry) false
    (resetBook.body ()) (· = resetControlEntry) (fun _ => True) := by
  apply Checked.seq (M := (· = 32))
  · exact .update (fun _ _ => rfl)
  · refine .call rfl (by simp [resetBook]) ?_ (fun _ _ _ _ => True.intro)
    intro n atCall
    rw [atCall]
    have strict : (31 : Nat) < resetControlEntry.val := by decide
    exact ⟨True.intro, strict⟩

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

private def gateReady (s : Nat) : Bool := s == 2

private def gateAttempts : Nat → Nat
  | 0 => 2
  | _ + 1 => 1

private def awaitingBody : Cmd Unit Nat :=
  .seq (.await .host) (.seq (.await .join) (.atomic .done gateReady .done))

private def awaiting : Book Unit Nat (Nat × Tuple 1) where
  body := fun _ => awaitingBody
  rank := fun _ _ => (0, 0, ())
  waits := fun _ => true
  marked := fun _ => false
  pre := fun _ _ => True
  post := fun _ _ t => t = 2

private theorem awaitingChecked :
    CheckedBook awaiting (componentOrder 1) resolvedWait true := by
  intro f start _ _ _
  have gate : Checked awaiting (componentOrder 1) resolvedWait (0, 0, ()) true
      (.atomic .done gateReady .done) (fun _ => True) (· = 2) := by
    apply Checked.atomic (M := (· = 2)) gateAttempts
    · intro s _
      cases s <;> exact ⟨_, rfl⟩
    · intro before
      apply Checked.done
      rintro s ⟨origin, _, count, got⟩
      cases origin with
      | zero =>
          have value : s = 1 := (Option.some.inj got).symm
          subst s
          rw [← count]
          simp [gateReady, gateAttempts]
      | succ origin =>
          have value : s = 2 := (Option.some.inj got).symm
          subst s
          simp [gateReady]
    · exact .done (fun _ h => h)
  exact .seq (.await (fun s _ => ⟨s, rfl, True.intro⟩))
    (.seq (.await (fun s _ => ⟨s, rfl, True.intro⟩)) gate)

example (n : Nat) : ∃ t, Finishes awaiting.body resolvedWait (.call () id) n t ∧ t = 2 :=
  (A (componentOrder_wf 1) awaitingChecked rfl (by trivial)).1

example : Steps (advance awaiting.body resolvedWait)
    (.atomic .done gateReady .done, 0) (.atomic .done gateReady .done, 1) :=
  .more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.refl _)))))

example : advance noFunctions.body counterNoWait (.await .host, 0) = none := by rfl
example : advance awaiting.body resolvedWait (.await .join, 2) = some (.done, 2) := by rfl

end ExecutionExamples

#print axioms A
#print axioms B
#print axioms Expr.fixedWidthFinite
#print axioms ImageTuple.Lex.componentRanked
#print axioms Part.smaller

end TerminationResearch

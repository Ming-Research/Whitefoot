module

public import Whitefoot.DescriptorShape
public import Whitefoot.DescribeProof.RowCalls
public import Whitefoot.DescribeProof.Forms.Evaluating

/-!
# A row consumes what its call moves (part L8, #2162)

The symbolic code moves whole bindings among the acts that evaluate a call's
arguments. The row of the statement evaluates the same trees, so where it ends in
that call it has consumed each of those bindings (`Taken`, `taken_event`). The two
walks meet at the atom that moves the binding: the acts have the move only where the
argument holds such an atom (`walks_moved`), and a row that evaluates the argument
consumes the binding or stops (`Moves`). The first argument of an in-place update
is evaluated as a place whose value the row takes, so `ArgMoves` speaks of both.
-/

@[expose] public section


namespace Kernel.DescribeProof.MovedRows

open _root_.Kernel.DescribeProof.Formed

/-! ## Rows that consume a place before they end in a call -/

/-- A row's end is no call. -/
def NoCall : Control SourcePt → Prop
  | .call .. => False
  | _ => True

/-- Each way through the row to a call consumes the place `pl`. -/
inductive Taken (pl : Place) : Row SourcePt → Prop
  | here (k : Held → Row SourcePt) (mark : Bool) : Taken pl (.consume pl k mark)
  | read (p : Place) (k : Held → Row SourcePt) : (∀ h, Taken pl (k h)) → Taken pl (.read p k)
  | consume (p : Place) {mark : Bool} (k : Held → Row SourcePt) : (∀ h, Taken pl (k h)) → Taken pl (.consume p k mark)
  | write (p : Place) (v : Held) (next : Row SourcePt) : Taken pl next → Taken pl (.write p v next)
  | claim (p : Place) (update : Held → Option Held) (k : Held → Row SourcePt) :
      (∀ h, Taken pl (k h)) → Taken pl (.claim p update k)
  | outside (why : String) : Taken pl (.outside why)
  | finish (c : Control SourcePt) : NoCall c → Taken pl (.finish c)

theorem Taken.of_quiet {pl : Place} {row : Row SourcePt} (h : RowFinishes NoCall row) : Taken pl row := by
  induction h with
  | read p k _ ih => exact .read p k ih
  | consume p k _ ih => exact .consume p k ih
  | write p v next _ ih => exact .write p v next ih
  | claim p u k _ ih => exact .claim p u k ih
  | outside why => exact .outside why
  | finish c hq => exact .finish c hq

/-- A row that ends in a call has a record of the consumption. -/
theorem taken_event (r : StrandReach) {pl : Place} {row : Row SourcePt} (h : Taken pl row) :
    ∀ {s : Store} {acc : List RowEvent} {s' : Store} {evs : List RowEvent} {entry resume : SourcePt}
      {args : List (String × Held)} {dests : List Place},
      execRow r row s acc = .ok s' evs (.call entry args dests resume) →
        ∃ a ∈ RowEvent.accesses evs, a.kind = .consume ∧ a.place = pl.redirectBy r.redirect := by
  induction h with
  | here k mark =>
    intro s acc s' evs entry resume args dests h
    simp only [execRow] at h
    split at h
    · obtain ⟨more, eq⟩ := own_execRow_extends _ _ _ _ _ _ _ h
      refine ⟨{ kind := .consume, place := pl.redirectBy r.redirect, updateTarget := mark }, ?_, rfl, rfl⟩
      rw [eq]
      exact List.mem_filterMap.2 ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)), rfl⟩
    · cases h
  | read p k _ ih =>
    intro s acc s' evs entry resume args dests h
    simp only [execRow] at h
    split at h <;> first
      | exact ih _ h
      | cases h
  | consume p k _ ih =>
    intro s acc s' evs entry resume args dests h
    simp only [execRow] at h
    split at h <;> first
      | exact ih _ h
      | cases h
  | write p v next _ ih =>
    intro s acc s' evs entry resume args dests h
    simp only [execRow] at h
    split at h <;> first
      | exact ih h
      | cases h
  | claim p u k _ ih =>
    intro s acc s' evs entry resume args dests h
    simp only [execRow] at h
    split at h <;> (try split at h) <;> (try split at h) <;> first
      | exact ih _ h
      | cases h
  | outside why =>
    intro s acc s' evs entry resume args dests h
    simp [execRow] at h
  | finish c hq =>
    intro s acc s' evs entry resume args dests h
    simp only [execRow, RowResult.ok.injEq] at h
    rw [h.2.2] at hq
    exact hq.elim

namespace Taken

variable {pl : Place} {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)} {fuel : Nat}

theorem related (pl : Place) : OperandRelation (fun r (_ : Row SourcePt) => Taken pl r) where
  outside := fun why => .outside why
  read := by
    intro p k l h
    exact .read p k h
  consume := by
    intro p k l mark h
    exact .consume p k h

theorem of_ite {c : Prop} [Decidable c] {a b : Row SourcePt} (ha : c → Taken pl a) (hb : ¬ c → Taken pl b) :
    Taken pl (if c then a else b) := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

theorem of_withAtom {n : Tree} {k : Held → Row SourcePt} (hk : ∀ h, Taken pl (k h)) :
    Taken pl (withAtom prm src act scope fuel n k) :=
  ((related pl).operands prm src act scope fuel).1 n k k hk

theorem of_withPlace {n : Tree} {k : KeyedPlace → Row SourcePt} (hk : ∀ q, Taken pl (k q)) :
    Taken pl (withPlace prm src act scope fuel n k) :=
  ((related pl).operands prm src act scope fuel).2.1 n k k hk

theorem of_withAtoms {ns : List Tree} {k : List Held → Row SourcePt} (hk : ∀ hs, Taken pl (k hs)) :
    Taken pl (withAtoms prm src act scope fuel ns k) :=
  (related pl).atoms prm src act scope fuel ns k k hk

theorem of_withArgs {args : List (String × Tree)} {k : List (String × Held) → Row SourcePt}
    (hk : ∀ hs, Taken pl (k hs)) : Taken pl (withArgs prm src act scope fuel args k) :=
  (related pl).args prm src act scope fuel args k k hk

theorem of_withHandles {ps : List Tree} {k : List ObjId → Row SourcePt} (hk : ∀ os, Taken pl (k os)) :
    Taken pl (withHandles prm src act scope fuel ps k) := by
  induction ps generalizing k with
  | nil =>
    rw [withHandles]
    exact hk []
  | cons p ps ih =>
    rw [withHandles]
    refine of_withPlace fun q => .read _ _ fun h => ?_
    split
    · exact ih fun os => hk (_ :: os)
    · exact .outside _

theorem of_writeAll {writes : List (Place × Held)} {next : Row SourcePt} (h : Taken pl next) :
    Taken pl (writeAll writes next) := by
  induction writes with
  | nil => exact h
  | cons w _ ih =>
    obtain ⟨p, v⟩ := w
    exact .write p v _ ih

theorem of_fromResult {r : Except String Owned} {k : Held → Row SourcePt} (hk : ∀ h, Taken pl (k h)) :
    Taken pl (fromResult r k) := by
  cases r with
  | ok v => exact hk (.owned v)
  | error why => exact .outside why

theorem of_withExpr {e : Tree} {k : Held → Row SourcePt} (hk : ∀ h, Taken pl (k h)) :
    Taken pl (withExpr prm src act scope fuel e k) := by
  simp only [withExpr]
  repeat' first
    | exact .outside _
    | exact hk _
    | exact of_withAtom hk
    | exact of_fromResult hk
    | exact .read _ _ fun _ => .read _ _ fun _ => .write _ _ _ (.write _ _ _ (hk _))
    | (apply of_withAtoms; intro)
    | split

theorem of_withExprs {es : List Tree} {k : List Held → Row SourcePt} (hk : ∀ hs, Taken pl (k hs)) :
    Taken pl (withExprs prm src act scope fuel es k) := by
  induction es generalizing k with
  | nil => exact hk []
  | cons e es ih =>
    rw [withExprs]
    apply of_withExpr
    intro
    apply ih
    exact fun _ => hk _

theorem of_propagateCont {outcome : Owned → Except String (Bool × Owned)} {onOk : Owned → Row SourcePt}
    {onErr : Held → Row SourcePt} (hok : ∀ x, Taken pl (onOk x)) (herr : ∀ h, Taken pl (onErr h)) (h : Held) :
    Taken pl (propagateCont outcome onOk onErr h) := by
  cases h with
  | owned v =>
    simp only [propagateCont]
    split <;> first | exact hok _ | exact herr _ | exact .outside _
  | ref _ => exact .outside _
  | range _ _ => exact .outside _

theorem of_takeOne {p : Place} {copy : Option Bool} {k : Held → Row SourcePt} (hk : ∀ h, Taken pl (k h)) :
    Taken pl (takeOne p copy k) := by
  cases copy with
  | none => exact .outside _
  | some copy =>
    cases copy with
    | false => exact .consume _ _ hk
    | true => exact .read _ _ hk

theorem of_takeHeld {ps : List (Place × Option Bool)} {k : List Held → Row SourcePt} (hk : ∀ hs, Taken pl (k hs)) :
    Taken pl (takeHeld ps k) := by
  induction ps generalizing k with
  | nil => exact hk []
  | cons e ps ih => exact of_takeOne fun _ => ih fun _ => hk _

end Taken

/-! ## Trees whose evaluation consumes a binding -/

section Trees

variable (prm : RowParams) (src : Source) (names : List (String × String)) (root : String)

/-- A row that evaluates the atom `a` consumes the binding `root` before it goes on,
or stops, and a name in scope is of the binding. Where the atom is a place, one that
goes on from the place does too: a borrow of the entries a key set selects evaluates
the set's place so [OP-4]. -/
def Moves (a : Tree) : Prop :=
  a.kids ≠ [] ∧ (∀ (act : ActId) (fuel : Nat) (k : Held → Row SourcePt),
    Taken (Place.binding act root) (withAtom prm src act names fuel a k)) ∧
    (∃ y, List.lookup y names = some root) ∧ ∀ p, a.kids = [p] → ∀ (act : ActId) (fuel : Nat)
      (k : KeyedPlace → Row SourcePt), Taken (Place.binding act root) (withPlace prm src act names fuel p k)

/-- One of the offsets of the step `s` does. -/
def StepMoves (s : Tree) : Prop :=
  (∃ o a more, s.kids = .leaf o :: a :: more ∧ Moves prm src names root a) ∨
    ∃ lo hi, rangeEnds? s = some (lo, hi) ∧ Moves prm src names root hi

/-- One of the steps of the place `p` does. -/
def PlaceMoves (p : Tree) : Prop :=
  ∃ x steps, p.kids = .node "pbase" [.leaf x] :: steps ∧ ∃ s ∈ steps, StepMoves prm src names root s

/-- A tree that is no place, whose evaluation stops, or one that `PlaceMoves`
speaks of. -/
def Reaches (p : Tree) : Prop :=
  ∀ x steps, p.kids = .node "pbase" [.leaf x] :: steps → ∃ s ∈ steps, StepMoves prm src names root s

/-- A row that evaluates `a` as an argument consumes the binding, and so does one
that takes the value of the place an in-place update names by it [OP-12]. -/
def ArgMoves (a : Tree) : Prop :=
  Moves prm src names root a ∧ ∀ p m, updatedPlace? a = some (p, m) →
    ∀ (act : ActId) (fuel : Nat) (enter : Place → Held → Row SourcePt),
      Taken (Place.binding act root) (takeUpdated prm src act names fuel p m enter)

end Trees

section Evaluated

variable {prm : RowParams} {src : Source} {names : List (String × String)} {root : String}

theorem PlaceMoves.reaches {p : Tree} (h : PlaceMoves prm src names root p) : Reaches prm src names root p := by
  obtain ⟨x, steps, kids, moves⟩ := h
  intro x' steps' kids'
  rw [kids] at kids'
  cases kids'
  exact moves

theorem range_ends {s lo hi : Tree} (h : rangeEnds? s = some (lo, hi)) :
    ∃ o rest, s.kids = .leaf o :: lo :: rest ∧ hasNode rest "range_tail" = true := by
  unfold rangeEnds? at h
  split at h
  · rename_i o lo' rest kids
    split at h
    · rename_i q t hi' found
      cases h
      refine ⟨o, rest, kids, ?_⟩
      have is := List.find?_some found
      unfold hasNode
      exact List.any_eq_true.2 ⟨_, List.mem_of_find?_eq_some found, is⟩
    · cases h
  · cases h

theorem StepMoves.shape {s : Tree} (h : StepMoves prm src names root s) :
    ∃ o a more, s.kids = .leaf o :: a :: more ∧ (a.kids ≠ [] ∨ hasNode more "range_tail" = true) := by
  rcases h with ⟨o, a, more, kids, moves⟩ | ⟨lo, hi, ends, _⟩
  · exact ⟨o, a, more, kids, .inl moves.1⟩
  · obtain ⟨o, rest, kids, range⟩ := range_ends ends
    exact ⟨o, lo, rest, kids, .inr range⟩

/-- A step of a referent evaluates nothing. -/
theorem StepMoves.no_referent {s : Tree} (h : StepMoves prm src names root s) : isReferentStep s = false := by
  obtain ⟨o, a, more, kids, _⟩ := h.shape
  unfold isReferentStep
  rw [kids]

/-- Neither does a name. -/
theorem StepMoves.no_name {s : Tree} (h : StepMoves prm src names root s) {o t : Tok}
    (kids : s.kids = [.leaf o, .leaf t]) : False := by
  obtain ⟨o', a, more, kids', some_⟩ := h.shape
  rw [kids] at kids'
  cases kids'
  simp [Tree.kids, hasNode] at some_

theorem StepMoves.no_payload {s : Tree} (h : StepMoves prm src names root s) {o t o' t' : Tok}
    (kids : s.kids = [.leaf o, .leaf t, .leaf o', .leaf t']) : False := by
  obtain ⟨_, a, more, kids', some_⟩ := h.shape
  rw [kids] at kids'
  cases kids'
  simp [Tree.kids, hasNode, Tree.prod] at some_

/-- The offset of a subscript is what moves. -/
theorem StepMoves.offset {s : Tree} (h : StepMoves prm src names root s) {o : Tok} {a : Tree} {more : List Tree}
    (kids : s.kids = .leaf o :: a :: more) (plain : hasNode more "range_tail" = false) :
    Moves prm src names root a := by
  rcases h with ⟨_, _, _, kids', moves⟩ | ⟨lo, hi, ends, _⟩
  · rw [kids] at kids'
    cases kids'
    exact moves
  · obtain ⟨_, _, kids', range⟩ := range_ends ends
    rw [kids] at kids'
    cases kids'
    rw [plain] at range
    cases range

/-- One of the endpoints of a range step is. -/
theorem StepMoves.ends {s : Tree} (h : StepMoves prm src names root s) {lo hi : Tree}
    (ends : rangeEnds? s = some (lo, hi)) : Moves prm src names root lo ∨ Moves prm src names root hi := by
  rcases h with ⟨_, _, _, kids, moves⟩ | ⟨lo', hi', ends', moves⟩
  · obtain ⟨_, _, kids', _⟩ := range_ends ends
    rw [kids] at kids'
    cases kids'
    exact .inl moves
  · rw [ends] at ends'
    cases ends'
    exact .inr moves

theorem steps_taken (act : ActId) : ∀ (fuel : Nat),
    (∀ p ss (k : KeyedPlace → Row SourcePt), (∃ s ∈ ss, StepMoves prm src names root s) →
      Taken (Place.binding act root) (withSteps prm src act names fuel p ss k)) ∧
    (∀ h s ss (k : KeyedPlace → Row SourcePt),
      (StepMoves prm src names root s ∨ ∃ x ∈ ss, StepMoves prm src names root x) →
        Taken (Place.binding act root) (withRangeStep prm src act names fuel h s ss k)) ∧
    (∀ h ss (k : KeyedPlace → Row SourcePt), (∃ s ∈ ss, StepMoves prm src names root s) →
      Taken (Place.binding act root) (withElement prm src act names fuel h ss k))
  | 0 => by
    refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp only [withSteps, withRangeStep, withElement] <;> exact .outside _
  | fuel + 1 => by
    obtain ⟨steps, range, element⟩ := steps_taken act fuel
    have split_ : ∀ {s : Tree} {rest : List Tree}, (∃ x ∈ s :: rest, StepMoves prm src names root x) →
        StepMoves prm src names root s ∨ ∃ x ∈ rest, StepMoves prm src names root x := by
      rintro s rest ⟨x, mem, moves⟩
      rcases List.mem_cons.1 mem with rfl | mem
      · exact .inl moves
      · exact .inr ⟨x, mem, moves⟩
    refine ⟨?_, ?_, ?_⟩
    · intro p ss k some_
      cases ss with
      | nil => obtain ⟨_, mem, _⟩ := some_; cases mem
      | cons s rest =>
        have key := split_ some_
        rw [withSteps]
        split
        · rename_i kids
          have later := key.resolve_left fun m => m.no_name kids
          split
          · exact steps _ _ _ later
          · exact .outside _
        · rename_i kids
          have later := key.resolve_left fun m => m.no_payload kids
          split
          · exact steps _ _ _ later
          · exact .outside _
        · rename_i kids
          have later := key.resolve_left fun m => by
            have no := m.no_referent
            unfold isReferentStep at no
            rw [kids] at no
            cases no
          refine .read _ _ fun h => ?_
          split
          · split
            · exact steps _ _ _ later
            · exact .outside _
          · split
            · exact range _ _ _ _ (split_ later)
            · exact element _ _ _ later
          · exact .outside _
          · exact .outside _
        · rename_i o a more _ _ kids
          split
          · exact range _ _ _ _ key
          · rename_i plain
            split
            · rcases key with here | later
              · exact (here.offset kids (Bool.eq_false_iff.2 plain)).2.1 act fuel _
              · refine Taken.of_withAtom fun h => ?_
                simp only [withSlot]
                repeat' first
                  | exact .outside _
                  | exact steps _ _ _ later
                  | (apply Taken.read; intro)
                  | split
            · rcases key with here | later
              · exact (here.offset kids (Bool.eq_false_iff.2 plain)).2.1 act fuel _
              · refine Taken.of_withAtom fun h => ?_
                split
                · exact (Taken.related _).keyBytes _ _ (fun _ => .outside "") fun _ => steps _ _ _ later
                · exact .outside _
            · exact .outside _
        · exact .outside _
    · intro h s ss k key
      rw [withRangeStep]
      split
      · rename_i lo hi ends
        rcases key with here | later
        · rcases here.ends ends with moves | moves
          · exact moves.2.1 act fuel _
          · exact Taken.of_withAtom fun _ => moves.2.1 act fuel _
        · exact Taken.of_withAtom fun _ => Taken.of_withAtom fun _ =>
            (Taken.related _).run _ _ _ _ _ (fun run => withElement prm src act names fuel run ss k)
              fun _ => element _ _ _ later
      · exact .outside _
    · intro h ss k some_
      cases ss with
      | nil => obtain ⟨_, mem, _⟩ := some_; cases mem
      | cons s rest =>
        have key := split_ some_
        rw [withElement]
        split
        · rename_i o a tail kids
          split
          · exact .outside _
          · split
            · exact .outside _
            · rename_i plain
              rcases key with here | later
              · exact (here.offset kids (Bool.eq_false_iff.2 plain)).2.1 act fuel _
              · refine Taken.of_withAtom fun i => ?_
                repeat' first
                  | exact .outside _
                  | exact steps _ _ _ later
                  | split
        · exact .outside _

theorem place_taken {p : Tree} (h : Reaches prm src names root p) (act : ActId) (fuel : Nat)
    (k : KeyedPlace → Row SourcePt) : Taken (Place.binding act root) (withPlace prm src act names fuel p k) := by
  cases fuel with
  | zero => rw [withPlace]; exact .outside _
  | succ fuel =>
    rw [withPlace]
    split
    · rename_i x steps kids
      split
      · exact (steps_taken act fuel).1 _ _ _ (h x steps kids)
      · exact .outside _
    · exact .outside _

/-- A place without its last step, which evaluates nothing, moves what it did. -/
theorem Reaches.shorter {p : Tree} (h : Reaches prm src names root p) {s : Tree} (last : p.kids.getLast? = some s)
    (still : ¬ StepMoves prm src names root s) (pr : String) :
    Reaches prm src names root (.node pr p.kids.dropLast) := by
  intro x steps kids
  have kids : p.kids.dropLast = .node "pbase" [.leaf x] :: steps := kids
  have whole : p.kids = .node "pbase" [.leaf x] :: (steps ++ [s]) := by
    obtain ⟨init, eq⟩ := List.getLast?_eq_some_iff.1 last
    rw [eq, List.dropLast_concat] at kids
    rw [eq, kids, List.cons_append]
  obtain ⟨t, mem, moves⟩ := h x _ whole
  rcases List.mem_append.1 mem with mem | mem
  · exact ⟨t, mem, moves⟩
  · rw [List.mem_singleton.1 mem] at moves
    exact absurd moves still

theorem PlaceMoves.longer {pr : String} {p : Tree} (h : PlaceMoves prm src names root (.node pr p.kids.dropLast)) :
    PlaceMoves prm src names root p := by
  obtain ⟨x, steps, kids, t, mem, moves⟩ := h
  have kids : p.kids.dropLast = .node "pbase" [.leaf x] :: steps := kids
  cases last : p.kids.getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff.1 last] at kids
    cases kids
  | some s =>
    obtain ⟨init, eq⟩ := List.getLast?_eq_some_iff.1 last
    rw [eq, List.dropLast_concat] at kids
    exact ⟨x, steps ++ [s], by rw [eq, kids, List.cons_append], t, List.mem_append_left _ mem, moves⟩

theorem referent_last {ks : List Tree} (h : (ks.drop 1).getLast?.any isReferentStep = true) :
    ∃ s, ks.getLast? = some s ∧ isReferentStep s = true := by
  obtain ⟨s, last, is⟩ := (Option.any_eq_true _ _).1 h
  refine ⟨s, ?_, is⟩
  cases ks with
  | nil => cases last
  | cons k ks =>
    have last : ks.getLast? = some s := last
    rw [List.getLast?_cons, last]
    rfl

theorem holder_reaches {b holder : Tree} (h : Reaches prm src names root b) (is : referentHolder? b = some holder) :
    Reaches prm src names root holder := by
  unfold referentHolder? at is
  split at is
  · rename_i referent
    cases is
    obtain ⟨s, last, ref⟩ := referent_last referent
    refine h.shorter last (fun m => ?_) _
    rw [m.no_referent] at ref
    cases ref
  · cases is

/-- What a borrow's run is made of. -/
theorem run_shape {p : Tree} {run : RunBorrow} (h : runBorrow? p = some run) :
    ∃ last, p.kids.getLast? = some last ∧ rangeEnds? last = some (run.lo, run.hi) ∧
      run.base = .node p.prod p.kids.dropLast ∧
        ∀ holder, run.holder = some holder → referentHolder? run.base = some holder := by
  unfold runBorrow? at h
  obtain ⟨last, hl, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · rename_i o lo rest kids
    obtain ⟨tail, found, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · rename_i d hi
      cases h
      refine ⟨last, hl, ?_, rfl, fun holder is => ?_⟩
      · unfold rangeEnds?
        rw [kids]
        dsimp only
        rw [found]
      · dsimp only at is
        unfold referentHolder?
        exact is
    · cases h
  · cases h

theorem run_taken {p : Tree} {run : RunBorrow} (is : runBorrow? p = some run) (h : Reaches prm src names root p)
    (act : ActId) (fuel : Nat) (k : Held → Row SourcePt) :
    Taken (Place.binding act root) (withRunOf prm src act names fuel run k) := by
  cases fuel with
  | zero => rw [withRunOf]; exact .outside _
  | succ fuel =>
    obtain ⟨last, hl, ends, base, holder⟩ := run_shape is
    rw [withRunOf]
    by_cases moves : StepMoves prm src names root last
    · refine Taken.of_withPlace fun q => ?_
      refine (Taken.related _).runBase _ _ _ (fun base => withAtom prm src act names fuel run.lo fun lo =>
        withAtom prm src act names fuel run.hi fun hi => withRun (prm.subscript src run.step) base lo hi k) fun _ => ?_
      rcases moves.ends ends with moves | moves
      · exact moves.2.1 act fuel _
      · exact Taken.of_withAtom fun _ => moves.2.1 act fuel _
    · have there : Reaches prm src names root run.base := by
        rw [base]
        exact h.shorter hl moves _
      refine place_taken ?_ act fuel _
      cases held : run.holder with
      | none => exact there
      | some x => exact holder_reaches there (holder x held)

theorem measured_shape {p b : Tree} {how : MeasureRead} (h : measured? prm src p = some (b, how)) :
    b = .node p.prod p.kids.dropLast ∧ ∃ s o t, p.kids.getLast? = some s ∧ s.kids = [.leaf o, .leaf t] := by
  unfold measured? at h
  obtain ⟨⟨b', s⟩, last, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 h
  cases eq
  unfold namedLast? at last
  split at last
  · rename_i s' at_
    split at last
    · rename_i o t kids
      cases last
      exact ⟨rfl, s, o, t, at_, kids⟩
    · cases last
  · cases last

theorem measured_reaches {p b : Tree} {how : MeasureRead} (h : measured? prm src p = some (b, how))
    (reaches : Reaches prm src names root p) : Reaches prm src names root b := by
  obtain ⟨rfl, s, o, t, last, kids⟩ := measured_shape h
  exact reaches.shorter last (fun m => m.no_name kids) _

theorem paged_reaches {b owner : Tree} (h : pagedOwner? b = some owner)
    (reaches : Reaches prm src names root b) : Reaches prm src names root owner := by
  obtain ⟨rfl, s, o, t, last, kids, _⟩ := paged_shape h
  exact reaches.shorter last (fun m => m.no_name kids) _

/-- What moves in the place a measure is of moves in the measure's base. -/
theorem owner_moves {b : Tree} (how : MeasureRead) (h : PlaceMoves prm src names root (how.owner b)) :
    PlaceMoves prm src names root b := by
  cases how with
  | pages path size =>
    simp only [MeasureRead.owner] at h
    cases paged : pagedOwner? b with
    | none =>
      rw [paged] at h
      exact h
    | some owner =>
      rw [paged] at h
      obtain ⟨rfl, _⟩ := paged_shape paged
      exact PlaceMoves.longer h
  | _ => exact h

/-- What a borrow of the entries a key set selects is made of. -/
theorem entries_shape {key : Tree → Option KeyOffset} {p map set : Tree} (h : entriesBorrow? key p = some (map, set)) :
    map = .node p.prod p.kids.dropLast ∧ ∃ last o c, p.kids.getLast? = some last ∧
      last.kids = [.leaf o, .node "atom" [set], .leaf c] := by
  unfold entriesBorrow? at h
  obtain ⟨⟨map', step, set'⟩, last, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  split at h
  · cases h
    unfold placedLast? at last
    split at last
    · next l hl =>
      split at last
      · next o ks c hk =>
        cases last
        exact ⟨rfl, _, o, c, hl, hk⟩
      · cases last
    · cases last
  · cases h

/-- A borrow is no place, so a row that evaluates it as one stops. -/
theorem borrow_stops {pl : Place} {o p : Tree} (place : ∃ x steps, p.kids = .node "pbase" [.leaf x] :: steps)
    (act : ActId) (fuel : Nat) (k : KeyedPlace → Row SourcePt) :
    Taken pl (withPlace prm src act names fuel (.node "borrow_expr" [o, p]) k) := by
  obtain ⟨x0, steps0, kids0⟩ := place
  cases fuel with
  | zero => rw [withPlace]; exact .outside _
  | succ fuel =>
    rw [withPlace]
    split
    · rename_i x steps kids
      have kids : [o, p] = Tree.node "pbase" [.leaf x] :: steps := kids
      cases kids
      split
      · cases fuel with
        | zero => rw [withSteps]; exact .outside _
        | succ fuel =>
          rw [withSteps]
          simp only [kids0]
          exact .outside _
      · exact .outside _
    · exact .outside _

/-- A borrow of such a place consumes it too. -/
theorem borrow_taken {a o p : Tree} (kids : a.kids = [.node "borrow_expr" [o, p]])
    (there : Reaches prm src names root p) (act : ActId) (fuel : Nat) (k : Held → Row SourcePt) :
    Taken (Place.binding act root) (withAtom prm src act names fuel a k) := by
  cases fuel with
  | zero => rw [withAtom]; exact .outside _
  | succ fuel =>
    simp only [withAtom, kids]
    split
    · rename_i run is
      exact run_taken is there act fuel _
    · split
      · rename_i map set chosen
        obtain ⟨rfl, last, o', c, hl, kids'⟩ := entries_shape chosen
        by_cases moves : StepMoves prm src names root last
        · refine Taken.of_withPlace fun _ => ?_
          exact (moves.offset kids' (by simp [hasNode, Tree.prod])).2.2.2 set rfl act fuel _
        · exact place_taken (there.shorter hl moves _) act fuel _
      · split
        · rename_i b measure
          split
          · rename_i holder is
            exact place_taken (holder_reaches (measured_reaches measure there) is) act fuel _
          · exact .outside _
        · split
          · rename_i d desc
            obtain ⟨s,last,shape⟩ := descriptor_shape desc
            rcases shape with ⟨_,_,pair,_,b⟩ | ⟨_,a,_,step,e,b⟩
            · rw [b]
              exact place_taken (there.shorter last (fun m => m.no_name pair) _) act fuel _
            · by_cases moves : StepMoves prm src names root s
              · rw [e]
                refine Taken.of_withPlace fun _ => ?_
                exact (moves.offset step (by simp [hasNode, Tree.prod])).2.1 act fuel _
              · have prior := there.shorter last moves p.prod
                rcases b with b | ⟨u,_,_,prev,pair,b⟩
                · rw [b]
                  exact place_taken prior act fuel _
                · rw [b]
                  exact place_taken (prior.shorter (s := u) prev (fun m => m.no_name pair) _) act fuel _
          · exact place_taken there act fuel _

/-- Where a place's steps consume the binding, so does each atom of the place: a
move, a borrow, a read of it and of its measure. -/
theorem atom_moves {a p : Tree} (h : PlaceMoves prm src names root p) (form : (∃ o, a.kids = [.leaf o, p]) ∨
    (∃ o, a.kids = [.node "borrow_expr" [o, p]]) ∨ a.kids = [p]) : Moves prm src names root a := by
  obtain ⟨x0, steps0, kids0, s0, mem0, moves0⟩ := id h
  have named : ∃ y, List.lookup y names = some root := by
    rcases id moves0 with ⟨_, _, _, _, m⟩ | ⟨_, _, _, m⟩ <;> exact m.2.2.1
  refine ⟨by rcases form with ⟨_, eq⟩ | ⟨_, eq⟩ | eq <;> simp [eq], fun act fuel k => ?_, named,
    fun q kids act fuel k => ?_⟩
  rotate_left
  · rcases form with ⟨_, eq⟩ | ⟨o, eq⟩ | eq <;> rw [kids] at eq
    · simp at eq
    · cases eq
      exact borrow_stops ⟨x0, steps0, kids0⟩ act fuel k
    · cases eq
      exact place_taken h.reaches act fuel k
  cases fuel with
  | zero => rw [withAtom]; exact .outside _
  | succ fuel =>
    by_cases borrow : ∃ o q, a.kids = [.node "borrow_expr" [o, q]]
    · obtain ⟨o, q, kids⟩ := borrow
      refine borrow_taken kids ?_ act (fuel + 1) k
      rcases form with ⟨_, eq⟩ | ⟨_, eq⟩ | eq
      · rw [kids] at eq; simp at eq
      · rw [kids] at eq
        cases eq
        exact h.reaches
      · rw [kids] at eq
        cases eq
        have kids0 : [o, q] = Tree.node "pbase" [.leaf x0] :: steps0 := kids0
        cases kids0
        rw [List.mem_singleton.1 mem0] at moves0
        obtain ⟨_, _, _, kids1, _⟩ := moves0.shape
        intro x steps kids2
        rw [kids1] at kids2
        cases kids2
    have other : ∀ o q, a.kids ≠ [.node "borrow_expr" [o, q]] := fun o q kids => borrow ⟨o, q, kids⟩
    rw [withAtom]
    split
    · rename_i t kids
      rcases form with ⟨_, eq⟩ | ⟨_, eq⟩ | eq
      · rw [kids] at eq; simp at eq
      · rw [kids] at eq; simp at eq
      · rw [kids] at eq
        cases eq
        simp [Tree.kids] at kids0
    · rename_i o p' kids
      have same : p' = p := by
        rcases form with ⟨_, eq⟩ | ⟨_, eq⟩ | eq
        · rw [kids] at eq; cases eq; rfl
        · rw [kids] at eq; simp at eq
        · rw [kids] at eq; simp at eq
      subst same
      exact place_taken h.reaches act fuel _
    · rename_i o p' kids
      exact absurd kids (other _ _)
    · rename_i p' noBorrow noLeaf kids
      have same : p' = p := by
        rcases form with ⟨_, eq⟩ | ⟨o, eq⟩ | eq
        · rw [kids] at eq; simp at eq
        · rw [kids] at eq
          cases eq
          first
            | exact absurd rfl (noBorrow _ _)
            | exact absurd rfl (noLeaf _ _)
            | exact (noBorrow _ _ rfl).elim
            | exact (noLeaf _ _ rfl).elim
        · rw [kids] at eq; cases eq; rfl
      subst same
      have there := h.reaches
      split
      · rename_i b n measure
        exact place_taken (measured_reaches measure there) act fuel _
      · rename_i b path measure
        exact place_taken (measured_reaches measure there) act fuel _
      · rename_i b path size measure
        split
        · rename_i owner is
          exact place_taken (paged_reaches is (measured_reaches measure there)) act fuel _
        · exact .outside _
      · rename_i b measure
        have inner := measured_reaches measure there
        split
        · rename_i run is
          exact run_taken is inner act fuel _
        · split
          · rename_i holder is
            exact place_taken (holder_reaches inner is) act fuel _
          · split
            · exact borrow_taken rfl inner act fuel _
            · exact .outside _
      · rename_i b measure
        have inner := measured_reaches measure there
        split
        · rename_i holder is
          exact place_taken (holder_reaches inner is) act fuel _
        · exact .outside _
      · exact place_taken there act fuel _
    · exact .outside _

theorem updated_shape {a p : Tree} {m : Bool} (h : updatedPlace? a = some (p, m)) :
    (∃ o, a.kids = [.leaf o, p]) ∨ a.kids = [p] := by
  unfold updatedPlace? at h
  split at h
  · rename_i o p' kids
    cases h
    exact .inl ⟨o, kids⟩
  · rename_i p' kids
    cases h
    exact .inr kids
  · cases h

theorem arg_moves {a p : Tree} (h : PlaceMoves prm src names root p) (form : (∃ o, a.kids = [.leaf o, p]) ∨
    (∃ o, a.kids = [.node "borrow_expr" [o, p]]) ∨ a.kids = [p]) : ArgMoves prm src names root a := by
  refine ⟨atom_moves h form, fun q m updated act fuel enter => ?_⟩
  unfold takeUpdated
  have at_ : q = p ∨ ∃ o, q = .node "borrow_expr" [o, p] := by
    rcases updated_shape updated with ⟨_, kids⟩ | kids <;> rcases form with ⟨_, eq⟩ | ⟨_, eq⟩ | eq <;>
      rw [kids] at eq <;> first
        | (cases eq; exact .inl rfl)
        | (cases eq; exact .inr ⟨_, rfl⟩)
        | simp at eq
  rcases at_ with rfl | ⟨o, rfl⟩
  · exact place_taken h.reaches act fuel _
  · obtain ⟨x0, steps0, kids0, _⟩ := h
    exact borrow_stops ⟨x0, steps0, kids0⟩ act fuel _

/-- An atom that moves the whole binding consumes it. -/
theorem whole_moves {a p : Tree} {o x : Tok} (kids : a.kids = [.leaf o, p]) (base : p.kids = [.node "pbase" [.leaf x]])
    (names_ : List.lookup x.text names = some root) : ArgMoves prm src names root a := by
  have taken : ∀ (act : ActId) (fuel : Nat) (k : KeyedPlace → Row SourcePt),
      (∀ q : KeyedPlace, q.place = Place.binding act root → Taken (Place.binding act root) (k q)) →
        Taken (Place.binding act root) (withPlace prm src act names fuel p k) := by
    intro act fuel k hk
    cases fuel with
    | zero => rw [withPlace]; exact .outside _
    | succ fuel =>
      rw [withPlace, base]
      simp only [names_]
      cases fuel with
      | zero => rw [withSteps]; exact .outside _
      | succ fuel => rw [withSteps]; exact hk _ rfl
  refine ⟨⟨by simp [kids], fun act fuel k => ?_, ⟨x.text, names_⟩, fun q one => by simp [kids] at one⟩,
    fun q m updated act fuel enter => ?_⟩
  · cases fuel with
    | zero => rw [withAtom]; exact .outside _
    | succ fuel =>
      rw [withAtom, kids]
      dsimp only
      refine taken act fuel _ fun q at_ => ?_
      rw [at_]
      exact .here _ _
  · have same : q = p := by
      rcases updated_shape updated with ⟨_, eq⟩ | eq <;> rw [kids] at eq
      · cases eq; rfl
      · simp at eq
    subst same
    have moves : m = true := by
      unfold updatedPlace? at updated
      rw [kids] at updated
      cases updated
      rfl
    subst moves
    unfold takeUpdated
    refine taken act fuel _ fun q at_ => ?_
    rw [ite_eq_left rfl, at_]
    exact .here _ _

end Evaluated

/-! ## The acts of an evaluation -/

section Acts

variable {σ : StateSetting} {prm : RowParams} {src : Source}

/-- One of the acts moves the whole binding `root`. -/
def MovedAmong (root : String) (acts : List (Act σ)) : Prop := ∃ ver, Act.write root [] .consumed ver ∈ acts

theorem moved_append {root : String} {xs ys : List (Act σ)} (h : MovedAmong root (xs ++ ys)) :
    MovedAmong root xs ∨ MovedAmong root ys := by
  obtain ⟨ver, mem⟩ := h
  exact (List.mem_append.1 mem).imp (⟨ver, ·⟩) (⟨ver, ·⟩)

theorem moved_nil {root : String} : ¬ MovedAmong root ([] : List (Act σ)) := fun ⟨_, mem⟩ => by cases mem

theorem moved_cons {root : String} {a : Act σ} {xs : List (Act σ)} (h : MovedAmong root (a :: xs))
    (quiet : ∀ ver, a ≠ .write root [] .consumed ver) : MovedAmong root xs := by
  obtain ⟨ver, mem⟩ := h
  rcases List.mem_cons.1 mem with eq | mem
  · exact absurd eq.symm (quiet ver)
  · exact ⟨ver, mem⟩

theorem moved_one {root : String} {a : Act σ} (quiet : ∀ ver, a ≠ .write root [] .consumed ver) :
    ¬ MovedAmong root [a] := fun h => moved_nil (moved_cons h quiet)

theorem reading_still (root : String) (q : PlaceAt) (name : String) :
    Gives (q.reading (σ := σ) name) fun a => ¬ MovedAmong root [a] := by
  unfold PlaceAt.reading
  split
  · exact gives_some (moved_one fun _ h => by cases h)
  · exact gives_map (gives_any _) fun _ _ => moved_one fun _ h => by cases h

theorem forming_still (root : String) (q : PlaceAt) (name : String) (ty : σ.Ty) (how : Option (Tree × MeasureRead)) :
    Gives (q.forming (σ := σ) name ty how) fun a => ¬ MovedAmong root [a] := by
  unfold PlaceAt.forming
  split
  · exact gives_some (moved_one fun _ h => by cases h)
  · exact gives_map (gives_any _) fun _ _ => moved_one fun _ h => by cases h

/-- The acts that select entries move what the acts that find the two places do. -/
theorem selecting_moved (root : String) (rd : ActReads σ) (name : String) (m set e : Tree) (as bs : List (Act σ))
    (p q : PlaceAt) : Gives (selectingActs rd name m set e as p bs q) fun x =>
      MovedAmong root x → MovedAmong root as ∨ MovedAmong root bs := by
  unfold selectingActs
  refine gives_bind (gives_any _) fun _ _ => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  refine gives_bind (forming_still root _ _ _ _) fun _ one => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  refine gives_bind (forming_still root _ _ _ _) fun _ two => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  refine gives_some fun moved => ?_
  rcases moved_append moved with moved | moved
  · rcases moved_append moved with moved | moved
    · exact .inl ((moved_append moved).resolve_right one)
    · exact .inr ((moved_append moved).resolve_right two)
  · exact absurd (moved_cons moved fun _ h => by cases h) (moved_one fun _ h => by cases h)

/-- Where the acts of a walk within `fuel` move the binding, the tree they evaluate
holds an atom that does. -/
structure WalksMoved (prm : RowParams) (src : Source) (rd : ActReads σ) (root : String) (fuel : Nat) : Prop where
  atom : ∀ name a, Gives (atomActs rd name fuel a) fun x => a.kids ≠ [] ∧
    (MovedAmong root x.1 → ArgMoves prm src rd.names root a)
  borrow : ∀ name a o p, a.kids = [.node "borrow_expr" [o, p]] → Gives (atomActs rd name fuel a) fun x =>
    MovedAmong root x.1 → PlaceMoves prm src rd.names root p
  run : ∀ name p run e, runBorrow? p = some run → Gives (runActs rd name fuel run e) fun x =>
    MovedAmong root x.1 → PlaceMoves prm src rd.names root p
  measure : ∀ name p b how, Gives (measureActs rd name fuel p b how) fun x =>
    MovedAmong root x → PlaceMoves prm src rd.names root b
  place : ∀ name p, Gives (placeActs rd name fuel p) fun x => (∃ x steps, p.kids = .node "pbase" [.leaf x] :: steps) ∧
    (MovedAmong root x.1 → PlaceMoves prm src rd.names root p) ∧
      (x.2.through = none → x.2.path = [] → ∀ r, x.2.root = some r →
        ∃ y : Tok, p.kids = [.node "pbase" [.leaf y]] ∧ List.lookup y.text rd.names = some r)
  steps : ∀ name j ss, Gives (stepsActs rd name fuel j ss) fun x =>
    (MovedAmong root x.1 → ∃ s ∈ ss, StepMoves prm src rd.names root s) ∧ (x.2 = [] → ss = [])

theorem walks_moved {rd : ActReads σ} (measure : rd.measure = measured? prm src) (root : String) :
    ∀ fuel, WalksMoved prm src rd root fuel
  | 0 => by
    refine ⟨fun _ _ => ?_, fun _ _ _ _ _ => ?_, fun _ _ _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ => ?_,
      fun _ _ _ => ?_⟩
    · unfold atomActs; exact gives_none
    · unfold atomActs; exact gives_none
    · unfold runActs; exact gives_none
    · unfold measureActs; exact gives_none
    · unfold placeActs; exact gives_none
    · unfold stepsActs; exact gives_none
  | fuel + 1 => by
    have ih := walks_moved measure root fuel
    have borrowed : ∀ name a o p, a.kids = [.node "borrow_expr" [o, p]] → Gives (atomActs rd name (fuel + 1) a) fun x =>
        MovedAmong root x.1 → PlaceMoves prm src rd.names root p := by
      intro name a o p kids
      unfold atomActs
      simp only [kids]
      split
      · rename_i run is
        exact gives_map (ih.run _ _ _ _ is) fun _ h => h
      · split
        · rename_i map set chosen
          obtain ⟨rfl, last, o', c, hl, kids'⟩ := entries_shape chosen
          refine gives_bind (ih.place _ _) fun ⟨_, _⟩ ofMap => ?_
          refine gives_bind (ih.place _ _) fun ⟨_, _⟩ ofSet => ?_
          refine gives_bind (selecting_moved root _ _ _ _ _ _ _ _ _) fun _ parts => gives_some fun m => ?_
          rcases parts m with m | m
          · exact (ofMap.2.1 m).longer
          · obtain ⟨x, steps, front⟩ := ofMap.1
            have front : p.kids.dropLast = .node "pbase" [.leaf x] :: steps := front
            obtain ⟨init, eq⟩ := List.getLast?_eq_some_iff.1 hl
            rw [eq, List.dropLast_concat] at front
            exact ⟨x, steps ++ [last], by rw [eq, front, List.cons_append], last, by simp,
              .inl ⟨o', .node "atom" [set], [.leaf c], kids', atom_moves (ofSet.2.1 m) (.inr (.inr rfl))⟩⟩
        · refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
          refine gives_bind (gives_any _) fun _ _ => ?_
          dsimp only
          split
          · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
            refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
            exact gives_some fun m => h.2.1 ((moved_append m).resolve_right (by
              rintro ⟨_, mem⟩
              simp [descriptorActs] at mem))
          · exact gives_bind (forming_still root _ _ _ _) fun _ h' => gives_some fun m =>
              h.2.1 ((moved_append m).resolve_right h')
    refine ⟨fun name a => ?_, borrowed, fun name p run e is => ?_, fun name p b how => ?_, fun name p => ?_,
      fun name j ss => ?_⟩
    · unfold atomActs
      split
      · rename_i t kids
        split
        · refine gives_map (gives_any _) fun _ _ => ⟨by simp [kids], fun h => ?_⟩
          exact absurd h (moved_one fun _ h => by cases h)
        · exact gives_none
      · rename_i o p kids
        have moves := borrowed name a o p kids
        unfold atomActs at moves
        simp only [kids] at moves
        exact fun x made => ⟨by simp [kids], fun m => arg_moves (moves x made m) (.inr (.inl ⟨o, kids⟩))⟩
      · exact gives_none
      · rename_i o p kids
        refine gives_bind (ih.place _ _) fun ⟨as, q⟩ h => ?_
        dsimp only
        split
        · rename_i r hr ht
          split
          · rename_i empty
            refine gives_some ⟨by simp [kids], fun m => ?_⟩
            rcases moved_append m with m | ⟨ver, mem⟩
            · exact arg_moves (h.2.1 m) (.inl ⟨o, kids⟩)
            · have same : root = r := by
                rcases List.mem_cons.1 mem with eq | mem
                · cases eq
                · cases List.mem_singleton.1 mem
                  rfl
              subst same
              obtain ⟨y, base, at_⟩ := h.2.2 ht (List.isEmpty_iff.1 empty) _ hr
              exact whole_moves kids base at_
          · exact gives_none
        · exact gives_none
      · rename_i p _ _ kids
        have some_ : a.kids ≠ [] := by simp [kids]
        split
        · rename_i b how at_
          rw [measure] at at_
          refine gives_map (ih.measure _ _ _ _) fun _ h => ⟨some_, fun m => ?_⟩
          have below := h m
          rw [(measured_shape at_).1] at below
          exact arg_moves below.longer (.inr (.inr kids))
        · refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
          exact gives_bind (reading_still root _ name) fun _ h' => gives_some ⟨some_, fun m =>
            arg_moves (h.2.1 ((moved_append m).resolve_right h')) (.inr (.inr kids))⟩
      · exact gives_none
    · obtain ⟨last, hl, ends, base, _⟩ := run_shape is
      unfold runActs
      refine gives_bind (ih.place _ _) fun ⟨as, _⟩ ha => ?_
      refine gives_bind (ih.atom _ _) fun ⟨ls, _⟩ low => ?_
      refine gives_bind (ih.atom _ _) fun ⟨us, _⟩ high => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      have last_ : StepMoves prm src rd.names root last → PlaceMoves prm src rd.names root p := by
        intro moves
        obtain ⟨x, steps, kids⟩ := ha.1
        rw [base] at kids
        have kids : p.kids.dropLast = .node "pbase" [.leaf x] :: steps := kids
        obtain ⟨init, eq⟩ := List.getLast?_eq_some_iff.1 hl
        rw [eq, List.dropLast_concat] at kids
        exact ⟨x, steps ++ [last], by rw [eq, kids, List.cons_append], last, by simp, moves⟩
      have all : ∀ form : List (Act σ), ¬ MovedAmong root form → MovedAmong root (as ++ ls ++ us ++ form) →
          PlaceMoves prm src rd.names root p := by
        intro form still m
        rcases moved_append ((moved_append m).resolve_right still) with m | m
        · rcases moved_append m with m | m
          · have there := ha.2.1 m
            rw [base] at there
            exact there.longer
          · obtain ⟨o, rest, kids, _⟩ := range_ends ends
            exact last_ (.inl ⟨o, _, rest, kids, (low.2 m).1⟩)
        · exact last_ (.inr ⟨_, _, ends, (high.2 m).1⟩)
      dsimp only
      split
      · exact gives_bind (Q := fun form => ¬ MovedAmong root form) (gives_some (moved_one fun _ h => by cases h))
          fun form h' => gives_some (all form h')
      · split
        · exact gives_bind (Q := fun form => ¬ MovedAmong root form) (gives_some (moved_one fun _ h => by cases h))
            fun form h' => gives_some (all form h')
        · exact gives_bind (Q := fun form => ¬ MovedAmong root form)
            (gives_map (gives_any _) fun _ _ h => moved_one (fun _ h => by cases h)
              (moved_cons h fun _ h => by cases h)) fun form h' => gives_some (all form h')
      · exact gives_bind (Q := fun form => ¬ MovedAmong root form) gives_none fun form h' => gives_some (all form h')
    · have drop : ∀ {as : List (Act σ)} {act : Act σ}, (∀ ver, act ≠ .write root [] .consumed ver) →
          (MovedAmong root as → PlaceMoves prm src rd.names root b) → MovedAmong root (as ++ [act]) →
            PlaceMoves prm src rd.names root b := fun still h m =>
        h ((moved_append m).resolve_right (moved_one still))
      cases how with
      | elements | entries =>
        unfold measureActs
        split
        · rename_i run is
          exact gives_map (ih.run _ _ _ _ is) fun _ h => drop (fun _ h => by cases h) h
        · split
          · exact gives_map (ih.borrow _ _ _ _ rfl) fun _ h => drop (fun _ h => by cases h) h
          · refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
            refine gives_bind (gives_any _) fun _ _ => ?_
            exact gives_bind (gives_any _) fun _ _ => gives_some (drop (fun _ h => by cases h) h.2.1)
      | _ =>
        unfold measureActs
        refine gives_bind (gives_any _) fun _ _ => ?_
        refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
        dsimp only
        split
        · exact gives_some (drop (fun _ h => by cases h) fun m => owner_moves _ (h.2.1 m))
        · exact gives_bind (gives_any _) fun _ _ => gives_some (drop (fun _ h => by cases h) fun m =>
            owner_moves _ (h.2.1 m))
    · unfold placeActs
      split
      · rename_i x steps kids
        refine gives_bind (Q := fun r => List.lookup x.text rd.names = some r) (fun _ h => h) fun r named => ?_
        dsimp only
        split
        · rename_i s rest dropped
          have inside : ∀ t ∈ s :: rest, t ∈ steps := fun t mem => List.mem_of_mem_drop (dropped ▸ mem)
          refine gives_bind (Q := fun run => runBorrow? _ = some run) (fun _ h => h) fun run is => ?_
          refine gives_bind (ih.run _ _ _ _ is) fun ⟨_, _⟩ h => ?_
          refine gives_bind (ih.steps _ _ _) fun ⟨_, _⟩ h' => gives_some ⟨⟨x, steps, kids⟩, fun m => ?_, fun no => ?_⟩
          · rcases moved_append m with m | m
            · obtain ⟨y, ss, kids', t, mem, moves⟩ := h m
              refine ⟨x, steps, kids, t, ?_, moves⟩
              rw [kids] at kids'
              simp only [Tree.kids, List.take_succ_cons, List.cons_append, List.cons.injEq] at kids'
              rw [← kids'.2] at mem
              rcases List.mem_append.1 mem with mem | mem
              · exact List.mem_of_mem_take mem
              · rw [List.mem_singleton.1 mem]
                exact inside s List.mem_cons_self
            · obtain ⟨t, mem, moves⟩ := h'.1 m
              exact ⟨x, steps, kids, t, inside t (List.mem_cons_of_mem _ mem), moves⟩
          · cases no
        · split
          · rename_i s rest _
            split
            · refine gives_map (ih.steps _ _ _) fun ⟨_, _⟩ h => ⟨⟨x, _, kids⟩, fun m => ?_, fun no => by cases no⟩
              obtain ⟨t, mem, moves⟩ := h.1 (moved_cons m fun _ h => by cases h)
              exact ⟨x, _, kids, t, List.mem_cons_of_mem _ mem, moves⟩
            · refine gives_map (ih.steps _ _ _) fun ⟨_, _⟩ h => ⟨⟨x, _, kids⟩, fun m => ?_, fun _ none_ => ?_⟩
              · obtain ⟨t, mem, moves⟩ := h.1 m
                exact ⟨x, _, kids, t, mem, moves⟩
              · cases h.2 none_
          · refine gives_some ⟨⟨x, _, kids⟩, fun m => absurd m moved_nil, fun _ _ r' is => ⟨x, kids, ?_⟩⟩
            cases is
            exact named
      · exact gives_none
    · cases ss with
      | nil => unfold stepsActs; exact gives_some ⟨fun m => absurd m moved_nil, fun _ => rfl⟩
      | cons s rest =>
        unfold stepsActs
        split
        · rename_i o a more kids
          split
          · split
            · exact gives_none
            · split
              · rename_i one two
                have h1 := ih.atom _ _ _ one
                have h2 := ih.steps _ _ _ _ two
                refine gives_some ⟨fun m => ?_, fun no => by cases no⟩
                rcases moved_append m with m | m
                · exact ⟨s, List.mem_cons_self, .inl ⟨o, a, more, kids, (h1.2 m).1⟩⟩
                · obtain ⟨t, mem, moves⟩ := h2.1 m
                  exact ⟨t, List.mem_cons_of_mem _ mem, moves⟩
              · exact gives_none
          · split
            · exact gives_none
            · exact gives_none
            · refine gives_map (ih.steps _ _ _) fun ⟨_, _⟩ h => ⟨fun m => ?_, fun no => by cases no⟩
              obtain ⟨t, mem, moves⟩ := h.1 m
              exact ⟨t, List.mem_cons_of_mem _ mem, moves⟩
        · exact gives_none

/-- Each binding the acts `acts` move is one that evaluating an argument of the
call `dc` consumes. -/
def MovesBy (prm : RowParams) (src : Source) (names : List (String × String)) (dc : DeclaredCall σ)
    (acts : List (Act σ)) : Prop :=
  ∀ root, MovedAmong root acts → ∃ x ∈ dc.args, ArgMoves prm src names root x.2

theorem call_moves {names : List (String × String)} {value : String → Tree → Option (List (Act σ) × String)}
    {dc : DeclaredCall σ} {nm : String → String} {result site : String} {acts : List (Act σ)} {info : CallInfo σ}
    (h : callInfoBy value dc nm result site = some (acts, info))
    (each : ∀ root name, ∀ x ∈ dc.args, Gives (value name x.2) fun y => MovedAmong root y.1 →
      ∃ x ∈ dc.args, ArgMoves prm src names root x.2) : MovesBy prm src names dc acts := by
  unfold callInfoBy at h
  obtain ⟨parts, made, e⟩ := Option.map_eq_some_iff.1 h
  cases e
  rintro root ⟨ver, mem⟩
  obtain ⟨y, hy, mem⟩ := List.mem_flatMap.1 mem
  exact gives_mapM (P := fun y : String × List (Act σ) × String × Bool => MovedAmong root y.2.1 →
      ∃ x ∈ dc.args, ArgMoves prm src names root x.2) dc.args
    (fun x hx => gives_bind (gives_any _) fun _ _ => gives_bind (each root _ x hx) fun _ h' => gives_some h')
    parts made y hy ⟨ver, mem⟩

theorem atoms_move {rd : ActReads σ} (measure : rd.measure = measured? prm src) (fuel : Nat) {dc : DeclaredCall σ}
    (root name : String) : ∀ x ∈ dc.args, Gives (atomActs rd name fuel x.2) fun y => MovedAmong root y.1 →
      ∃ x ∈ dc.args, ArgMoves prm src rd.names root x.2 :=
  fun x mem y made m => ⟨x, mem, ((walks_moved measure root fuel).atom name x.2 y made).2 m⟩

end Acts

/-! ## The row of a statement -/

section Rows

variable {prm : RowParams} {src : Source} {names : List (String × String)} {root caller : String}

/-- Where the expression `e` is a call whose callee a row enters, evaluating one of
its arguments consumes the binding. -/
def CallMoves (prm : RowParams) (src : Source) (names : List (String × String)) (root caller : String)
    (e : Tree) : Prop :=
  (∀ g as, callOf prm src e = some (g, as) → ∃ x ∈ as, ArgMoves prm src names root x.2) ∧
    ∀ t ts, instanceOf? prm src caller none e = some (t, ts) → ∃ a ∈ ts, ArgMoves prm src names root a

/-- An expression calls a function of the source or an instance, and not both. -/
theorem call_or_instance {e : Tree} {r : CallTarget × List Tree} (h : instanceOf? prm src caller none e = some r) :
    callOf prm src e = none := by
  cases called : callOf prm src e with
  | none => rfl
  | some _ =>
    rw [callOf_instance called] at h
    cases h

theorem declared_moves {σ : StateSetting} {sp : SourceStateParams σ} {e : Tree} {dc : DeclaredCall σ}
    (h : declaredCall? prm sp src caller e = some dc) (moves : ∃ x ∈ dc.args, ArgMoves prm src names root x.2) :
    CallMoves prm src names root caller e := by
  rcases declared_cases h with ⟨g, as, d, call, _, rfl⟩ | ⟨t, as, d, none_, inst, _, rfl⟩ |
    ⟨_, _, _, _, none_, noInst, _⟩
  · refine ⟨fun g' as' call' => ?_, fun t ts inst => ?_⟩
    · rw [call] at call'
      cases call'
      exact moves
    · rw [call_or_instance inst] at call
      cases call
  · refine ⟨fun g' as' call' => ?_, fun t' ts inst' => ?_⟩
    · rw [none_] at call'
      cases call'
    · rw [inst] at inst'
      cases inst'
      obtain ⟨⟨n, a⟩, mem, moves⟩ := moves
      exact ⟨a, (List.of_mem_zip mem).2, moves⟩
  · refine ⟨fun g as call => ?_, fun t ts inst => ?_⟩
    · rw [none_] at call
      cases call
    · rw [noInst] at inst
      cases inst

variable {act : ActId} {fuel : Nat} {s e : Tree}

theorem taken_atoms {ns : List Tree} (moves : ∃ a ∈ ns, ArgMoves prm src names root a)
    (k : List Held → Row SourcePt) :
    Taken (Place.binding act root) (withAtoms prm src act names fuel ns k) := by
  induction ns generalizing k with
  | nil => obtain ⟨_, mem, _⟩ := moves; cases mem
  | cons n ns ih =>
    obtain ⟨a, mem, moves⟩ := moves
    simp only [withAtoms]
    rcases List.mem_cons.1 mem with rfl | mem
    · exact moves.1.2.1 act fuel _
    · exact Taken.of_withAtom fun _ => ih ⟨a, mem, moves⟩ _

theorem taken_args {as : List (String × Tree)} (moves : ∃ x ∈ as, ArgMoves prm src names root x.2)
    (k : List (String × Held) → Row SourcePt) :
    Taken (Place.binding act root) (withArgs prm src act names fuel as k) := by
  obtain ⟨x, mem, moves⟩ := moves
  unfold withArgs
  exact taken_atoms ⟨x.2, List.mem_map_of_mem mem, moves⟩ _

theorem taken_callRow (H : ∀ e, RowCall s e → CallMoves prm src names root caller e) (at_ : RowCall s e)
    {g : SourceFn} {as : List (String × Tree)} (h : callOf prm src e = some (g, as)) {dests : List Place}
    {resume : Option SourcePt} : Taken (Place.binding act root)
      (callRow (fun q _ => q) prm src act names fuel g as dests resume) := by
  unfold callRow
  exact taken_args ((H e at_).1 g as h) _

theorem taken_targetRow (H : ∀ e, RowCall s e → CallMoves prm src names root caller e) (at_ : RowCall s e)
    {t : CallTarget} {ts : List Tree} (h : instanceOf? prm src caller none e = some (t, ts)) {dest : Place}
    {resume : Option SourcePt} : Taken (Place.binding act root)
      (targetRow (fun q _ => q) prm src act names fuel t ts dest resume) := by
  unfold targetRow
  exact taken_atoms ((H e at_).2 t ts h) _

theorem taken_boundTarget (H : ∀ e, RowCall s e → CallMoves prm src names root caller e) {t : CallTarget}
    (kind : s.prod = "let_stmt") (form : (formOf s).map (·.2) = some "tuple") {ts : List Tree}
    (found : ((s.kids.find? (·.prod == "call")).bind fun c => instanceOf? prm src caller none (.node "expr" [c])) =
      some (t, ts)) {dest : Place} {resume : Option SourcePt} : Taken (Place.binding act root)
      (targetRow (fun q _ => q) prm src act names fuel t ts dest resume) := by
  obtain ⟨c, call, found⟩ := Option.bind_eq_some_iff.1 found
  exact taken_targetRow H (.tuple kind form call) found

theorem taken_updated {place : Tree} {moves : Bool} {enter : Place → Held → Row SourcePt}
    (h : ∀ q v, Taken (Place.binding act root) (enter q v)) :
    Taken (Place.binding act root) (takeUpdated prm src act names fuel place moves enter) := by
  unfold takeUpdated
  refine Taken.of_withPlace fun q => ?_
  split
  · exact .consume _ _ fun _ => h _ _
  · exact .read _ _ fun _ => h _ _

theorem taken_updateRow (H : ∀ e, RowCall s e → CallMoves prm src names root caller e) (kind : s.prod = "set_stmt")
    {u : UpdateCall} (h : updateOf prm src s = some u) {resume : Option SourcePt} :
    Taken (Place.binding act root) (updateRow (fun q _ => q) prm src act names fuel u resume) := by
  obtain ⟨e, a, expr, call, place⟩ := updateOf_call h
  obtain ⟨x, mem, moves⟩ := (H e (.assigned kind expr)).1 _ _ call
  unfold updateRow
  rcases List.mem_cons.1 mem with rfl | mem
  · exact moves.2 _ _ place act fuel _
  · exact taken_updated fun _ _ => taken_args ⟨x, mem, moves⟩ _

theorem targetUpdate_call {u : TargetUpdate} (h : targetUpdateOf? prm src caller s = some u) :
    ∃ e a, s.kids.find? (·.prod == "expr") = some e ∧
      instanceOf? prm src caller none e = some (u.target, a :: u.rest) ∧ updatedPlace? a = some (u.place, u.moves) := by
  unfold targetUpdateOf? at h
  split at h
  · rename_i called
    obtain ⟨e, expr, called⟩ := Option.bind_eq_some_iff.1 called
    split at h
    · obtain ⟨⟨_, _⟩, place, eq⟩ := Option.map_eq_some_iff.1 h
      cases eq
      exact ⟨e, _, expr, called, place⟩
    · cases h
  · cases h

theorem taken_targetUpdateRow (H : ∀ e, RowCall s e → CallMoves prm src names root caller e)
    (kind : s.prod = "set_stmt") {u : TargetUpdate} (h : targetUpdateOf? prm src caller s = some u)
    {resume : Option SourcePt} :
    Taken (Place.binding act root) (targetUpdateRow (fun q _ => q) prm src act names fuel u resume) := by
  obtain ⟨e, a, expr, call, place⟩ := targetUpdate_call h
  obtain ⟨x, mem, moves⟩ := (H e (.assigned kind expr)).2 _ _ call
  unfold targetUpdateRow
  rcases List.mem_cons.1 mem with rfl | mem
  · exact moves.2 _ _ place act fuel _
  · exact taken_updated fun _ _ => taken_atoms ⟨x, mem, moves⟩ _

/-- The place an in-place update names is of the first argument of its call. -/
theorem updated_first {σ : StateSetting} {sp : SourceStateParams σ} {dc : DeclaredCall σ} {param : String} {place : Tree}
    (expr : s.kids.find? (·.prod == "expr") = some e) (h : declaredCall? prm sp src caller e = some dc)
    (updated : updatedBy? prm src caller s = some (param, place)) :
    ∃ x ∈ dc.args, ∃ m, updatedPlace? x.2 = some (place, m) := by
  unfold updatedBy? at updated
  split at updated
  · rename_i u is
    cases updated
    obtain ⟨e', a, expr', call, at_⟩ := updateOf_call is
    obtain rfl := Option.some.inj (expr.symm.trans expr')
    rcases declared_cases h with ⟨g, as, d, call', _, rfl⟩ | ⟨_, _, _, none_, _⟩ | ⟨_, _, _, _, none_, _⟩
    · rw [call] at call'
      cases call'
      exact ⟨_, List.mem_cons_self, _, at_⟩
    · rw [call] at none_
      cases none_
    · rw [call] at none_
      cases none_
  · obtain ⟨u, is, updated⟩ := Option.bind_eq_some_iff.1 updated
    obtain ⟨p, first, eq⟩ := Option.map_eq_some_iff.1 updated
    cases eq
    obtain ⟨e', a, expr', call, at_⟩ := targetUpdate_call is
    obtain rfl := Option.some.inj (expr.symm.trans expr')
    rcases declared_cases h with ⟨g, as, d, call', _, rfl⟩ | ⟨t, as, d, _, call', _, rfl⟩ | ⟨_, _, _, _, _, none_, _⟩
    · rw [call_or_instance call] at call'
      cases call'
    · rw [call] at call'
      cases call'
      cases params : u.target.params with
      | nil => rw [params] at first; cases first
      | cons q ps => exact ⟨(q.1, a), by simp, _, at_⟩
    · rw [call] at none_
      cases none_

section Sweep

variable {info : PosLookup} {pt : SourcePt} {f : SourceFn} {pi : PosInfo}

theorem startTarget_quiet {t : CallTarget} {as : List Tree} {dest : Option Place} {resume : Option SourcePt} :
    RowFinishes NoCall (startTargetRow (fun q _ => q) prm src act names fuel t as dest resume) :=
  RowFinishes.of_startTargetRow fun _ _ _ _ _ => True.intro

theorem tail_quiet {as : List Tree} :
    RowFinishes NoCall (tailRow (fun q _ => q) prm src info pt act names fuel f as) :=
  RowFinishes.of_tailRow fun _ _ => True.intro

set_option maxHeartbeats 8000000 in
/-- The row of a statement that ends in a call has consumed what the call's
arguments move. -/
theorem stmtRow_taken (H : ∀ e, RowCall pi.stmt e → CallMoves prm src pi.scope root pt.fn e) :
    Taken (Place.binding act root) (stmtRow (fun q _ => q) prm src info pt act f pi) := by
  have jump : ∀ {est own : List String} {first : List (Place × (Owned → List ObjId))} {ph : Nat}
      {target : Option Arrival}, Taken (Place.binding act root)
        (edge (fun q _ => q) prm info f act pt.pos ph est target first own) :=
    Taken.of_quiet (RowFinishes.of_edge (fun _ => True.intro) fun _ _ _ _ => True.intro)
  simp only [stmtRow, routeReturn]
  refine Taken.of_ite (fun _ => jump) (fun _ => ?_)
  repeat' first
    | with_reducible exact .outside _
    | with_reducible exact jump
    | with_reducible apply Taken.write
    | with_reducible apply Taken.of_writeAll
    | (with_reducible apply Taken.consume; intro)
    | (with_reducible apply Taken.read; intro)
    | (with_reducible apply Taken.of_withArgs; intro)
    | (with_reducible apply Taken.of_withPlace; intro)
    | (with_reducible apply Taken.of_withHandles; intro)
    | (with_reducible apply Taken.of_withAtom; intro)
    | (with_reducible apply Taken.of_withExpr; intro)
    | (with_reducible apply Taken.of_withExprs; intro)
    | (with_reducible apply Taken.of_takeHeld; intro)
    | (with_reducible apply Taken.of_takeOne; intro)
    | (with_reducible apply Taken.of_propagateCont <;> intro)
    | (with_reducible show Taken _ (callRow _ _ _ _ _ _ _ _ _ _)
       first
         | exact taken_callRow H (.tuple (by assumption) (by simp only [*, Option.map_some]) (by assumption))
             (by assumption)
         | exact taken_callRow H (.value (by assumption) (by assumption) (by assumption)) (by assumption)
         | exact taken_callRow H (.bound (by assumption) (by assumption) (by assumption) (by assumption)) (by assumption)
         | exact taken_callRow H (.passed (by assumption) (by assumption) (by assumption) (by assumption))
             (by assumption)
         | exact taken_callRow H (.tested (.inl (by assumption)) (by assumption)) (by assumption)
         | exact taken_callRow H (.tested (.inr (.inl (by assumption))) (by assumption)) (by assumption)
         | exact taken_callRow H (.tested (.inr (.inr (.inl (by assumption)))) (by assumption)) (by assumption)
         | exact taken_callRow H (.assigned (by assumption) (by assumption)) (by assumption)
         | exact taken_callRow H (.given (by assumption) (by assumption)) (by assumption)
         | exact taken_callRow H (.alone (by assumption) (by assumption)) (by assumption)
         | exact taken_callRow H (.returned (by assumption) (by assumption)) (by assumption))
    | (with_reducible show Taken _ (targetRow _ _ _ _ _ _ _ _ _ _)
       first
         | exact taken_targetRow H (.tuple (by assumption) (by simp only [*, Option.map_some]) (by assumption))
             (by assumption)
         | exact taken_targetRow H (.value (by assumption) (by assumption) (by assumption)) (by assumption)
         | exact taken_targetRow H (.bound (by assumption) (by assumption) (by assumption) (by assumption))
             (by assumption)
         | exact taken_targetRow H (.passed (by assumption) (by assumption) (by assumption) (by assumption))
             (by assumption)
         | exact taken_targetRow H (.tested (.inl (by assumption)) (by assumption)) (by assumption)
         | exact taken_targetRow H (.tested (.inr (.inl (by assumption))) (by assumption)) (by assumption)
         | exact taken_targetRow H (.tested (.inr (.inr (.inl (by assumption)))) (by assumption)) (by assumption)
         | exact taken_targetRow H (.assigned (by assumption) (by assumption)) (by assumption)
         | exact taken_targetRow H (.given (by assumption) (by assumption)) (by assumption)
         | exact taken_targetRow H (.alone (by assumption) (by assumption)) (by assumption)
         | exact taken_targetRow H (.returned (by assumption) (by assumption)) (by assumption)
         | exact taken_boundTarget H (by assumption) (by simp only [*, Option.map_some]) (by assumption))
    | (with_reducible show Taken _ (targetUpdateRow _ _ _ _ _ _ _ _)
       exact taken_targetUpdateRow H (by assumption) (by assumption))
    | (with_reducible show Taken _ (updateRow _ _ _ _ _ _ _ _)
       exact taken_updateRow H (by assumption) (by assumption))
    | (with_reducible show Taken _ (startTargetRow _ _ _ _ _ _ _ _ _ _)
       exact .of_quiet startTarget_quiet)
    | (with_reducible show Taken _ (tailRow _ _ _ _ _ _ _ _ _ _)
       exact .of_quiet tail_quiet)
    | (with_reducible show Taken _ (ObjectOp.apply _ _ _ _)
       exact .of_quiet (finishes_apply (fun _ _ _ => True.intro) fun _ => True.intro))
    | (with_reducible refine .finish _ ?_
       exact True.intro)
    | dsimp only
    | split

/-- The names in scope for the expression a stage of a result list evaluates. -/
def stageNames (scope : List (String × String)) (pos : SPos) (es : List Tree) (i : Nat) : List (String × String) :=
  match es[i]?.bind fun e => partMove? scope (.node "return_stmt" [e]) with
  | none => scope
  | some m => m.names pos ++ scope

/-- So has the row of a stage of a result list. -/
theorem listRow_taken {es : List Tree} {i : Nat} {second : Bool}
    (H : ∀ e, listedExpr pi.scope es i second = some e →
      CallMoves prm src (stageNames pi.scope pt.pos es i) root pt.fn e) :
    Taken (Place.binding act root) (listRow (fun q _ => q) prm src pt act pi es i second) := by
  unfold listRow
  split
  · exact .outside _
  · rename_i e there
    have value : ∀ (e' : Tree) (next : SourcePt), listedExpr pi.scope es i second = some e' →
        ∀ scope, scope = stageNames pi.scope pt.pos es i → Taken (Place.binding act root)
          (match callOf prm src e' with
          | some (g, as) => callRow (fun q _ => q) prm src act scope pi.fuel g as [listSlot act i] (some next)
          | none =>
            match instanceOf? prm src pt.fn none e' with
            | some (t, as) => targetRow (fun q _ => q) prm src act scope pi.fuel t as (listSlot act i) (some next)
            | none =>
              match objectOf prm src e' with
              | some (op, [a]) => withAtom prm src act scope pi.fuel a fun h => op.apply h (listSlot act i) next
              | some _ => .outside "an object's creation or share with other than one argument"
              | none => withExpr prm src act scope pi.fuel e' fun h =>
                  .write (listSlot act i) h (.finish (.goto next))) := by
      rintro e' next listed scope rfl
      split
      · rename_i g as call
        unfold callRow
        exact taken_args ((H e' listed).1 g as call) _
      · split
        · rename_i t as found
          unfold targetRow
          exact taken_atoms ((H e' listed).2 t as found) _
        · split
          · exact Taken.of_withAtom fun h =>
              .of_quiet (finishes_apply (fun _ _ _ => True.intro) fun _ => True.intro)
          · exact .outside _
          · exact Taken.of_withExpr fun h => .write _ _ _ (.finish _ True.intro)
    dsimp only
    split
    · rename_i whole
      exact value e _ (by simp only [listedExpr, there, Option.bind_some, whole]) _
        (by simp only [stageNames, there, Option.bind_some, whole])
    · rename_i m whole
      split
      · rename_i second_
        exact value _ _ (by simp only [listedExpr, there, Option.bind_some, whole, second_, ↓reduceIte]) _
          (by simp only [stageNames, there, Option.bind_some, whole])
      · exact .of_quiet ((holdRow_quiet (ph := 0)).mono fun c h => by
          cases c <;> first | exact True.intro | exact h.elim)

end Sweep

end Rows

end Kernel.DescribeProof.MovedRows

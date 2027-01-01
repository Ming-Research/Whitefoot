import Whitefoot.BodyPositions
import Whitefoot.FirstCase
import Whitefoot.StateReading

/-!
# Argument counts for a call and a start with a simulated host target

`InstanceArgumentsWritten` asks that a call or a start of a library or host
function writes one argument for each parameter [GRAM-8]. The fixture supplies the same
two-parameter target at every position. It checks argument counts independently
of host interface resolution. Each program checks that `instanceOf?` returns
the simulated target for both statements (`named`). The condition holds when
both write two arguments and fails when either writes one more or one less.
-/

namespace InstanceArguments

open Kernel

/-! ## The programs -/

/-- A simulated host target. The name `std::process::launch` is invented for this fixture. -/
def launch : CallTarget :=
  { name := "std::process::launch", params := [("a", .owned), ("b", .owned)], copy := true,
    kind := .host "std::process::launch" [] false }

/-- Use the simulated target for every caller and offset. -/
def params : RowParams :=
  { firstCaseParams with
    callee := fun src path =>
      if path == ["std", "process", "launch"] then .external launch.name else firstCaseParams.callee src path
    target := fun _ _ => some launch }

/-- A program that calls the function with the arguments `called` and starts it
with the arguments `started`. -/
def lines (called started : String) : List String := [
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let q = std::process::launch(" ++ called ++ ");",
  "  let r = spawn std::process::launch(" ++ started ++ ");",
  "  return std::process::exit_status(code: 0_u8);",
  "}"
]

def evenItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes
  (lines "a: 1_u64, b: 2_u64" "a: 1_u64, b: 2_u64")))
def longCallItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes
  (lines "a: 1_u64, b: 2_u64, c: 3_u64" "a: 1_u64, b: 2_u64")))
def shortCallItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes
  (lines "a: 1_u64" "a: 1_u64, b: 2_u64")))
def longStartItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes
  (lines "a: 1_u64, b: 2_u64" "a: 1_u64, b: 2_u64, c: 3_u64")))
def shortStartItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes
  (lines "a: 1_u64, b: 2_u64" "a: 1_u64")))

def sourceOf (items : List CTree) : Source := readSource (.node "program" (CTree.toTreeList items))

/-! ## What is decided -/

/-- The expression a `let` binds the value of. -/
def boundTo (s : Tree) : Option Tree :=
  (s.kids.find? (·.prod == "ordinary_let_rhs")).bind fun rhs => rhs.kids.find? (·.prod == "expr")

/-- The number of arguments and of parameters where the statement at `pos` of
`main` binds the result of an instance's call with this marker. -/
def named (src : Source) (marked : Option String) (pos : SPos) : Option (Nat × Nat) :=
  (src.fn? "main").bind fun f => (posInfo f pos).bind fun pi => (boundTo pi.stmt).bind fun e =>
    (instanceOf? params src "main" marked e).map fun x => (x.2.length, x.1.params.length)

/-- Those numbers of the program's call and of its start. -/
def both (items : List CTree) : List (Option (Nat × Nat)) :=
  [named (sourceOf items) none [0], named (sourceOf items) (some "spawn") [1]]

/-- Every expression that `RowCall` or `RowStart` can give of a statement. -/
def candidates (s : Tree) : List Tree :=
  ((s.kids.find? (·.prod == "call")).map fun c => Tree.node "expr" [c]).toList ++
    (((valueForm? s).bind fun v => v.kids.find? (·.prod == "expr")).toList ++ ((boundTo s).toList ++
    (((s.kids.find? (·.prod == "propagate_let_rhs")).bind fun rhs => rhs.kids.find? (·.prod == "expr")).toList ++
    ((s.kids.find? (·.prod == "expr")).toList ++ ((s.kids.head?.map fun c => Tree.node "expr" [c]).toList ++
    s.kids.filter (·.prod == "expr"))))))

/-- Whether a statement moves no part and returns no list. -/
def simple (pi : PosInfo) : Bool :=
  (pi.stmt.prod != "return_stmt" || decide ((pi.stmt.kids.filter (·.prod == "expr")).length < 2)) &&
    (partMove? pi.scope pi.stmt).isNone

/-- Whether each statement of the source is simple and not atomic, and each instance it can
call or start is given as many arguments as it has parameters. -/
def allEven (src : Source) : Bool :=
  src.fns.all fun f => (bodyPositions f.body).all fun pos => (posInfo f pos).all fun pi =>
    pi.stmt.prod != "atomic_stmt" && simple pi && (candidates pi.stmt).all fun e => [none, some "spawn"].all fun marked =>
      (instanceOf? params src f.name marked e).all fun x => x.2.length == x.1.params.length

theorem no_stage {src : Source} {caller : String} {pi : PosInfo} (h : simple pi = true) (ph : Nat) :
    listStage? params src caller pi.stmt ph = none := by
  have single := (Bool.and_eq_true_iff.mp h).1
  unfold listStage?
  rcases Bool.or_eq_true_iff.mp single with other | one
  · exact ite_eq_right fun is => bne_iff_ne.mp other (eq_of_beq is)
  · have few : ¬ 2 ≤ (pi.stmt.kids.filter (·.prod == "expr")).length := Nat.not_le.mpr (of_decide_eq_true one)
    split
    · exact ite_eq_right fun h => few (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1)
    · rfl

theorem call_candidate {s e : Tree} (h : DescribeProof.RowCall s e) : e ∈ candidates s := by
  unfold candidates
  simp only [List.mem_append, Option.mem_toList]
  cases h with
  | tuple _ _ call => exact .inl (by simp only [call, Option.map_some])
  | value _ form expr => exact .inr (.inl (by rw [form]; exact expr))
  | bound _ _ right expr => exact .inr (.inr (.inl (by unfold boundTo; rw [right]; exact expr)))
  | passed _ _ right expr => exact .inr (.inr (.inr (.inl (by rw [right]; exact expr))))
  | tested _ expr | assigned _ expr | given _ expr => exact .inr (.inr (.inr (.inr (.inl expr))))
  | alone _ kids => exact .inr (.inr (.inr (.inr (.inr (.inl (by simp only [kids, List.head?_cons, Option.map_some]))))))
  | returned _ exprs =>
    exact .inr (.inr (.inr (.inr (.inr (.inr (by rw [exprs]; exact List.mem_singleton.mpr rfl))))))

theorem start_candidate {s e : Tree} (h : DescribeProof.RowStart s e) : e ∈ candidates s := by
  cases h with
  | bound kind form right expr => exact call_candidate (.bound kind form right expr)
  | alone kind kids => exact call_candidate (.alone kind kids)

/-- What is decided is enough for the condition, at every point of the source. -/
theorem written_of_even {src : Source} (all : allEven src = true) : InstanceArgumentsWritten src params := by
  intro pt f pi marked e t as fn_ pos at_ inst
  have name : f.name = pt.fn := eq_of_beq (List.find?_some (p := fun g : SourceFn => g.name == pt.fn) fn_)
  have fit := List.all_eq_true.mp (List.all_eq_true.mp all f (List.mem_of_find?_eq_some fn_)) _
    (mem_bodyPositions_of_info pos)
  simp only [pos, Option.all_some, name] at fit
  obtain ⟨plain, counts⟩ := Bool.and_eq_true_iff.mp fit
  obtain ⟨apart, plain⟩ := Bool.and_eq_true_iff.mp plain
  have still : partMove? pi.scope pi.stmt = none := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp plain).2
  unfold InstanceExpression at at_
  rw [no_stage plain] at at_
  obtain ⟨s, from_, row⟩ := at_
  have same : s = pi.stmt := by
    rcases from_ with ⟨_, _, eq⟩ | ⟨_, m, moved, _⟩ | ⟨_, kind, _⟩
    rotate_right
    · exact absurd kind (bne_iff_ne.mp apart)
    · exact eq
    · rw [still] at moved
      cases moved
  rw [same] at row
  have mem : e ∈ candidates pi.stmt ∧ marked ∈ [none, some "spawn"] := by
    rcases row with ⟨rfl, call⟩ | ⟨rfl, start⟩
    · exact ⟨call_candidate call, List.mem_cons_self⟩
    · exact ⟨start_candidate start, List.mem_cons_of_mem _ List.mem_cons_self⟩
  have count := List.all_eq_true.mp (List.all_eq_true.mp counts e mem.1) marked mem.2
  simp only [inst, Option.all_some] at count
  exact eq_of_beq count

/-- Whether the statement at `pos` of `main` is a `let` with no other form. -/
def plainLet (src : Source) (pos : SPos) : Bool :=
  ((src.fn? "main").bind fun f => posInfo f pos).any fun pi =>
    simple pi && pi.stmt.prod == "let_stmt" && (valueForm? pi.stmt).isNone

/-- The condition makes the two numbers of such a statement equal. -/
theorem even_of_written {src : Source} (written : InstanceArgumentsWritten src params) {marked : Option String}
    (marker : marked = none ∨ marked = some "spawn") {pos : SPos} (plain : plainLet src pos = true) {n k : Nat}
    (found : named src marked pos = some (n, k)) : n = k := by
  obtain ⟨f, fn_, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨pi, info, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨e, bound, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨⟨t, as⟩, inst, eq⟩ := Option.map_eq_some_iff.mp found
  cases eq
  obtain ⟨rhs, right, expr⟩ := Option.bind_eq_some_iff.mp bound
  unfold plainLet at plain
  simp only [fn_, Option.bind_some, info, Option.any_some] at plain
  obtain ⟨plain, form⟩ := Bool.and_eq_true_iff.mp plain
  obtain ⟨plain, kind⟩ := Bool.and_eq_true_iff.mp plain
  have kind := eq_of_beq kind
  have form := Option.isNone_iff_eq_none.mp form
  refine written (pt := { fn := "main", pos, phase := 0 }) fn_ info ?_ inst
  unfold InstanceExpression
  rw [no_stage plain]
  refine Exists.intro pi.stmt ⟨.inl ⟨rfl, Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp plain).2, rfl⟩, ?_⟩
  rcases marker with rfl | rfl
  · exact .inl ⟨rfl, .bound kind form right expr⟩
  · exact .inr ⟨rfl, .bound kind form right expr⟩

/-! ## The condition on each program -/

/-- With two arguments in the call and in the start, the condition holds. -/
theorem even_written :
    both evenItems = [some (2, 2), some (2, 2)] ∧ InstanceArgumentsWritten (sourceOf evenItems) params :=
  ⟨by decide +kernel, written_of_even (by decide +kernel)⟩

/-- With one argument more in the call it does not. -/
theorem long_call_refused :
    both longCallItems = [some (3, 2), some (2, 2)] ∧ ¬ InstanceArgumentsWritten (sourceOf longCallItems) params :=
  ⟨by decide +kernel, fun written => absurd
    (even_of_written written (.inl rfl) (pos := [0]) (n := 3) (k := 2) (by decide +kernel) (by decide +kernel)) (by decide)⟩

/-- Nor with one less. -/
theorem short_call_refused :
    both shortCallItems = [some (1, 2), some (2, 2)] ∧ ¬ InstanceArgumentsWritten (sourceOf shortCallItems) params :=
  ⟨by decide +kernel, fun written => absurd
    (even_of_written written (.inl rfl) (pos := [0]) (n := 1) (k := 2) (by decide +kernel) (by decide +kernel)) (by decide)⟩

/-- Nor with one argument more in the start. -/
theorem long_start_refused :
    both longStartItems = [some (2, 2), some (3, 2)] ∧ ¬ InstanceArgumentsWritten (sourceOf longStartItems) params :=
  ⟨by decide +kernel, fun written => absurd
    (even_of_written written (.inr rfl) (pos := [1]) (n := 3) (k := 2) (by decide +kernel) (by decide +kernel)) (by decide)⟩

/-- Nor with one less. -/
theorem short_start_refused :
    both shortStartItems = [some (2, 2), some (1, 2)] ∧ ¬ InstanceArgumentsWritten (sourceOf shortStartItems) params :=
  ⟨by decide +kernel, fun written => absurd
    (even_of_written written (.inr rfl) (pos := [1]) (n := 1) (k := 2) (by decide +kernel) (by decide +kernel)) (by decide)⟩

end InstanceArguments

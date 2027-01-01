import Fixtures.MemberProbe
import Whitefoot.CallProof.WrapperReads
import Whitefoot.WalkTests

/-! An iteration that reaches a binding outside its function through the
function's reference parameter. No name the launch gave the iteration is that
binding, so an operand that starts at a given name does not cover the access
(`namedAlone_fails`). It lies under a place that one of the iteration's
bindings borrowed as it began (`borrowed_sound`), and another binding or an
element beside the borrowed one does not (`apart_sound`). -/

namespace LentAccess

open Kernel Kernel.CallProof DerivedSites MemberProbe

/-! ## What each check says of an execution -/

section
variable {T C P : Type} [DecidableEq T] [Code C P] {c : C} {env : Env} {r : Realization T P}
  {ms : Nat → Machine P} {j p u : Nat} {g : Frame P} {A d : ActId} {name key : String} {a : Access}

private theorem renamed_root {names : Root → Root} {ok : Root → Prop} {x : Sel} (h : x.RootsIn ok) (w : Bool) :
    ∀ z ∈ (MemberSelections.renamed names x).accessed w, ∃ q, ok q ∧ z.root = names q := by
  intro z hz
  cases x with
  | one q =>
    have same : z = q.renamed names := by cases w <;> exact List.mem_singleton.mp hz
    exact ⟨q.root, h.1 q List.mem_cons_self, congrArg Place.root same⟩
  | elems b es =>
    have each : z ∈ es.map (Place.renamed names) → ∃ q, ok q ∧ z.root = names q := by
      intro mem
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp mem
      exact ⟨e.root, h.1 e he, rfl⟩
    cases w with
    | true => exact each hz
    | false =>
      change z ∈ (if b.keyed = true then es.map (Place.renamed names) ++
        [(b.toPlace.renamed names).below [Layout.lengths]] else es.map (Place.renamed names)) at hz
      split at hz
      · rcases List.mem_append.mp hz with mem | mem
        · exact each mem
        · exact ⟨b.root, h.2 b rfl, congrArg Place.root (List.mem_singleton.mp mem)⟩
      · exact each hz

/-- An operand that starts at a given name covers only places of the binding
the name was given for, where resolved paths go through no reference and no
handle. -/
theorem named_root (plain : ∀ fn i a l, (r.states fn i).resolve a = some l → l.known.hasDeref = false ∧ .content ∉ l.known.steps)
    (h : NamedOperand c r env ms j g name d a) : a.place.root = .binding d name := by
  obtain ⟨_, names, mapped, fn, k, raw, _, steps, l, resolved, path, sel, select, z, mem, covers⟩ := h
  have nd : .deref ∉ steps := (deref_of (p := ⟨.binding name, steps⟩)).mp (plain _ _ _ _ resolved).1
  have nc : .content ∉ steps := (plain _ _ _ _ resolved).2
  have shape : ∃ ss, l = .path ⟨.binding name, ss⟩ ∧ .deref ∉ ss ∧ .content ∉ ss := by
    rcases path with rfl | ⟨_, word⟩
    · exact ⟨steps, rfl, nd, nc⟩
    · obtain ⟨ss, hit, rfl⟩ := List.mem_map.mp word
      obtain ⟨_, _, _, _, _, rfl⟩ := ViewsProof.mem_positionSteps.mp hit
      refine ⟨_, rfl, fun found => ?_, fun found => ?_⟩
      · rcases List.mem_append.mp found with left | right
        · exact nd (List.mem_of_mem_take left)
        · cases List.mem_singleton.mp right
      · rcases List.mem_append.mp found with left | right
        · exact nc (List.mem_of_mem_take left)
        · cases List.mem_singleton.mp right
  obtain ⟨ss, rfl, none_, here⟩ := shape
  have closed : .content ∉ stepsDuringCall ss := by
    rcases during_cases ss with ⟨_, e⟩ | ⟨as, b, eq, e⟩
    · rw [e]
      exact List.not_mem_nil
    · rw [e]
      intro mem
      refine here ?_
      rw [eq]
      rcases List.mem_append.mp mem with mem | mem
      · exact List.mem_append_left _ mem
      · refine List.mem_append_right _ (List.mem_singleton.mpr ?_)
        have mem := List.mem_singleton.mp mem
        cases b <;> first
          | rfl
          | cases mem
  have under : sel.RootsIn fun R => R = .binding g.act name := by
    refine fold_roots (z := .one (Place.binding g.act name)) ?_ (deref_during none_) select
      (fun mem => absurd mem closed)
    refine ⟨fun q hq => ?_, fun b hb => by cases hb⟩
    cases List.mem_singleton.mp hq
    rfl
  obtain ⟨q, rfl, root⟩ := renamed_root under a.writes z mem
  exact (ov_covers_iff.mp covers).1.trans (root.trans mapped)

/-- What a member's row evidence asked before a borrowed place was a case of
its own: an installed input whose name's operand covers the access. -/
def NamedAlone (c : C) (r : Realization T P) (env : Env) (ms : Nat → Machine P) (j : Nat) (g : Frame P)
    (A : ActId) (a : Access) : Prop :=
  ∃ name d, (ms (j + 1)).store.root? (.binding A ("%arg." ++ name)) = some (.ref (Place.binding d name)) ∧
    NamedOperand c r env ms j g name d a

/-- Whether the member was given no input for the binding that a place lies in. -/
def ungiven (start : Store) (A : ActId) (q : Place) : Bool :=
  match q.root with
  | .binding d name => start.root? (.binding A ("%arg." ++ name)) != some (.ref (Place.binding d name))
  | _ => true

/-- Without that input the former evidence does not exist, whatever realizes
the program. -/
theorem namedAlone_fails (plain : ∀ fn i a l, (r.states fn i).resolve a = some l → l.known.hasDeref = false ∧ .content ∉ l.known.steps)
    (ok : ungiven (ms (j + 1)).store A a.place = true) : ¬ NamedAlone c r env ms j g A a := by
  rintro ⟨name, d, installed, operand⟩
  unfold ungiven at ok
  rw [named_root plain operand] at ok
  simp [installed] at ok

#print axioms namedAlone_fails

/-- Whether a held reference names a place over `q`. -/
def names (h : Option Held) (q : Place) : Bool := h.any fun v => v.places.any (·.covers q)

private theorem names_sound {h : Option Held} {q : Place} (ok : names h q = true) :
    ∃ v z, h = some v ∧ z ∈ v.places ∧ z.covers q = true := by
  obtain ⟨v, eq, over⟩ := Option.any_eq_true _ _ |>.mp ok
  obtain ⟨z, mem, cov⟩ := List.any_eq_true.mp over
  exact ⟨v, z, eq, mem, cov⟩

/-- Whether binding `key` of the member borrowed `q` as it began, directly or
through the binding that its reference names. -/
def borrowed (start now : Store) (A : ActId) (key : String) (q : Place) : Bool :=
  let first := start.root? (.binding A key)
  names first q || first.any fun v => v.places.any fun z =>
    match z.root with
    | .binding b name => names (now.root? (.binding b name)) q
    | _ => false

theorem borrowed_sound (after : j < u) (before : u < p) {q : Place}
    (ok : borrowed (ms (j + 1)).store (ms u).store A key q = true) : LentBy ms j p A key q := by
  dsimp only [borrowed] at ok
  rcases Bool.or_eq_true_iff.mp ok with direct | hop
  · obtain ⟨v, z, found, mem, over⟩ := names_sound direct
    exact .given found mem over
  · obtain ⟨v, found, any⟩ := Option.any_eq_true _ _ |>.mp hop
    obtain ⟨z, mem, inner⟩ := List.any_eq_true.mp any
    split at inner
    · rename_i b name root
      obtain ⟨w, y, held, hy, over⟩ := names_sound inner
      exact .through (.given found mem (ov_covers_refl z)) root after before held hy over
    · cases inner

#print axioms borrowed_sound

def inside (Z : List Place) (q : Place) : Bool := Z.any (·.covers q)

/-- Whether `Z` holds every place a binding of the member names as it begins. -/
def startsIn (Z : List Place) (start : Store) (A : ActId) : Bool :=
  start.roots.all fun (R, h) =>
    match R with
    | .binding b _ => b != A || h.places.all (inside Z)
    | _ => true

/-- Whether `Z` holds every place named by what a binding under it holds. -/
def staysIn (Z : List Place) (now : Store) : Bool :=
  Z.all fun z => (now.root? z.root).all fun h => h.places.all (inside Z)

/-- A place outside such a set is borrowed by no binding of the member. -/
theorem apart_sound {Z : List Place} {q : Place} (first : startsIn Z (ms (j + 1)).store A = true)
    (later : ∀ i, j < i → i < p → staysIn Z (ms i).store = true) (out : inside Z q = false) :
    ¬ ∃ key, LentBy ms j p A key q := by
  rintro ⟨key, lent⟩
  have ok : inside Z q = true := by
    refine lent.within (ok := fun q => inside Z q = true) ?_ ?_ ?_
    · intro z q hz over
      obtain ⟨y, mem, cov⟩ := List.any_eq_true.mp hz
      exact List.any_eq_true.mpr ⟨y, mem, ov_covers_trans cov over⟩
    · intro h found z hz
      have each : (A != A || h.places.all (inside Z)) = true :=
        List.all_eq_true.mp first _ (mem_roots_of_root? found)
      rw [bne_self_eq_false, Bool.false_or] at each
      exact List.all_eq_true.mp each z hz
    · intro i z b name h after before hz root found w hw
      obtain ⟨y, mem, cov⟩ := List.any_eq_true.mp hz
      have each : (((ms i).store.root? y.root).all fun h => h.places.all (inside Z)) = true :=
        List.all_eq_true.mp (later i after before) y mem
      rw [← (ov_covers_iff.mp cov).1, root, found] at each
      have each : h.places.all (inside Z) = true := each
      exact List.all_eq_true.mp each w hw
  rw [out] at ok
  cases ok

#print axioms apart_sound

end

/-! ## The programs -/

def loop (fn : String) (at_ : SPos) : Option (List SourceSite) := some [{ fn, first := at_, count := 1, form := .loop }]

def lent : Program :=
  { name := "a loop writes the elements its function was passed"
    source := given (array "a" 3) "&Array<u64, 3>) -> result: unit writes(r)" (times 3 ["    set r^[i] = 1_u64;"]) []
    watch := [("a", [0], cells [1, 1, 1])], sites := loop "f" [0] }

def own : Program :=
  { name := "a loop writes the elements of its function's array"
    source := mainOf (array "a" 3 :: times 3 ["    set a[i] = 1_u64;"])
    watch := [("a", [0], cells [1, 1, 1])], sites := loop "main" [1] }

/-- Each iteration writes the one element its function was passed, so they run in order only. -/
def element : Program :=
  { name := "a loop writes the element its function was passed"
    source := programOf (["alias exit_status = std::process::exit_status;",
      "fn f(r: &u64) -> result: unit writes(r) {"] ++ times 3 ["    set r^ = 1_u64;"] ++
      ["  return unit;", "}", "fn main() -> status: std::process::ExitStatus pure {", array "a" 3,
        "  let b = 0_u64;", "  f(r: &a[1_u64]);", "  return exit_status(code: 0_u8);", "}"])
    watch := [("a", [0], cells [0, 1, 0])], sites := loop "f" [0] }

/-- An iteration inside an iteration writes the elements its function was passed. -/
def nested : Program :=
  { name := "a loop inside a loop writes the elements its function was passed"
    source := given (array "a" 3) "&Array<u64, 3>) -> result: unit writes(r)" (times 2
      ["    for (j in 0_u64..3_u64) {", "      set r^[j] = 1_u64;", "    }"]) []
    watch := [("a", [0], cells [1, 1, 1])]
    sites := some [{ fn := "f", first := [0], count := 1, form := .loop },
      { fn := "f", first := [0, 0, 0], count := 1, form := .loop }] }

/-- One step: the machines before and after it and the strand that took it. -/
structure Turn where
  pre : Machine SourcePt
  post : Machine SourcePt
  who : StrandId

def turns (c : SiteCode) (env : Env) : Nat → Machine SourcePt → List Turn
  | 0, _ => []
  | n + 1, m =>
    match (strandSteps c env m)[0]? with
    | some (who, post) => ⟨m, post, who⟩ :: turns c env n post
    | none => []

/-- A write of a member at a binding of `main`, with the turn that launched the member. -/
structure Write where
  launch : Nat
  turn : Nat
  act : ActId
  access : Access

def writes (steps : List Turn) : List Write :=
  let launches := steps.zipIdx.flatMap fun (t, j) =>
    (t.post.members.filter fun k => !t.pre.members.contains k).map fun (y, _) => (j, ((y, 0) : ActId))
  steps.zipIdx.flatMap fun (t, i) =>
    match (t.pre.strand? t.who).bind (·.frames.head?) with
    | none => []
    | some f => (launches.filter (·.2 == f.act)).flatMap fun (j, act) =>
        (stepAccesses t.pre t.post).filterMap fun (_, a) =>
          match a.place.root with
          | .binding ([], 0) _ => if a.writes then some ⟨j, i, act, a⟩ else none
          | _ => none

def refsAt (s : Store) (R : Root) : List Place := ((s.root? R).map Held.places).getD []

/-- The places the member's bindings name as it begins, with what bindings under them name later. -/
def closure (start : Store) (now : List Store) (A : ActId) : List Place :=
  let first := start.roots.flatMap fun (R, h) =>
    match R with
    | .binding b _ => if b == A then h.places else []
    | _ => []
  let add := fun Z => (Z ++ now.flatMap fun s => Z.flatMap fun z => refsAt s z.root).eraseDups
  add (add (add first.eraseDups))

/-- What the checks say of place `q` at a write: whether some binding borrowed
it, and whether none did. -/
def judge (steps : List Turn) (w : Write) (q : Place) : Option (Bool × Bool) := do
  let start := (← steps[w.launch]?).post.store
  let now := (← steps[w.turn]?).pre.store
  let between := ((steps.take (w.turn + 1)).drop (w.launch + 1)).map (·.pre.store)
  let keys := start.roots.filterMap fun (R, _) =>
    match R with
    | .binding b key => if b == w.act then some key else none
    | _ => none
  let Z := closure start between w.act
  guard (w.launch < w.turn)
  return (keys.any fun key => borrowed start now w.act key q,
    startsIn Z start w.act && between.all (staysIn Z) && !inside Z q)

def lacksInput (steps : List Turn) (w : Write) : Bool :=
  (steps[w.launch]?).any fun t => ungiven t.post.store w.act w.access.place

def run (p : Program) (overlapped : Bool) : List Turn :=
  turns p.code { overlap := fun _ _ => overlapped } fuel (Machine.start p.code)

def main (name : String) (pos : SPos) : Place := Place.binding ([], 0) (binderName name pos)

-- The two programs end as their sources do, with every iteration launched.
#guard wrong lent == [] && wrong own == []

-- Under either schedule no input was given for the array, so the former
-- evidence fails, and a binding of the iteration borrowed the element.
-- Another binding of `main` is borrowed by none.
#guard [true, false].all fun way =>
  let steps := run lent way
  let hits := (writes steps).filter fun w => w.access.place.root == (main "a" [0]).root
  hits.length == 3 && hits.all fun w =>
    lacksInput steps w && judge steps w w.access.place == some (true, false) &&
      judge steps w (main "b" [1]) == some (false, true)

-- The function's own array is a given name, which the former evidence covers.
#guard [true, false].all fun way =>
  let steps := run own way
  let hits := (writes steps).filter fun w => w.access.place.root == (main "a" [0]).root
  hits.length == 3 && hits.all fun w => !lacksInput steps w

-- Where one element was passed, neither the element beside it, the whole
-- array nor the binding beside the array is borrowed.
#guard
  let steps := run element false
  let hits := (writes steps).filter fun w => w.access.place.root == (main "a" [0]).root
  hits.length == 3 && hits.all fun w =>
    let beside := { w.access.place with path := w.access.place.path.dropLast ++ [2] }
    beside != w.access.place && lacksInput steps w && judge steps w w.access.place == some (true, false) &&
      [beside, main "a" [0], main "b" [1]].all fun q => judge steps w q == some (false, true)

/-- Whether the launching frame's reference parameter `r` selects nothing in
the launch store with each name at the frame's own activation, and place `q`
with each name, the saved formal included, at its home. -/
def formal (steps : List Turn) (w : Write) (q : Place) : Option (Bool × Bool) := do
  let t ← steps[w.launch]?
  let g ← (← t.pre.strand? t.who).frames.head?
  let names := swapOwner g.act (homeIn g.point.inside g.act)
  let moved := (rootSel (t.pre.store.renamed names) g.act (.refParam "r")).map (MemberSelections.renamed names)
  return ((rootSel t.pre.store g.act (.refParam "r")).isNone,
    match moved with
    | some (.one z) => z == q
    | _ => false)

-- The route of a write by an inner iteration starts at the reference parameter
-- of the function. The frame that launches it is itself an iteration and has no
-- saved formal, so only the names at their homes select the array.
#guard
  let steps := run nested false
  let hits := (writes steps).filter fun w => w.access.place.root == (main "a" [0]).root
  hits.length == 6 && hits.all fun w =>
    judge steps w w.access.place == some (true, false) &&
      formal steps w (main "a" [0]) == some (true, true) &&
      formal steps w (main "b" [1]) == some (true, false)

end LentAccess

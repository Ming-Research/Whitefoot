module

public import Whitefoot.Attempts
public import Whitefoot.CallProof.Beginnings
public import Whitefoot.CallProof.AccessCauses
public import Whitefoot.ConcurrencyProof.SerialMemberTwin
public import Whitefoot.OwnProofs.Cover
public import Whitefoot.OwnProofs.NamedPrefixes

/-!
# A write that the root of its place refuses

A write or take of a constant or a frozen value never completes, so a lemma
about the accesses of a row that ended says nothing of it. What the row
attempts gives its location instead (`located`), and one that would be stored
there starts at a reference parameter (`formal`). `memberFormal` says so of the
row an ordered member runs, read with its starter's names. The steps already
taken never wrote there, but to create or release the object (`fixed_write`),
so no earlier write stands between such an attempt and the calls above it
(`touched_fixed`).

Nothing here formalizes a sentence of the specification: it is proof machinery
for the ordered members' safety.
-/

@[expose] public section


namespace Kernel.FirstWrites

/-- A root that admits reads alone [CONST-2, SHARE-1]. -/
def fixed : Root → Bool
  | .constant _ | .frozen _ => true
  | _ => false

theorem fixed_cases {r : Root} (h : fixed r = true) : (∃ k, r = .constant k) ∨ ∃ o, r = .frozen o := by
  cases r with
  | constant k => exact .inl ⟨k, rfl⟩
  | frozen o => exact .inr ⟨o, rfl⟩
  | _ => cases h

/-! ## The formal behind an attempt -/

section
variable {T : Type} [DecidableEq T] {tc : TypeCells T} {val : Valuation} {entry now : Store}
  {act : ActId} {l : Loc T}

/-- The location of an attempted write or take, with no premise that the
store admits it. -/
theorem located {P : Type} {c : Ctx T} {prog : OwnProgram T} {nodeOf : NodeMap P T} {r : StrandReach}
    {frames : List (Frame P)} {before : Nat → Option Store} {st0 : AState T} {node : Node T} {row : Row P}
    {acc : List RowEvent} {a : Access} {value : Option Held}
    (checked : attemptRealizes c prog nodeOf r frames val entry act before st0 node row now acc = true)
    (next : row.attempt r = .access a value) (writes : a.kind ≠ .read) (off : a.atWord = false) :
    ∃ sa, (nodeAccesses (keyWidths val) c st0 node.evs)[(RowEvent.accesses acc).length]? = some sa ∧
      a.kind = sa.kind ∧ ∃ l ∈ sa.locs,
        concretizesB c.tc val (formationStore entry now act l.known.root) act l a.place = true ∧
        l.stored c.tc val (formationStore entry now act l.known.root) act a.place = true := by
  unfold attemptRealizes at checked
  simp only [next, Bool.and_eq_true] at checked
  obtain ⟨sa, found, each⟩ := (Option.any_eq_true _ _).mp checked.2
  simp only [Bool.and_eq_true] at each
  have matched := each.1.1.1.2
  unfold accessMatches at matched
  simp only [Bool.and_eq_true] at matched
  obtain ⟨⟨⟨kind, _⟩, _⟩, place⟩ := matched
  refine ⟨sa, found, beq_iff_eq.mp kind, ?_⟩
  split at place
  · simp [off] at place
  · obtain ⟨l, hl, at_⟩ := List.any_eq_true.mp place
    simp only [Bool.and_eq_true, Bool.or_eq_true] at at_
    exact ⟨l, hl, at_.1, at_.2.2.resolve_left fun read => writes (beq_iff_eq.mp read)⟩

/-- A location stored in a value no one may write starts at a reference
parameter, unless it names a constant itself. -/
theorem formal {q : Place} (plain : l.known.hasDeref = false) (unnamed : ∀ c, l.known.root ≠ .constant c)
    (stored : l.stored tc val (formationStore entry now act l.known.root) act q = true)
    (at_ : fixed q.root = true) : ∃ x, l.known.root = .refParam x := by
  obtain ⟨r, hr, cover⟩ := storedStart plain stored
  rw [(ov_covers_iff.mp cover).1] at at_
  cases root : l.known.root with
  | refParam x => exact ⟨x, rfl⟩
  | constant c => exact absurd root (unnamed c)
  | binding x =>
    rw [root] at hr
    have eq : r = Place.binding act x := List.mem_singleton.mp hr
    rw [eq] at at_
    cases at_
  | state x =>
    rw [root] at hr
    simp only [formationStore, rootSel] at hr
    split at hr
    · have eq := List.mem_singleton.mp hr
      rw [eq] at at_
      cases at_
    · cases hr

omit [DecidableEq T] in
/-- An interval with no element stores nowhere, whatever its base. -/
theorem emptyRange {st : Store} {b : RunBase} (sel : concretize tc val st act l.known = some (.elems b [])) (q : Place) :
    l.stored tc val st act q = false := by
  simp [Loc.stored, sel, Sel.places]

end

/-- The exchanges of the members under way leave such a root as it is. -/
theorem named (xs : List (ActId × MemberAt)) {r : Root} (at_ : fixed r = true) : viewNames xs r = r := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have same : x.2.exchange x.1 r = r := by
      cases r <;> first | rfl | cases at_
    change viewNames xs (x.2.exchange x.1 r) = r
    rw [same]
    exact ih

/-- The formal behind an ordered member's attempt. The member's row is at a cut
where it would next write or take a constant or a frozen place. The node's next
access then has a location that starts at a reference parameter, and that the
starter's own reading stores at the same place. It need not be the last access
of the row, nor one the store admits. -/
theorem memberFormal {T : Type} [DecidableEq T] {xs : List (ActId × MemberAt)} {ok : Held → Prop}
    {D : String → Control SourcePt → Prop} {C : Control SourcePt → Control SourcePt → Prop} {R : StrandReach}
    {entry source now : Store} {r u row : Row SourcePt} {prior : List RowEvent} {a : Access} {value : Option Held}
    {c : Ctx T} {prog : OwnProgram T} {nodes : NodeMap SourcePt T} {frames : List (Frame SourcePt)} {v : Valuation}
    {base : ActId} {before : Nat → Option Store} {st : AState T} {node : Node T}
    (pair : NamedRows (viewNames xs) ok D C R entry source r u) (past : RowPrefix R r entry row now prior)
    (next : row.attempt R = .access a value)
    (tried : u.attemptsAll R (attemptRealizes c prog nodes R frames v source base before st node) source [] = true)
    (plain : ∀ sa ∈ nodeAccesses (keyWidths v) c st node.evs, ∀ l ∈ sa.locs, l.known.hasDeref = false)
    (unnamed : ∀ sa ∈ nodeAccesses (keyWidths v) c st node.evs, sa.kind ≠ .read → ∀ l ∈ sa.locs, ∀ k,
      l.known.root ≠ .constant k)
    (writes : a.kind ≠ .read) (at_ : fixed a.place.root = true) :
    ∃ viewed sa l x, NamedAs (viewNames xs) ok now viewed ∧
      (nodeAccesses (keyWidths v) c st node.evs)[(RowEvent.accesses prior).length]? = some sa ∧ a.kind = sa.kind ∧
      l ∈ sa.locs ∧ l.known.root = .refParam x ∧
      l.stored c.tc v (formationStore source viewed base (.refParam x)) base a.place = true := by
  obtain ⟨src, viewed, sourcePast, cut⟩ := pair.atPrefix past
  have here := Row.attempts_here (sourcePast.attemptsAll tried)
  have same : a.place.renamed (viewNames xs) = a.place := by
    unfold Place.renamed
    rw [named xs at_]
  have off : (a.renamed (viewNames xs)).atWord = false := by
    unfold Access.renamed
    rw [same]
    unfold Access.atWord
    split
    · rename_i eq
      have eq : a.place = _ := eq
      rw [eq] at at_
      cases at_
    · rfl
  obtain ⟨sa, found, kind, l, mem, _, stored⟩ := located here (cut.attempt next) writes off
  have stored : l.stored c.tc v (formationStore source viewed base l.known.root) base
      (a.place.renamed (viewNames xs)) = true := stored
  rw [same] at stored
  have listed := List.mem_of_getElem? found
  have kind : a.kind = sa.kind := kind
  obtain ⟨x, root⟩ := formal (plain sa listed l mem) (unnamed sa listed (kind ▸ writes) l mem) stored at_
  rw [RowEvent.accesses_renamed, List.length_map] at found
  rw [root] at stored
  exact ⟨viewed, sa, l, x, cut.seen, found, kind, mem, root, stored⟩

/-! ## What the steps before it wrote -/

section
open CallProof
variable {C P : Type} [Code C P] {c : C} {env : Env} {ms : Nat → Machine P} {m : Machine P} {x : Strand P}
  {k : Nat} {a : Access}

/-- A completed row wrote and took nothing there. -/
theorem row_spares {r : StrandReach} {row : Row P} {s t : Store} {evs : List RowEvent} {ctl : Control P}
    (ran : execRow r row s [] = .ok t evs ctl) (mem : a ∈ RowEvent.accesses evs) (at_ : fixed a.place.root = true) :
    a.writes = false := by
  obtain ⟨_, hs, defined, _⟩ := SerialMemberTwin.row_defined ran a mem
  simp only [Access.defined, Bool.and_eq_true] at defined
  exact Allowed.reads (.inr ⟨hs, defined.2⟩) (fixed_cases at_)

/-- The accesses at such a root that are no reads, by what a strand does at a
machine: the first write of an object it creates, or a step it owes. -/
inductive Lifecycle (c : C) (m : Machine P) (x : Strand P) (a : Access) : Prop
  | created {f callers store evs kind walk v dest next}
      (ran : StepUses.Ran c m x f callers store evs (.create kind walk v dest next))
      (place : a.place = ⟨kind.root (f.origin, (m.counts f.origin).creations), []⟩) : Lifecycle c m x a
  | owed (owes : x.pending ≠ []) : Lifecycle c m x a

theorem fixed_write (why : Cause c m x k a) (at_ : fixed a.place.root = true) (writes : a.writes = true) :
    Lifecycle c m x a := by
  have no : ¬ Allowed a := fun ok => by
    rw [ok.reads (fixed_cases at_)] at writes
    cases writes
  cases why with
  | row ran here =>
    obtain ⟨raw, atIndex, rfl⟩ := Option.map_eq_some_iff.mp here
    have missed := row_spares ran.row (List.mem_of_getElem? atIndex) at_
    exact (Bool.false_ne_true (missed.symm.trans writes)).elim
  | control ran made =>
    cases made with
    | named q mem adm => exact (no (.inr ⟨_, adm⟩)).elim
    | closed q mem adm => exact (no (.inr ⟨_, adm⟩)).elim
    | returned q mem vs ret adm => exact (no (.inr ⟨_, adm⟩)).elim
    | discarded => cases at_
    | created kind walk v dest next is =>
      subst is
      exact .created ran rfl
  | late made =>
    cases made with
    | release owes => exact .owed (by rw [owes]; exact List.cons_ne_nil _ _)
    | emptied owes => exact .owed (by rw [owes]; exact List.cons_ne_nil _ _)
    | given owes => exact .owed (by rw [owes]; exact List.cons_ne_nil _ _)
    | copied => cases writes
    | reduced _ _ _ _ allowed => exact (no allowed).elim
    | joined _ _ _ _ _ allowed => exact (no allowed).elim
    | word => cases writes
    | test _ _ _ tested mem =>
      exact (no (.inl (StepWalk.evalTest_reads tested (fun _ h => nomatch h) a mem))).elim
    | resumed _ _ allowed => exact (no allowed).elim
    | produced _ _ allowed => exact (no allowed).elim

/-- An earlier write over a constant or frozen place created the object there,
or was a step a strand owed. No row, call result, host outcome or join made
it. -/
theorem touched_fixed {p e t n : Nat} {q : Place} (run : RunTo c env ms p) (le : t < p)
    (touched : Touched ms e t n q) (at_ : fixed q.root = true) :
    ∃ t' s x a, e ≤ t' ∧ t' ≤ t ∧ (ms t').strand? s = some x ∧ a.place.covers q = true ∧ Lifecycle c (ms t') x a := by
  obtain ⟨t', n', s, _, a, after, pre, made, writes, over⟩ := touched
  have upto : t' ≤ t := by
    unfold Precedes at pre
    omega
  obtain ⟨_, step⟩ := run.2 t' (by omega)
  obtain ⟨_, _, x, look, why⟩ := cause (run.started (by omega)) step made.listed
  rw [(ov_covers_iff.mp over).1] at at_
  exact ⟨t', s, x, a, after, upto, look, over, fixed_write why at_ writes⟩

/-- No earlier write covers a named constant's place, but for a step a strand
owed: a creation writes the root of an object. -/
theorem touched_constant {p e t n : Nat} {q : Place} {name : String} (run : RunTo c env ms p) (le : t < p)
    (touched : Touched ms e t n q) (root : q.root = .constant name) :
    ∃ t' s x, e ≤ t' ∧ t' ≤ t ∧ (ms t').strand? s = some x ∧ x.pending ≠ [] := by
  obtain ⟨t', s, x, a, after, upto, look, over, why⟩ := touched_fixed run le touched (by rw [root]; rfl)
  refine ⟨t', s, x, after, upto, look, ?_⟩
  cases why with
  | owed owes => exact owes
  | @created _ _ _ _ kind _ _ _ _ _ place =>
    have same := (ov_covers_iff.mp over).1
    rw [place, root] at same
    cases kind <;> cases same

end

#print axioms memberFormal
#print axioms emptyRange
#print axioms fixed_write
#print axioms touched_fixed
#print axioms touched_constant

end Kernel.FirstWrites

module

public import Whitefoot.BodyPositions
public import Whitefoot.DescribeProof.EntryCalls
public import Whitefoot.ReadProgram.CallableLaws
public import Whitefoot.ReadProgram.LinkCapacity
public import Whitefoot.ReadProgram.Parallel

/-! # A row calls only functions the entry reaches

The entry's checks cover the instances its calls reach. A function of the
source is one instance, so a caller the entry reaches calls functions it
reaches too. -/

@[expose] public section

namespace Kernel.ReadProgram.Parallel
open L3 DescribeProof
open DescribeProof.EntryCalls (stage_facts listed_original value_side)
open DescribeProof.CallEdges (Rowed)
open DescribeProof.RootTypes (found_prod)
open SourceStarts (SameCall)

/-- A complete reading has no row that calls another function. -/
theorem calleesRead {g : Given} {src : SourceProgram} {r : Parallel}
    (read : readParallel g src = .ok r) (complete : r.unread = []) :
    r.built.strayCallees r.code.base.params = [] := by
  unfold readParallel at read
  dsimp only at read
  cases result : readCallsChecked (builtOf g src) (outerOf (builtOf g src))
      (programSites (builtOf g src) (outerOf (builtOf g src))) with
  | error e => rw [result] at read; cases read
  | ok calls =>
    rw [result] at read
    cases read
    exact (List.append_eq_nil_iff.mp
      (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp complete).2).1).2

private theorem call_kid {s c : Tree} (mem : c ∈ s.kids) (is : c.prod = "call") :
    Tree.node "expr" [c] ∈ rowCallees s :=
  List.mem_flatMap.mpr ⟨c, mem, by simp [is]⟩

private theorem expr_kid {s e : Tree} (mem : e ∈ s.kids) (is : e.prod = "expr") : e ∈ rowCallees s :=
  List.mem_flatMap.mpr ⟨e, mem, by simp [is]⟩

private theorem right_kid {s v e : Tree} (mem : v ∈ s.kids) (is : v.prod ∈ letRights)
    (inside : e ∈ v.kids) (kind : e.prod = "expr") : e ∈ rowCallees s := by
  refine List.mem_flatMap.mpr ⟨v, mem, ?_⟩
  simp only [letRights, List.mem_cons, List.not_mem_nil, or_false] at is
  rcases is with is | is | is | is <;> simp [is, letRights, inside, kind]

/-- The expression of a row that is a call is one the reader checks. -/
theorem rowCallees_mem {s e : Tree} {ck : List Tree} (row : RowCall s e)
    (kids : e.kids = [.node "call" ck]) : e ∈ rowCallees s := by
  cases row with
  | tuple _ _ call => exact call_kid (List.mem_of_find?_eq_some call) (found_prod call)
  | value _ form expr =>
    obtain ⟨mem, is⟩ := value_side form
    exact right_kid mem (by rcases is with is | is <;> simp [is, letRights])
      (List.mem_of_find?_eq_some expr) (found_prod expr)
  | bound _ _ right expr =>
    exact right_kid (List.mem_of_find?_eq_some right) (by simp [found_prod right, letRights])
      (List.mem_of_find?_eq_some expr) (found_prod expr)
  | passed _ _ right expr =>
    exact right_kid (List.mem_of_find?_eq_some right) (by simp [found_prod right, letRights])
      (List.mem_of_find?_eq_some expr) (found_prod expr)
  | tested _ expr => exact expr_kid (List.mem_of_find?_eq_some expr) (found_prod expr)
  | assigned _ expr => exact expr_kid (List.mem_of_find?_eq_some expr) (found_prod expr)
  | given _ expr => exact expr_kid (List.mem_of_find?_eq_some expr) (found_prod expr)
  | alone _ rest =>
    obtain rfl := List.singleton_inj.1 kids
    exact call_kid (by rw [rest]; exact List.mem_cons_self) rfl
  | returned _ exprs =>
    have mem : e ∈ s.kids.filter (·.prod == "expr") := by rw [exprs]; exact List.mem_singleton_self _
    obtain ⟨mem, is⟩ := List.mem_filter.mp mem
    exact expr_kid mem (eq_of_beq is)

/-- The row at a point of a function of the source names a callee among the
calls of the instance the function is. -/
theorem calleeNamed {g : Given} {src : SourceProgram} {prm : RowParams}
    (clean : (builtOf g src).strayCallees prm = []) {f : SourceFn} (hf : f ∈ (builtOf g src).source.fns)
    {p : SourcePt} {s0 e : Tree} (stands : stmtAt f.body p.pos = some s0)
    (placed : DescribeProof.EntryCalls.Placed prm (builtOf g src).source f p s0 e) {ck : List Tree} {n : String}
    (kids : e.kids = [.node "call" ck])
    (called : resolveCall prm (builtOf g src).source (.node "call" ck) = .function n) :
    ∃ i ∈ (builtOf g src).parts.instances, f.name = (builtOf g src).parts.name i ∧
      n ∈ (builtOf g src).calledNames i := by
  obtain ⟨t, mem, fn, rfl⟩ := source_functions (g := g) (src := src) f hf
  obtain ⟨i, hi, _, _, _, _, _, _, name, find⟩ := Declarations.unitOf (g := g) (p := src) mem fn
  obtain ⟨⟨u, tr⟩, found, eq⟩ := Option.bind_eq_some_iff.mp find
  change tr = some t at eq
  subst tr
  have key : u.inst = some i := by simpa using List.find?_some found
  refine ⟨i, hi, name, ?_⟩
  have all := List.flatMap_eq_nil_iff.mp clean _ (List.mem_of_find?_eq_some found)
  dsimp only at all
  rw [key] at all
  dsimp only at all
  have here := List.flatMap_eq_nil_iff.mp
    (List.flatMap_eq_nil_iff.mp all p.pos (mem_bodyPositions stands)) s0 (Option.mem_toList.mpr stands)
  obtain ⟨s, hs, x, hx, ck0, inner, same⟩ :
      ∃ s ∈ s0.stmt :: ((partMove? (scopeAt (readFn t) p.pos) s0.stmt).map (·.stmt)).toList,
        ∃ x ∈ rowCallees s, ∃ ck0, x.kids = [.node "call" ck0] ∧ SameCall ck ck0 := by
    rcases placed with ⟨s, rowed, call⟩ | ⟨es, j, second, stage, expr⟩
    · refine ⟨s, ?_, e, rowCallees_mem call kids, ck, kids, rfl, rfl⟩
      rcases rowed with ⟨_, _, rfl⟩ | ⟨_, m, moved, rfl⟩
      · exact List.mem_cons_self
      · rw [moved]
        exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
    · obtain ⟨_, whole, _, _⟩ := stage_facts stage
      rw [whole] at expr
      obtain ⟨x, ck0, there, inner, same, _⟩ := listed_original expr kids
      obtain ⟨mem, is⟩ := List.mem_filter.mp (List.mem_of_getElem? there)
      exact ⟨s0.stmt, List.mem_cons_self, x, expr_kid mem (eq_of_beq is), ck0, inner, same⟩
  have res : resolveCall prm (builtOf g src).source (.node "call" ck0) = .function n := by
    rw [← called]
    simp only [resolveCall, Tree.kids, same.2]
  have gone : strayCallee prm (builtOf g src).source ((builtOf g src).calledNames i) u.site x = none :=
    List.filterMap_eq_nil_iff.mp (List.flatMap_eq_nil_iff.mp here s hs) x hx
  by_cases known : n ∈ (builtOf g src).calledNames i
  · exact known
  · simp [strayCallee, inner, res, known] at gone

/-- A name that is an instance the entry reaches. -/
def EntryReaches (e : SuccessfulEntry) (b : Built) (fn : String) : Prop :=
  ∃ i, e.reaches i ∧ fn = b.parts.name (e.enc.pack i)

/-- What the body of a reached instance calls is reached. -/
theorem EntryReaches.called {e : SuccessfulEntry} {b : Built}
    (modules : b.parts.given.modules = e.pr) (typed : b.parts.typed = e.p.typed e.pr e.l3)
    {i : Modules.Inst} (caller : EntryReaches e b (b.parts.name i)) {n : String}
    (call : n ∈ b.calledNames i) : EntryReaches e b n := by
  obtain ⟨k, reach, name⟩ := caller
  obtain rfl := name_injective name
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp call
  rw [modules, typed] at hj
  obtain ⟨site, step⟩ := mem_succsOf.mp hj
  obtain ⟨dst, request, rfl⟩ := ((e.view e.r e.entry k reach).2.2.2.2.2.2.1 j site).mp step
  exact ⟨dst, GeneratedProof.joinWalk reach (.next k dst dst ⟨site, request⟩ (.refl dst)), rfl⟩

/-- A row of a function the entry reaches enters only functions of the source
that it reaches. -/
theorem calleeReached {g : Given} {src : SourceProgram} {r : Parallel} {e : SuccessfulEntry}
    (read : readParallel g src = .ok r) (complete : r.unread = [])
    (modules : g.modules = e.pr) (typed : typedProgram g src = e.p.typed e.pr e.l3)
    {f : SourceFn} (hf : f ∈ r.built.source.fns) (caller : EntryReaches e r.built f.name)
    {p : SourcePt} {s0 x : Tree} (stands : stmtAt f.body p.pos = some s0)
    (placed : DescribeProof.EntryCalls.Placed r.code.base.params r.built.source f p s0 x) {ck : List Tree} {n : String}
    (kids : x.kids = [.node "call" ck])
    (called : resolveCall r.code.base.params r.built.source (.node "call" ck) = .function n) :
    EntryReaches e r.built n := by
  have clean := calleesRead read complete
  have built := (parallelSource read).1
  rw [built] at hf caller placed called clean ⊢
  obtain ⟨i, _, name, mem⟩ := calleeNamed clean hf stands placed kids called
  rw [name] at caller
  exact caller.called modules typed mem

#print axioms calleesRead
#print axioms calleeNamed
#print axioms calleeReached

end Kernel.ReadProgram.Parallel

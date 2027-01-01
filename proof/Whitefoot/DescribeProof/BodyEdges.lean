module

public import Whitefoot.DescribeProof.KnownReferents.Places
public import Whitefoot.DescribeProof.RootTypes.Backed
public import Whitefoot.DescribeProof.ListLanding
public import Whitefoot.DescribeProof.SiteResume
public import Whitefoot.DescribeProof.InPlaceCalls
public import Whitefoot.DescribeProof.Forms.Start
public import Whitefoot.DescribeProof.Forms.Opening
public import Whitefoot.DescribeProof.Forms.Routes

/-!
# Matching body and host results with their continuations (part L8, #2187)

Read the same expression on both sides. An entering call names either
a source function or a supplied instance. A row after a part
move has the statement's phase-zero call, followed by the leaves of
the names that held the moved values.
-/

@[expose] public section


namespace Kernel.DescribeProof.CallLanding

open CallEdges EntryCalls OwedRows FormsProof _root_.Kernel.DescribeProof.Formed
open RootTypes (among letParts)

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
  {f : SourceFn} {pt resume : SourcePt} {act : ActId} {ctl : Control SourcePt}
  {dests : List Place} {r : StrandReach} {u v : Store} {es : List RowEvent}
  {ed : SymEdge σ} {c : SymCall σ} {t s : Tree}

/-- The two readings at phase zero agree on how the call returns. -/
theorem statement_lands (returns : Resumes ctl dests resume) {pi : PosInfo} {rd : ActReads σ} {fuel : Nat}
    (measure : rd.measure = measured? prm src)
    (named : pt.fn = f.name) (caller : pt.caller = none) (zero : pt.phase = 0)
    (following : pi.next = followingWith f.body pt.pos)
    (one : pi.stmt.prod = "let_stmt" → (among letParts pi.stmt.kids).length ≤ 1)
    (ran : execRow r (stmtRow (fun q _ => q) prm src posInfo pt act f pi) u [] =
      .ok v es ctl)
    (edge : ed ∈ stmtEdges prm sp src f pt pi.stmt rd fuel) (called : ed.call = some c) :
    ResultSource prm src f.name c.info.callee ctl ∧
    ∃ l, Landed prm src f pt.pos pi.stmt l ∧ l.Dests act pt.pos pi.stmt dests ∧
      l.next.map (pointOf f.name) = some resume ∧ EdgeLands rd fuel f pt pi.stmt l ed c := by
  obtain ⟨x, hx, enters⟩ : ∃ x, RowCall pi.stmt x ∧ Operand prm src pt.fn x ctl := by
    have fired := own_execRow_finishes r stmtRow_called ran
    have first : pt.phase ≠ guardCallPhase := by rw [zero]; decide
    cases returns <;> exact fired.imp fun _ h => ⟨h.1.row first, h.2⟩
  have ordinary : ∀ {e' dc'}, pi.stmt.prod = "return_stmt" → pi.stmt.kids.filter (·.prod == "expr") = [e'] →
      declaredTail? prm sp src f e' = some dc' → False := by
    intro e' dc' kind sole made
    obtain rfl := rowCall_same one hx (.returned kind sole)
    have transfers := tail_transfers (declared_tail made).2.2.2
    cases returns with
    | body => exact Enters.plain enters transfers
    | host => exact (HostRow.calls enters).plain transfers
  rcases stmtEdges_lands named caller ed edge c called with (five | guard) | ⟨kind, _, _, sole, made⟩ |
    ⟨dc, ⟨e, at_, declared⟩, lands⟩
  · rw [zero] at five
    cases five
  · exact absurd (zero.symm.trans guard.1) (by decide)
  · exact (ordinary kind sole made).elim
  have same := rowCall_same one hx at_
  subst x
  rw [named] at enters
  obtain ⟨name, names, entryAt⟩ := returns.names enters
  constructor
  · have sited := (stmtEdges_sited measure (fun guard => absurd (zero.symm.trans guard.1) (by decide)) ed edge).resolve_right (by
      rintro ⟨kind, _, _, _, _, _, _, _, _, _, sole, made, _⟩
      exact ordinary kind sole made)
    rcases sited.1 c called with ⟨five, _⟩ | ⟨_, _, making, read⟩
    · rw [zero] at five
      cases five
    have byDecl := read.given measure making
    obtain ⟨y, hy, dec⟩ := making
    obtain rfl := rowCall_same one hy at_
    rw [byDecl.callee, (names_declared names dec).2]
    exact entryAt
  have ends : dc.endsRow = true := by
    rcases declared_cases declared with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ |
      ⟨ck, _, _, _, _, _, kids, _, op, _⟩
    · rfl
    · rfl
    obtain ⟨ck', kids', _, resolved⟩ := names
    have eq : ck = ck' := by simpa using kids.symm.trans kids'
    subst ck'
    rcases resolved with callee | ⟨_, _, callee, _⟩ <;> rw [callee] at op <;> cases op
  obtain ⟨l, landed, result⟩ := lands ends
  have actual := own_execRow_finishes r (stmtRow_lands named caller following fun _ => by rw [zero]; decide) ran
  obtain ⟨other, h, places, next⟩ : ∃ l, Landed prm src f pt.pos pi.stmt l ∧
      l.Dests act pt.pos pi.stmt dests ∧ l.next.map (pointOf f.name) = some resume := by
    cases returns <;> exact actual
  obtain rfl := landed_same one landed h
  exact ⟨_, landed, places, next, result⟩

/-- The guard of an atomic statement takes its call's result as the machine has
it. -/
theorem guard_lands (returns : Resumes ctl dests resume) {pi : PosInfo} {rd : ActReads σ} {fuel : Nat}
    (measure : rd.measure = measured? prm src) (named : pt.fn = f.name) (caller : pt.caller = none)
    (stands : stmtAt f.body pt.pos = some t) (same : pi.stmt = t.stmt) (guard : AtGuard pt t.stmt)
    (ran : execRow r (stmtRow (fun q _ => q) prm src posInfo pt act f pi) u [] = .ok v es ctl)
    (edge : ed ∈ stmtEdges prm sp src f pt t.stmt rd fuel) (called : ed.call = some c) :
    ∃ g rd', guardCall? prm src f.name t.stmt = some g ∧ ResultSource prm src f.name c.info.callee ctl ∧
      dests = [Place.binding act (hiddenName "result" pt.pos)] ∧ resume = pointOf f.name ((pt.pos, guardTestPhase), []) ∧
      EdgeLands rd' fuel f { pt with phase := 0 } (guardTest g) (guardLanding pt.pos) ed c := by
  obtain ⟨g, dc, call, declared, read, lands⟩ := stmtEdges_guarded stands guard edge called
  obtain ⟨found, expr, _⟩ := guardCall_facts call
  have placed := own_execRow_finishes r (guardRow_lands named caller (by rw [same]; exact guard)) ran
  obtain ⟨x, hx, enters⟩ : ∃ x, CallAt pt.phase pi.stmt x ∧ Operand prm src pt.fn x ctl := by
    have fired := own_execRow_finishes r stmtRow_called ran
    cases returns <;> exact fired
  obtain rfl : g = x := by
    rcases hx with row | ⟨_, _, other, _⟩
    · exact (rowCall_plain row (by rw [same]; exact guard.2)).elim
    · rw [same, found] at other
      exact Option.some.inj other
  rw [named] at enters
  obtain ⟨name, names, entryAt⟩ := returns.names enters
  have byDecl := read.given (sp := sp) measure ⟨g, guardTest_call expr, declared⟩
  refine ⟨g, _, call, ?_, ?_, ?_, lands⟩
  · rw [byDecl.callee, (names_declared names declared).2]
    exact entryAt
  · cases returns with
    | body => exact placed.1
    | host => exact congrArg (fun d => [d]) placed.1
  · cases returns <;> exact placed.2

/-- The position before the call, the statement evaluated there and
the result places. The machine resumes at the statement's successor. -/
def StatementDelivery (prm : RowParams) (src : Source) (f : SourceFn) (pt : SourcePt) (t : Tree)
    (act : ActId) (dests : List Place) (resume : SourcePt) (ed : SymEdge σ) (c : SymCall σ) : Prop :=
  ∃ s rd fuel l, Rowed f pt t s ∧ LandedAt prm src f pt s l ∧ l.Dests act pt.pos s dests ∧
    l.next.map (pointOf f.name) = some resume ∧ EdgeLands rd fuel f { pt with phase := 0 } s l ed c

/-- A call returns either to a statement continuation or to the next
stage of a list of return expressions. -/
def Delivered (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (pt : SourcePt) (t : Tree)
    (act : ActId) (dests : List Place) (ctl : Control SourcePt) (resume : SourcePt) (ed : SymEdge σ) (c : SymCall σ) : Prop :=
  ResultSource prm src f.name c.info.callee ctl ∧
    (StatementDelivery prm src f pt t act dests resume ed c ∨
      ∃ xs i second, listStage? prm src f.name t.stmt pt.phase = some (xs, i, second) ∧
        dests = [listSlot act i] ∧ resume = { pt with phase := afterListed xs.length i } ∧
        ListLanding f pt xs i ed c ∧ ListName prm sp src f pt xs i ed c)

private theorem more_leaves {rd : ActReads σ} {fuel : Nat} {l : Landing}
    (h : EdgeLands rd fuel f { pt with phase := 0 } s l ed c) (held : List (String × String))
    (parts : ∀ x ∈ held, HeldPart f pt.pos x.2) :
    EdgeLands rd fuel f { pt with phase := 0 } s l
      { ed with src := pt, call := some { c with after := c.after ++ held.map fun x => .leave x.2 } }
      { c with after := c.after ++ held.map fun x => .leave x.2 } := by
  obtain ⟨name, args, live, goes, first, gone, split, leaves, takes⟩ := h
  refine ⟨name, args, live, goes, first, gone ++ held.map (fun x => .leave x.2), ?_, ?_, takes⟩
  · dsimp only
    rw [split, List.append_assoc]
  · intro x hx
    rcases List.mem_append.mp hx with old | new
    · exact leaves x old
    obtain ⟨x, mem, rfl⟩ := List.mem_map.mp new
    exact ⟨_, rfl, .inr (parts x mem)⟩

theorem source_lands (returns : Resumes ctl dests resume) (found : src.fn? pt.fn = some f) (named : pt.fn = f.name) (caller : pt.caller = none)
    (stands : stmtAt f.body pt.pos = some t) (derived : RootTypes.Each RootTypes.Derived t.stmt)
    (ran : execRow r (sourceRowOf prm src posInfo pt act) u [] = .ok v es ctl)
    (edge : ed ∈ symEdgesOf prm sp src f pt) (called : ed.call = some c) :
    Delivered prm sp src f pt t act dests ctl resume ed c := by
  rcases symEdges_sited stands edge (.inl (by rw [called]; exact Option.some_ne_none _)) with
    tail | ⟨five, _⟩ | ⟨stage, stmt, _, _, rowed, _⟩ | ⟨xs, i, second, stage⟩
  · have never := own_execRow_finishes r (tail_row tail caller found named stands) ran
    cases returns <;> exact never.elim
  · unfold sourceRowOf at ran
    obtain ⟨_, _, eq⟩ := InPlaceCalls.sourceRow_joins five ran
    cases returns <;> cases eq
  rotate_left
  · obtain ⟨body, result⟩ := stage_lands returns found named caller stands ran edge called stage
    exact ⟨body, .inr ⟨xs, i, second, stage, result⟩⟩
  have one := rowed_side derived rowed
  obtain ⟨pi, info, st, sc, following⟩ : ∃ pi, posInfo f pt.pos = some pi ∧ pi.stmt = t.stmt ∧
      pi.scope = scopeAt f pt.pos ∧ pi.next = followingWith f.body pt.pos := by
    unfold posInfo
    rw [stands]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  unfold sourceRowOf sourceRowWith at ran
  have stage' : listStage? prm src pt.fn pi.stmt pt.phase = none := by rw [named, st]; exact stage
  simp only [caller, found, info, stage'] at ran
  unfold symEdgesOf at edge
  simp only [stands, stage] at edge
  rcases rowed with ⟨zero, none_, rfl⟩ | ⟨second, m, moved, rfl⟩ | ⟨guard, kind, _, _, _, rfl⟩
  · have off : partMove? pi.scope pi.stmt = none := by rw [sc, st]; exact none_
    simp only [off] at ran
    simp only [none_] at edge
    rw [← st] at one
    rw [← st] at edge
    obtain ⟨body, l, landed, places, next, result⟩ := statement_lands returns (by exact rfl) named caller zero following one ran edge called
    rw [st] at landed places result
    obtain ⟨fn, pos, phase, own⟩ := pt
    dsimp only at zero
    subst phase
    exact ⟨body, .inl ⟨_, _, _, l, .inl ⟨rfl, none_, rfl⟩, .inl ⟨show (0 : Nat) ≠ 2 by decide, landed⟩, places, next, result⟩⟩
  · have on_ : partMove? pi.scope pi.stmt = some m := by rw [sc, st]; exact moved
    simp only [on_, second, show afterPartMove ≠ 0 by decide, ↓reduceIte] at ran
    simp only [moved, second, show (afterPartMove == 0) = false by decide, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte] at edge
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp edge
    cases cx : x.call with
    | none => simp [cx] at called
    | some y =>
      simp only [cx, Option.some.injEq] at called
      subst c
      have plain : ({ pt with phase := 0 } : SourcePt) = { fn := pt.fn, pos := pt.pos } := by
        simp only [caller]
      rw [← plain] at ran
      obtain ⟨body, l, landed, places, next, result⟩ := statement_lands returns (pt := { pt with phase := 0 })
        (pi := { pi with stmt := m.stmt, scope := m.names pt.pos ++ pi.scope })
        (by exact rfl) named caller rfl following one ran hx cx
      exact ⟨body, .inl ⟨_, _, _, l, .inr (.inl ⟨second, m, moved, rfl⟩), .inl ⟨by rw [second]; decide, landed⟩, places, next,
        more_leaves result (m.names pt.pos) (fun x mem => ⟨t, m, stands, moved, x.1, mem⟩)⟩⟩
  · have whole : partMove? (scopeAt f pt.pos) t.stmt = none := by
      cases moved : partMove? (scopeAt f pt.pos) t.stmt with
      | none => rfl
      | some m => exact (partMove_not_atomic moved ((partMove_prod moved).trans kind)).elim
    have off : partMove? pi.scope pi.stmt = none := by rw [sc, st]; exact whole
    simp only [off] at ran
    simp only [whole] at edge
    obtain ⟨g, rd', call, body, places, next, result⟩ := guard_lands returns (by exact rfl) named caller stands st
      ⟨guard, kind⟩ ran edge called
    obtain ⟨found', expr', _⟩ := guardCall_facts call
    exact ⟨body, .inl ⟨guardTest g, rd', _, guardLanding pt.pos, .inr (.inr ⟨guard, kind, g, found', expr', rfl⟩), .inr ⟨guard, rfl⟩,
      places, congrArg some next.symm, result⟩⟩

private theorem partition_tail {α : Type} (p : α → Bool) (xs ys : List α) (b : Bool)
    (first : ∀ x ∈ xs, p x = false) (last : ∀ y ∈ ys, p y = b) :
    ((xs ++ ys).partition p).2 ++ ((xs ++ ys).partition p).1 = xs ++ ys := by
  rw [List.partition_eq_filter_filter]
  simp only [List.filter_append, Function.comp_def]
  have empty : xs.filter p = [] := List.filter_eq_nil_iff.mpr fun x hx => by simp [first x hx]
  have full : xs.filter (fun x => !p x) = xs := List.filter_eq_self.mpr fun x hx => by simp [first x hx]
  cases b
  · have no : ys.filter p = [] := List.filter_eq_nil_iff.mpr fun y hy => by simp [last y hy]
    have all : ys.filter (fun y => !p y) = ys := List.filter_eq_self.mpr fun y hy => by simp [last y hy]
    simp [empty, full, no, all]
  · have no : ys.filter (fun y => !p y) = [] := List.filter_eq_nil_iff.mpr fun y hy => by simp [last y hy]
    simp [empty, full, no, List.filter_eq_self.mpr last]

/-- The walk can defer scope ends without changing the order of the
acts. In a tuple the temporary holding all results leaves after the
last field is bound, before any of the statement's other scope ends. -/
theorem EdgeLands.order {rd : ActReads σ} {fuel : Nat} {l : Landing}
    (h : EdgeLands rd fuel f pt s l ed c) :
    (walkLeaves ed c.after).2 ++ (walkLeaves ed c.after).1 = c.after := by
  obtain ⟨first, gone, split, leaves, takes⟩ := h.takes
  let p : Act σ → Bool := fun
    | .leave _ => !ed.passed.isEmpty
    | _ => false
  have last : ∀ y ∈ gone, p y = !ed.passed.isEmpty := by
    intro y hy
    obtain ⟨_, rfl, _⟩ := leaves y hy
    rfl
  change (c.after.partition p).2 ++ (c.after.partition p).1 = c.after
  rw [split]
  cases l with
  | bound =>
    obtain ⟨_, rfl⟩ := takes
    exact partition_tail p _ gone _ (by simp [p]) last
  | held =>
    change first = [] at takes
    subst first
    exact partition_tail p [] gone _ (by simp) last
  | listed =>
    obtain ⟨_, _, _, rfl⟩ := takes
    rw [List.append_assoc _ [_] gone]
    refine partition_tail p _ _ (!ed.passed.isEmpty) ?_ ?_
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      obtain ⟨_, _, hx⟩ := List.mem_flatMap.mp hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rfl
      exact last y hy
  | updated =>
    obtain ⟨_, _, _, _, _, _, put, made, rfl⟩ := takes
    refine partition_tail p [put] gone _ ?_ last
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    unfold updateActs at made
    dsimp only at made
    obtain ⟨⟨_, _⟩, _, made⟩ := Option.bind_eq_some_iff.mp made
    dsimp only at made
    split at made
    all_goals
      obtain ⟨⟨_, _⟩, eq, made⟩ := Option.bind_eq_some_iff.mp made
      cases eq
    all_goals
      obtain ⟨⟨_, _⟩, _, eq⟩ := Option.bind_eq_some_iff.mp made
      cases eq
      rfl

/-- The tree a row reads its call from is no atomic statement. -/
theorem Landed.not_atomic {pos : SPos} {l : Landing} (h : Landed prm src f pos s l) :
    s.prod ≠ "atomic_stmt" := by
  intro kind
  cases h with
  | tuple k | packed k | value k | bound k | passed k | tested k | returned k | assigned k | updated k
  | given k | discarded k | released k | alone k => simp [kind] at k

/-- A delivery to an enclosing initializer has a different successor
from the statement's own. Only in this case can the test for an atomic
completion have to look outside the statement's block. -/
theorem Delivered.destination (named : pt.fn = f.name) (stands : stmtAt f.body pt.pos = some t)
    (h : Delivered prm sp src f pt t act dests ctl resume ed c) :
    ed.dst = resume ∨ ∃ pos x target, enclosingInit f.body pt.pos = some (pos, x) ∧
      followingWith f.body pos = some target ∧
      leavingRootsBy posInfo f pt.pos 0 target.1.1 target.1.2 = [] ∧
      leavesAtomic f.body pt.pos target.1.1 target.1.2 = true := by
  rcases h.2 with ordinary | ⟨_, _, _, _, _, rfl, list, _⟩
  rotate_left
  · exact .inl list.destination
  obtain ⟨s, rd, fuel, l, _, landed, _, next, result⟩ := ordinary
  obtain ⟨q, at_, dst, _⟩ := result.goes
  rw [at_, Option.map_some] at next
  have finish (stays : throughCompletion f.body pt.pos 0 q = q) : ed.dst = resume := by
    change ed.dst = pointOf pt.fn (throughCompletion f.body pt.pos 0 q) at dst
    rw [dst, stays, named]
    exact Option.some.inj next
  have onward_ (h : onward f pt.pos = some q) : ed.dst = resume := by
    obtain ⟨a, followed, eq⟩ := Option.map_eq_some_iff.mp h
    apply finish
    rw [← eq]
    exact SiteResume.continuation_stays stands followed 0
  have here (ph : Nat) (h : some ((pt.pos, ph), ([] : List Passed)) = some q) : ed.dst = resume := by
    apply finish
    rw [← Option.some.inj h]
    exact stays_here stands
  rcases landed with ⟨_, landed⟩ | ⟨_, rfl⟩
  rotate_left
  · exact .inl (here guardTestPhase at_)
  cases landed with
  | tuple | bound | updated | alone => exact .inl (onward_ at_)
  | packed | value | passed | tested | returned | assigned => exact .inl (here 1 at_)
  | discarded => exact .inl (here 15 at_)
  | released =>
    obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp at_
    exact .inl (here discardPhase (congrArg some eq))
  | @given pos x _ init =>
    obtain ⟨a, followed, eq⟩ := Option.map_eq_some_iff.mp at_
    unfold stmtContinuation at eq
    split at eq
    · rename_i empty
      cases leaves : leavesAtomic f.body pt.pos a.1.1 a.1.2 with
      | false =>
        apply Or.inl
        apply finish
        rw [← eq]
        simp [throughCompletion, leaves]
      | true => exact .inr ⟨pos, x, a, init, followed, List.isEmpty_iff.mp empty, leaves⟩
    · exact .inl (here 1 (congrArg some eq))

/-- No binding of an atomic statement ends before the result of its guard is
tested. -/
theorem guard_untested (stands : stmtAt f.body pt.pos = some t) (kind : t.stmt.prod = "atomic_stmt") :
    leavingRootsBy posInfo f pt.pos 0 pt.pos 3 [] = [] := by
  obtain ⟨i, info, st, here, header⟩ : ∃ i, posInfo f pt.pos = some i ∧ i.stmt = t.stmt ∧
      i.here = scopeOfPoint f pt.pos 0 ∧ i.header = scopeOfPoint f pt.pos 2 := by
    unfold posInfo
    rw [stands]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  have value : valueForm? i.stmt = none := by simp [valueForm?, st, kind]
  have give : i.stmt.prod ≠ "give_stmt" := by
    rw [st, kind]
    decide
  have zero : pointScopeBy posInfo f pt.pos 0 = i.here := by simp [pointScopeBy, info, leavePhase]
  have three : pointScopeBy posInfo f pt.pos 3 = i.header := by simp [pointScopeBy, info, leavePhase]
  have within : ∀ b ∈ i.here, b ∈ i.header := by
    rw [here, header]
    intro b hb
    have none_ : bindsAfter t = [] := by simp [bindsAfter, kind]
    have outer : b ∈ rootsBefore f pt.pos := by simpa [scopeOfPoint, stands, none_] using hb
    simp [scopeOfPoint, outer]
  simpa [leavingRootsBy, info, zero, three, value, give, leavePhase] using within

/-- The machine waits for a separate row to release the caller's
bindings. Even when a result is discarded, the row that discards it
still runs inside the scope of the call. -/
theorem StatementDelivery.inside (stands : stmtAt f.body pt.pos = some t)
    (h : StatementDelivery prm src f pt t act dests resume ed c) :
    leavingRootsBy posInfo f pt.pos 0 resume.pos resume.phase [] = [] := by
  obtain ⟨s, _, _, l, rowed, landed, _, next, _⟩ := h
  rcases landed with ⟨plain, landed⟩ | ⟨guard, rfl⟩
  rotate_left
  · cases next
    have kind : t.stmt.prod = "atomic_stmt" := by
      rcases rowed with ⟨first, _⟩ | ⟨second, _⟩ | ⟨_, kind, _⟩
      · exact absurd (guard.symm.trans first) (by decide)
      · exact absurd (guard.symm.trans second) (by decide)
      · exact kind
    exact guard_untested stands kind
  have same : s.prod = t.stmt.prod := by
    rcases rowed with ⟨_, _, rfl⟩ | ⟨_, _, moved, rfl⟩ | ⟨guard, _⟩
    · rfl
    · exact partMove_prod moved
    · exact absurd guard plain
  have one : leavingRootsBy posInfo f pt.pos 0 pt.pos 1 [] = [] := by
    simp [leavingRootsBy]
  have onward_ (q : Option Arrival)
      (at_ : (q.map (stmtContinuation posInfo f pt.pos)).map (pointOf f.name) = some resume) :
      leavingRootsBy posInfo f pt.pos 0 resume.pos resume.phase [] = [] := by
    obtain ⟨u, some_, rfl⟩ := Option.map_eq_some_iff.mp at_
    obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp some_
    unfold stmtContinuation
    split
    · rename_i empty
      exact List.isEmpty_iff.mp empty
    · exact one
  cases landed with
  | tuple | bound | updated | alone => exact onward_ (followingWith f.body pt.pos) next
  | @given pos _ _ _ => exact onward_ (followingWith f.body pos) next
  | packed | value | passed | tested | returned | assigned =>
    change some (pointOf f.name ((pt.pos, 1), [])) = some resume at next
    cases next
    exact one
  | discarded kind =>
    change some (pointOf f.name ((pt.pos, 15), [])) = some resume at next
    cases next
    have expr := same.symm.trans kind
    change leavingRootsBy posInfo f pt.pos 0 pt.pos 15 [] = []
    rw [SiteResume.leaving_call stands expr (.inl rfl)]
    have own : SiteResume.arriving f pt.pos 15 = rootsBefore f pt.pos := by
      obtain ⟨i, info, _, here, header⟩ := SiteResume.call_scope stands expr
      change pointScopeBy posInfo f pt.pos 15 = _
      simp [pointScopeBy, info, header, leavePhase]
    rw [own]
    exact List.filter_eq_nil_iff.mpr fun b hb => by simpa using hb
  | released kind =>
    obtain ⟨u, some_, rfl⟩ := Option.map_eq_some_iff.mp next
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp some_
    have expr := same.symm.trans kind
    change leavingRootsBy posInfo f pt.pos 0 pt.pos 3 [] = []
    rw [SiteResume.leaving_call stands expr (.inl rfl)]
    have own : SiteResume.arriving f pt.pos 3 = rootsBefore f pt.pos :=
      SiteResume.point_scope stands expr (.inr (.inr rfl))
    rw [own]
    exact List.filter_eq_nil_iff.mpr fun b hb => by simpa using hb

/-- A list stage stays at the return statement. The high phase numbers
also index arm exits on other statements, but a return has no arms. -/
theorem ListLanding.inside {xs : List Tree} {i : Nat} {second : Bool}
    (stands : stmtAt f.body pt.pos = some t) (derived : RootTypes.Derived t.stmt)
    (stage : listStage? prm src f.name t.stmt pt.phase = some (xs, i, second))
    (land : ListLanding f pt xs i ed c) :
    leavingRootsBy posInfo f pt.pos pt.phase ed.dst.pos ed.dst.phase [] = [] := by
  have kind := (stage_facts stage).1
  have bare := RootTypes.stmt_same (show t.stmt.prod ≠ "stmt" by rw [kind]; decide)
  have arms : armsOf t.stmt = [] := by
    have none : t.stmt.kids.filter (·.prod == "arm") = [] := by
      refine List.filter_eq_nil_iff.mpr fun a mem arm => ?_
      rcases KnownReferents.arm_parent derived mem (eq_of_beq arm) with h | h <;> simp [kind] at h
    simp [armsOf, bare, valueForm?, kind, none]
  have scope : ∀ ph, ph = 0 ∨ ph = 17 ∨ 20 ≤ ph →
      pointScopeBy posInfo f pt.pos ph = rootsBefore f pt.pos := by
    intro ph range
    rcases range with rfl | rfl | high
    · simp [pointScopeBy, leavePhase, posInfo, stands, scopeOfPoint, bindsAfter, kind]
    · simp [pointScopeBy, leavePhase, posInfo, stands, scopeOfPoint, bindsAfter, kind]
    · simp [pointScopeBy, leavePhase, high, posInfo, stands, kind, boundIn, bindsIn, bare, arms,
        valueForm?, scopeOfPoint, bindsAfter]
  have start := scope pt.phase ((RootTypes.stage_return stage).2.1.imp_right Or.inr)
  have finish := scope (afterListed xs.length i) (by unfold afterListed; split <;> omega)
  have nz : afterListed xs.length i ≠ 0 := by unfold afterListed; split <;> omega
  have twelve : afterListed xs.length i ≠ 12 := by unfold afterListed; split <;> omega
  have one : afterListed xs.length i ≠ 1 := by unfold afterListed; split <;> omega
  have notTwelve : pt.phase ≠ 12 := by have := (RootTypes.stage_return stage).2.1; omega
  rw [land.destination]
  simp [leavingRootsBy, start, finish, posInfo, stands, valueForm?, kind, nz, twelve, one, notTwelve]

/-- No block ends on this edge. Only the names holding moved operands
leave, and all of those leaves are taken at the continuation itself. -/
theorem ListLanding.after {xs : List Tree} {i : Nat} {second : Bool}
    (stands : stmtAt f.body pt.pos = some t) (derived : RootTypes.Derived t.stmt)
    (stage : listStage? prm src f.name t.stmt pt.phase = some (xs, i, second))
    (land : ListLanding f pt xs i ed c) :
    (walkLeaves ed c.after).1 = [] ∧ (walkLeaves ed c.after).2 = c.after ∧
      ∀ a ∈ c.after, ∃ x m name, xs[i]? = some x ∧
        partMove? (scopeAt f pt.pos) (.node "return_stmt" [x]) = some m ∧
        name ∈ m.names pt.pos ∧ a = .leave name.2 := by
  obtain ⟨held, parts, after⟩ := land.leaves
  rw [land.inside stands derived stage, List.map_nil, List.append_nil] at after
  let test : Act σ → Bool := fun
    | .leave _ => !ed.passed.isEmpty
    | _ => false
  have no : test = fun _ => false := by
    funext a
    cases a <;> simp [test, land.passed]
  refine ⟨?_, ?_, ?_⟩
  · change (c.after.partition test).1 = []
    simp [no, List.partition_eq_filter_filter]
  · change (c.after.partition test).2 = c.after
    simp [no, List.partition_eq_filter_filter]
  · intro a mem
    rw [after] at mem
    obtain ⟨name, here, rfl⟩ := List.mem_map.mp mem
    rcases parts with rfl | ⟨x, m, at_, moved, rfl⟩
    · cases here
    · exact ⟨x, m, name, at_, moved, here, rfl⟩

theorem Delivered.properties (h : Delivered prm sp src f pt t act dests ctl resume ed c) :
    ArgumentActs ed.acts ∧ ed.exit = none ∧ (t.stmt.prod = "atomic_stmt" → pt.phase = 0 → False) := by
  rcases h.2 with ⟨_, _, _, _, rowed, took, _, _, result⟩ | ⟨_, _, _, stage, _, _, list, _⟩
  · refine ⟨result.arguments, result.continues, fun atomic zero => ?_⟩
    rcases rowed with ⟨_, _, rfl⟩ | ⟨second, _⟩ | ⟨second, _⟩
    · rcases took with ⟨_, took⟩ | ⟨guard, _⟩
      · exact took.not_atomic atomic
      · exact absurd (zero.symm.trans guard) (by decide)
    · rw [zero] at second
      cases second
    · rw [zero] at second
      cases second
  · refine ⟨list.arguments, list.continues, fun atomic _ => ?_⟩
    rw [(stage_facts stage).1] at atomic
    exact (by decide : "return_stmt" ≠ "atomic_stmt") atomic

/-- The continuation of a body or host call comes from a live
edge of the caller. An exit's in-place call cannot supply this row. -/
theorem delivery_edge (returns : Resumes ctl dests resume) {R : Reader} {program : SourceProgram} (accepts : R.Accepts program)
    (reads : R.Reads program) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {sid : StrandId} {g : Frame SourcePt} {strand : Strand SourcePt}
    {st : State (R.setting program)} {inputs : SValuation → Prop}
    (here : Here R program m prior sid g strand f t st inputs)
    (ran : execRow strand.reach (Code.rowAt (R.code program) g.point g.act) m.store [] =
      .ok v es ctl)
    (passes : PassesCall (R.symbolic program) (SPt.of g.point)) :
    (R.symbolic program).opens (PointReading.statement g.point) = [] ∧
    ∃ edge ∈ liveEdges (R.params program) (R.stateParams program) (R.source program) f,
      edge.src = g.point ∧ ∃ call, edge.call = some call ∧
        Delivered (R.params program) (R.stateParams program) (R.source program) f g.point t g.act dests ctl resume edge call ∧
        SymCode.into (R.symbolic program) edge.callPoint =
          .continuation (SPt.of g.point) edge.acts call.info (walkLeaves edge call.after).2 := by
  obtain ⟨_, _, _, _, into⟩ := passes
  obtain ⟨fn, mem, edge, listed, from_, _, call, called, _⟩ := InPlaceCalls.continuation_edge reads into
  obtain ⟨at_, named, plain⟩ := edge_from listed
  have source : edge.src = g.point := of_inj plain here.caller (congrArg SPt.fn from_).symm from_.symm
  rw [source] at at_ named
  have same := same_of_nodup_map reads.functionKeys fn mem f here.mem (named.symm.trans here.named)
  subst fn
  rcases here.row ran (fun _ eq => by cases returns <;> cases eq) with row | ⟨_, _, eq⟩
  · rw [row] at ran
    have landed := source_lands returns here.fn_ here.named here.caller here.stands
      (RootTypes.stmt_derived reads here.mem here.stands) ran at_ called
    obtain ⟨_, continues, plain⟩ := landed.properties
    have live := (edge_live accepts reads here.caller here.state here.fn_ at_ continues).2.2
    refine ⟨?_, edge, live, source, call, called, landed, ?_⟩
    · rw [(SourcePt.reading_plain here.caller).2.1]
      apply Opening.opens_away reads here.mem here.named
      intro atomic zero
      simp only [prodAt, here.stands, Option.map_some, Option.some.injEq] at atomic
      exact plain atomic zero
    · have route := (call_route accepts reads here.mem live called).1
      rw [source] at route
      exact route
  · cases returns <;> cases eq

end Kernel.DescribeProof.CallLanding

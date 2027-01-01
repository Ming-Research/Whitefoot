module

public import Whitefoot.ConcurrencyProof.WaitCalls
public import Whitefoot.DescribeProof.EntryCalls
public import Whitefoot.RowReasons.Sites
public import Whitefoot.SourceSitesFollow

/-! # Waiting at a call, after the row has selected its expression

A part move may replace operands before a call. The occurrence in the
original statement still has the same marker, resolution and instance. -/

@[expose] public section


namespace Kernel.WaitCalls

open DescribeProof

variable {prm : RowParams} {src : Source} {f : SourceFn} {pos : SPos} {s e : Tree}

/-- The call in an expression selected by the row occurs in the statement. -/
def Occurs (s e : Tree) : Prop :=
  ∀ {ck}, e.kids = [.node "call" ck] →
    ∃ ck0, Tree.node "call" ck0 ∈ s.stmt.own ∧ SourceStarts.SameCall ck ck0

private theorem resolved {a b : List Tree} (h : SourceStarts.SameCall a b) :
    resolveCall prm src (.node "call" a) = resolveCall prm src (.node "call" b) := by
  simp only [resolveCall, Tree.kids, h.2]

theorem host_reason {fn : HostFn} {ends : Bool} (calls : CallsDeclareWaits prm src = true)
    (hf : f ∈ src.fns) (at' : stmtAt f.body pos = some s) (own : Occurs s e)
    (host : HostRow prm src f.name e fn true ends) : Reason prm src f pos := by
  obtain ⟨t, _, writes, found, kind, normal⟩ := host
  obtain ⟨ck, n, kids, _, callee, inst⟩ := instance_shape found
  obtain ⟨ck0, mem, same⟩ := own kids
  have target : instanceAt prm f.name (.node "call" ck0) = some t := (same.target (prm := prm) (caller := f.name)).symm.trans inst
  have external_ : resolveCall prm src (.node "call" ck0) = .external n := (resolved (prm := prm) (src := src) same).symm.trans callee
  have wait : t.waits = true := by
    cases ends with
    | false => exact normal rfl
    | true =>
      have declared := (checked calls hf at' mem rfl).2
      simpa [endsDeclared, external_, target, kind] using declared
  exact ⟨s, at', .inr ⟨_, mem, rfl, by simp [callWaits, external_, target, wait]⟩⟩

/-- A call enters at the first point of a function or definition. -/
theorem entry_plain {caller : String} {entry : SourcePt} {marked : Bool} (texts : ReaderTexts prm src)
    {args : List (String × Held)} (enters : Enters prm src caller marked e entry args) :
    entry.caller = none ∧ entry.phase = 0 := by
  obtain ⟨_, _, _, ⟨_, g, _, _, rfl⟩ | ⟨_, t, _, inst, kind, _⟩⟩ := enters
  · obtain ⟨_, phase, plain, _⟩ :=
      OwedRows.entry_shape (g := g) (e := (entryWith g).1) (ps := (entryWith g).2) rfl
    exact ⟨plain, phase⟩
  · obtain ⟨tok, _, there⟩ := Option.bind_eq_some_iff.1 inst
    obtain ⟨plain, phase, _⟩ := texts.supplied _ tok.start t entry there kind
    exact ⟨plain, phase⟩

/-- A start waits at once. An ordinary call carries the callee's declaration
back to this statement. Supplied entries are outside the source. -/
theorem entry_reason {entry : SourcePt} {marked : Bool} (texts : ReaderTexts prm src)
    (at' : stmtAt f.body pos = some s) (own : Occurs s e)
    {args : List (String × Held)} (enters : Enters prm src f.name marked e entry args) :
    entry.caller = none ∧ entry.phase = 0 ∧
      (marked = true ∨ (src.fn? entry.fn).any (·.waits) = true → Reason prm src f pos) := by
  obtain ⟨ck, kids, ⟨mark, _⟩, target⟩ := enters
  obtain ⟨ck0, mem, same⟩ := own kids
  have spawn : hasLeaf ck0 "spawn" = marked := same.1.symm.trans mark
  have started : marked = true → Reason prm src f pos := fun h =>
    ⟨s, at', .inr ⟨_, mem, rfl, by simp [callWaits, Tree.kids, spawn, h]⟩⟩
  rcases target with ⟨n, g, callee, found, rfl⟩ | ⟨_, t, _, inst, kind, _⟩
  · obtain ⟨name, phase, caller, _⟩ := OwedRows.entry_shape (g := g) (e := (entryWith g).1) (ps := (entryWith g).2) rfl
    refine ⟨caller, phase, ?_⟩
    rintro (h | wait)
    · exact started h
    · change (src.fn? (entryWith g).1.fn).any (·.waits) = true at wait
      rw [name, OwedRows.fn_self found] at wait
      have external_ : resolveCall prm src (.node "call" ck0) = .function n := (resolved (prm := prm) (src := src) same).symm.trans callee
      exact ⟨s, at', .inr ⟨_, mem, rfl, by
        unfold callWaits
        simp only [external_, found]
        exact Bool.or_eq_true_iff.mpr (.inr wait)⟩⟩
  · obtain ⟨tok, _, there⟩ := Option.bind_eq_some_iff.1 inst
    obtain ⟨caller, phase, absent⟩ := texts.supplied _ tok.start t entry there kind
    refine ⟨caller, phase, ?_⟩
    rintro (h | wait)
    · exact started h
    · simp [absent] at wait

/-- Even the detour through atomic completion cannot put an ordinary
binding at the whole-activation join. -/
theorem no_ordinary_join {ph : Nat} (fits : OwedJoins.Fits f.body pos ph)
    (at' : stmtAt f.body pos = some s) (binding : s.stmt.prod = "let_stmt")
    (plain : hasNode s.stmt.kids "propagate_let_rhs" = false) : ph ≠ 14 := by
  intro h
  have origin := (fits.whole h).2 s at'
  simp [OwedJoins.ReturnsAt, binding, plain] at origin

theorem no_member_return {c : SiteCode} {w : MemberAt} (stay : MembersStayInRegion c)
    (hw : c.hasMember w = true) (fn : c.base.source.fn? w.fn = some f)
    (inside : w.region <+: pos) (at' : stmtAt f.body pos = some s) : ¬ OwedJoins.ReturnsAt s := by
  obtain ⟨site, hs, name, m, hm, region⟩ := SiteCode.member_region hw
  have quiet := stay site hs f (by rw [name]; exact fn) m hm
  have here : pos ∈ m.positions f :=
    List.mem_filter.mpr ⟨mem_bodyPositions at', List.isPrefixOf_iff_prefix.mpr (by rw [region]; exact inside)⟩
  have node : ∀ n ∈ s.stmt.own, (pos,n) ∈ m.statementNodes f := by
    intro n mem
    unfold SoloMember.statementNodes
    refine List.mem_flatMap.mpr ⟨pos, here, ?_⟩
    rw [at']
    exact List.mem_map.mpr ⟨_, mem, rfl⟩
  intro origin
  suffices m.leaves f = true by simp [quiet] at this
  unfold SoloMember.leaves
  apply List.any_eq_true.mpr
  rcases origin with kind | ⟨_, rhs⟩
  · exact ⟨_, node _ (SourceStarts.own_self s.stmt), by simp [kind]⟩
  · obtain ⟨n, mem, kind⟩ := List.any_eq_true.mp rhs
    have kind : n.prod = "propagate_let_rhs" := by simpa using kind
    have own := ((SourceStarts.Below.refl s.stmt).kid mem (by simp [kind])
      (.inr (by simp [kind]))).own (by decide)
    exact ⟨_, node _ own, by simp [kind]⟩

end Kernel.WaitCalls

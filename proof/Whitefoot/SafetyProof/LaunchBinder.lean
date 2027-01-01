module

public import Whitefoot.DescribeProof.BlockBindings
public import Whitefoot.DescribeProof.Formed.Arrivals
public import Whitefoot.DescribeProof.RootTypes.Backed
public import Whitefoot.DescribeProof.RootTypes.Roots
public import Whitefoot.SourceCopies

/-! # A counted loop's binder is apart from what its members inherit

A member of a counted loop is given the binder's value together with the
names of its surroundings and the references its starter read. The binder
is declared in the loop's block. No name in scope at the loop is declared
there, and the private names of the surroundings have a start of their own. -/

@[expose] public section


namespace Kernel.MemberEntry
open DescribeProof

/-- A private name of a member that spells a binding has a binding of the
same position after its reserved start. -/
private theorem argumentName {x key : String} {q : SPos} (eq : "%arg." ++ x = binderName key q) :
    ∃ y, x = binderName y q ∧ key = "%arg." ++ y := by
  have chars := congrArg String.toList eq
  rw [String.toList_append, RootTypes.binder_chars] at chars
  have plain : '@' ∉ "%arg.".toList := by decide +kernel
  have finish : ∀ y : List Char, x.toList = y ++ '@' :: (toString q).toList →
      key.toList = "%arg.".toList ++ y → ∃ y, x = binderName y q ∧ key = "%arg." ++ y := by
    intro y left right
    refine ⟨String.ofList y, String.toList_injective ?_, String.toList_injective ?_⟩
    · rw [RootTypes.binder_chars, String.toList_ofList, left]
    · rw [String.toList_append, right]
      exact congrArg ("%arg.".toList ++ ·) String.toList_ofList.symm
  rcases List.append_eq_append_iff.mp chars with ⟨y, right, left⟩ | ⟨y, left, right⟩
  · exact finish y left right
  · cases y with
    | nil => exact finish [] right.symm (by rw [left, List.append_nil, List.append_nil])
    | cons c y =>
      have same := (List.cons.inj right).1
      exact absurd (by rw [left, same]; exact List.mem_append_right _ List.mem_cons_self) plain

private theorem loopNames {s : Tree} (loop : s.stmt.prod = "for_stmt") {y : String} (mem : y ∈ bindsIn s 0) :
    (bindsIn s.stmt 0).headD "" = y := by
  have same : bindsIn s.stmt 0 = bindsIn s 0 := by
    unfold bindsIn
    rw [RootTypes.stmt_same (s := s.stmt) (by rw [loop]; decide)]
  have one : ∃ o : Option String, bindsIn s 0 = o.toList := by
    unfold bindsIn
    dsimp only
    rw [ite_eq_left (by rw [loop]; rfl)]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨none, rfl⟩
  obtain ⟨o, one⟩ := one
  rw [one] at mem
  have is : o = some y := Option.mem_toList.mp mem
  rw [same, one, is]
  rfl

private theorem usedInScope {f : SourceFn} {q : SPos} {n : String} (mem : n ∈ usedRefs f [q]) :
    n ∈ (scopeAt f q).map Prod.snd := by
  unfold usedRefs at mem
  dsimp only at mem
  obtain ⟨t, _, e⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp (List.mem_filter.mp mem).1)
  try dsimp only at e
  split at e
  · exact List.mem_map.mpr ⟨_, StateProof.mem_of_lookup _ e, rfl⟩
  · cases e

/-- The binder is no copy of the machine's. No name the member inherits
and no reference read for it is the binder. -/
theorem binderSeparate {σ : StateSetting} {prm : RowParams} {src : Source} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} (reads : StateReading src prm sp bound) (names : ReaderNames prm src)
    {caller : String} {fn : SourceFn} (found : src.fn? caller = some fn) {q : SPos} {pi : PosInfo}
    (info : posInfo fn q = some pi) (loop : pi.stmt.prod = "for_stmt") (inside : Option MemberAt) (act : ActId)
    {refs : List (String × Held)} (listed : refs.map Prod.fst ⊆ usedRefs fn [q]) :
    (loopBinder pi.stmt q).startsWith copyPrefix = false ∧
      loopBinder pi.stmt q ∉
        ((loopMember caller fn inside act q pi (refs.map (·.1))).inputs ++ refs).map Prod.fst := by
  have plain : PlainName (loopBinder pi.stmt q) :=
    binder_plain (SourceNames.binder (SourceNames.posInfo_plain (SourceNames.fnOf names.source found) info).stmt 0).plain _
  refine ⟨plain, ?_⟩
  have hf : fn ∈ src.fns := List.mem_of_find?_eq_some found
  unfold posInfo at info
  obtain ⟨s, here, rfl⟩ := Option.map_eq_some_iff.mp info
  change s.stmt.prod = "for_stmt" at loop
  have odd := Formed.stmtAt_length _ _ _ here
  have ne : q ++ [0] ≠ [] := by simp
  have even : (q ++ [0]).length % 2 = 0 := by
    rw [List.length_append, List.length_singleton]
    omega
  have local_ : ∀ y, binderName y (q ++ [0]) ∉ fn.params :=
    fun y h => RootTypes.param_binder reads hf h y _ rfl
  have above : ¬ (q ++ [0]) <+: q := by
    intro h
    have le := h.length_le
    rw [List.length_append, List.length_singleton] at le
    omega
  intro mem
  rw [List.map_append] at mem
  rcases List.mem_append.mp mem with given | read
  · obtain ⟨a, inherited, eq⟩ := List.mem_map.mp given
    obtain ⟨b, outer, rfl⟩ := List.mem_map.mp inherited
    obtain ⟨n, kept, rfl⟩ := List.mem_map.mp outer
    have visible : n ∈ scopeOfPoint fn q 2 := (List.mem_filter.mp kept).1
    obtain ⟨y, rfl, key⟩ := argumentName (x := n) (key := (bindsIn s.stmt 0).headD "") (q := q ++ [0]) eq
    unfold scopeOfPoint at visible
    rw [here] at visible
    dsimp only at visible
    rw [ite_eq_left (by rw [loop]; rfl)] at visible
    rcases List.mem_append.mp visible with own | before
    · rcases List.mem_append.mp own with bound | capture
      · obtain ⟨e, declared, same⟩ := List.mem_map.mp bound
        obtain ⟨z, binds, rfl⟩ := List.mem_map.mp declared
        have same : z = y := RootTypes.binder_name same
        subst z
        have again := loopNames loop (List.mem_reverse.mp binds)
        rw [key] at again
        have len := congrArg (fun x => x.toList.length) again
        simp only [String.toList_append, List.length_append] at len
        have some_ : 0 < "%arg.".toList.length := by decide +kernel
        omega
      · have elsewhere : ∀ z, binderName y (q ++ [0]) ≠ binderName z q := by
          intro z same
          have len := congrArg List.length (RootTypes.binder_position same)
          rw [List.length_append, List.length_singleton] at len
          omega
        rcases List.mem_cons.mp capture with same | same
        · exact elsewhere _ same
        · exact elsewhere _ (List.mem_singleton.mp same)
    · exact above (BlockBindings.before_under ne even (local_ y) before)
  · exact above (BlockBindings.scope_under ne even (local_ _) (usedInScope (listed read)))

#print axioms binderSeparate
end Kernel.MemberEntry

module

public import Whitefoot.DescribeProof.MemberRunScope
public import Whitefoot.SyntaxProof.RenderLex

/-!
# Private launch arguments cannot supply an unbound source variable

A token starting with the bytes of "%arg." would end at the dot. A
binding key adds an @ after its token, so it cannot make up the missing
part of that prefix. This also covers a declaration with no old value.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

open RootTypes

private theorem beforeMark {xs ys zs tail : List Char} (free : '@' ∉ xs)
    (eq : xs ++ ys = zs ++ '@' :: tail) : ∃ rest, zs = xs ++ rest := by
  induction xs generalizing zs with
  | nil => exact ⟨zs, rfl⟩
  | cons x xs ih =>
    cases zs with
    | nil =>
      have head : x = '@' := (List.cons.inj eq).1
      exact False.elim (free (by rw [head]; exact List.mem_cons_self))
    | cons z zs =>
      obtain ⟨head, more⟩ := List.cons.inj eq
      obtain ⟨rest, same⟩ := ih (fun h => free (List.mem_cons_of_mem _ h)) more
      exact ⟨rest, by simp only [head, same, List.cons_append]⟩

/-- A word of the source with a mark after it does not start as an argument's name. -/
private theorem wordApart {t : Tok} (readable : t.readable = true) (zs tail : List Char) :
    "%arg.".toList ++ zs ≠ t.text.toList ++ '@' :: tail := by
  intro eq
  have shaped : t.shaped = true := by
    refine ReadTrees.readable_shaped readable fun given => ?_
    cases chars : t.text.toList with
    | nil => rw [chars] at given; cases given
    | cons c cs =>
      rw [chars] at given eq
      cases given
      have head := congrArg List.head? eq
      change some '%' = some '@' at head
      cases head
  obtain ⟨rest, starts⟩ := beforeMark (xs := "%arg.".toList) (by decide) eq
  have bytes : bytesOf t.text = 37 :: 97 :: 114 :: 103 :: 46 :: rest.map Char.toNat := by
    unfold bytesOf
    rw [starts, List.map_append]
    rfl
  have form := RenderLex.form_before t shaped [] rfl 0
  rw [List.append_nil, bytes] at form
  change Formed.token .oper 4 = Formed.token t.shape
    (37 :: 97 :: 114 :: 103 :: 46 :: rest.map Char.toNat).length at form
  have size := (Formed.token.inj form).2
  simp only [List.length_cons] at size
  omega

theorem tokenKey {t : Tok} (readable : t.readable = true) (q : SPos) (z : String) :
    "%arg." ++ z ≠ binderName t.text q := by
  intro same
  have eq := congrArg String.toList same
  rw [String.toList_append, binder_chars] at eq
  exact wordApart readable _ _ eq

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {fn : SourceFn} {n : String}

theorem bindingNotInput (reads : StateReading src prm sp bound) (hf : fn ∈ src.fns)
    (root : n ∈ bindingRoots fn) : ∀ z, "%arg." ++ z ≠ n := by
  intro z
  unfold bindingRoots at root
  rcases List.mem_append.mp root with param | body
  · intro eq
    refine param_char reads hf param (c := '%') (by decide) ?_
    rw [← eq, String.toList_append]
    exact List.mem_append_left _ (by decide)
  obtain ⟨q, _, mem⟩ := List.mem_flatMap.mp body
  split at mem
  · rename_i s found
    have key : ∀ x, Wrote s.stmt x → "%arg." ++ z ≠ binderName x q ∧
        ∀ k, "%arg." ++ z ≠ binderName x (q ++ [k]) := by
      rintro x ⟨u, below, t, ht, rfl⟩
      have readable : t.readable = true := (((stmt_derived reads hf found).below below).kid ht).self
      exact ⟨tokenKey readable q z, fun k => tokenKey readable _ z⟩
    rcases List.mem_append.mp mem with declared | captures
    · rcases List.mem_append.mp declared with after | block
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp after
        exact (key x (after_wrote x hx)).1
      · obtain ⟨k, _, h⟩ := List.mem_flatMap.mp block
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
        exact (key x (in_wrote x hx)).2 k
    · split at captures
      · simp only [countedCaptures, List.mem_cons, List.not_mem_nil, or_false] at captures
        rcases captures with rfl | rfl
        all_goals
          intro eq
          have chars := congrArg String.toList eq
          rw [String.toList_append, hiddenName, binder_chars, String.toList_append] at chars
          have head := congrArg List.head? chars
          change some '%' = some '#' at head
          cases head
      · cases captures
  · cases mem

/-- Nor does one give the key under which an atomic statement's state is read. -/
theorem stateNotInput (reads : StateReading src prm sp bound) (hf : fn ∈ src.fns) {a : SPos} {s : Tree}
    (found : stmtAt fn.body a = some s) (kind : s.stmt.prod = "atomic_stmt") {x : String} {target : Tree}
    (mem : (x, target) ∈ atomicTargets s.stmt) (z : String) :
    "%arg." ++ z ≠ referentName (binderName x (a ++ [0])) := by
  have bound : x ∈ bindsIn s 0 := by
    unfold bindsIn
    simp only [kind]
    exact List.mem_map.mpr ⟨_, mem, rfl⟩
  obtain ⟨u, below, t, ht, rfl⟩ := in_wrote x bound
  have readable : t.readable = true := (((stmt_derived reads hf found).below below).kid ht).self
  intro same
  have eq := congrArg String.toList same
  rw [String.toList_append, referentName, String.toList_append, binder_chars, List.append_assoc,
    List.cons_append] at eq
  exact wordApart readable _ _ eq

theorem stateOpened (x : String) (q : SPos) : namesOpened (referentName (binderName x q)) = true := by
  have chars : (referentName (binderName x q)).toList = (binderName x q).toList ++ ['^'] := by
    rw [referentName, String.toList_append, show "^".toList = ['^'] by decide]
  have marked : '@' ∈ (referentName (binderName x q)).toList := by
    rw [chars, binder_chars]
    exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  have last : (referentName (binderName x q)).toList.getLast? = some '^' := by
    rw [chars, List.getLast?_concat]
  unfold namesOpened
  rw [last, List.contains_iff_mem.mpr marked]
  decide

theorem InScope.unbound {m : Machine SourcePt} {g : Frame SourcePt} {p : SPos} {pi : PosInfo}
    (reads : StateReading src prm sp bound) (hf : fn ∈ src.fns) (root : n ∈ bindingRoots fn)
    (missing : m.store.root? (.binding (homeIn g.point.inside g.act n) n) = none) :
    InScope m g fn p pi (reaching g.point.inside g.act) n := by
  refine .inl ⟨rfl, .inr (.inr ⟨bindingNotInput reads hf root, missing⟩), ?_⟩
  intro v get
  cases missing.symm.trans get

#print axioms bindingNotInput
#print axioms InScope.unbound

end Kernel.DescribeProof.MemberStacks

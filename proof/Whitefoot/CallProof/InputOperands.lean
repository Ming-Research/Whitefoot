module

public import Whitefoot.CallProof.WrapperLaunch
public import Whitefoot.CallProof.HandBackCaptures
public import Whitefoot.ReadTreesProof
public import Whitefoot.StateReading

/-! # The operand of an access at a binding the launch named

A member reaches a binding of its starter, or of an activation around it,
through the input that carries the binding's name. The bare name at the
launch selects the whole binding, so it covers every access at that root.
The launch also passes the references its members use, under the variables'
own names. No token of a source has the form of an input's name, so those
never replace an input [FORM-3].
-/

@[expose] public section


namespace Kernel.CallProof.InputOperands

open ReadyArrivalsProof

/-! ## Names that are no input's -/

/-- A name that does not start as the inputs of a member do. -/
def Unplaced (x : String) : Prop := ¬ "%arg.".toList <+: x.toList

private theorem mark : "%arg.".toList = ['%', 'a', 'r', 'g', '.'] := by decide +kernel

instance : BinderClosed Unplaced where
  binder := by
    intro x h pos p
    have parts : (binderName x pos).toList = (x.toList ++ ['@']) ++ (toString pos).toList := by
      rw [binderName, String.toList_append, String.toList_append, show "@".toList = ['@'] by decide +kernel]
    rw [parts] at p
    have no : '@' ∉ "%arg.".toList := by decide +kernel
    rcases List.prefix_or_prefix_of_prefix p (List.prefix_append (x.toList ++ ['@']) _) with a | a
    · rcases List.prefix_concat_iff.mp a with b | b
      · exact no (by rw [b]; simp)
      · exact h b
    · exact no (a.subset (by simp))

theorem Unplaced.apart {x : String} (h : Unplaced x) (name : String) : x ≠ "%arg." ++ name := by
  intro eq
  refine h ?_
  rw [eq, String.toList_append]
  exact List.prefix_append _ _

private theorem token_first {fuel pos n b : Nat} {bs : Bytes} {shape : Shape}
    (here : formAt pos (b :: bs) = .token shape n) :
    (∃ e, formTokens (fuel + 1) pos (b :: bs) = .error e) ∨
      ∃ t ts, formTokens (fuel + 1) pos (b :: bs) = .ok (t :: ts) ∧
        formTokens fuel (pos + n) ((b :: bs).drop n) = .ok ts := by
  have step : formTokens (fuel + 1) pos (b :: bs) =
      (match formTokens fuel (pos + n) ((b :: bs).drop n) with
      | .ok ts => .ok ({ shape, text := asciiText ((b :: bs).take n), start := pos, stop := pos + n } :: ts)
      | .error e => .error e) := by
    rw [formTokens, here] <;> first | rfl | simp
  cases rest : formTokens fuel (pos + n) ((b :: bs).drop n) with
  | error e => exact .inl ⟨e, by simp only [step, rest]⟩
  | ok ts =>
    exact .inr ⟨{ shape, text := asciiText ((b :: bs).take n), start := pos, stop := pos + n }, ts,
      by simp only [step, rest], rfl⟩

private theorem dot_token (pos : Nat) (bs : Bytes) : ∃ n, formAt pos (46 :: bs) = .token .punct n := by
  have one : singlePunct.contains (asciiText [46]) = true := by decide +kernel
  cases two : compoundPunct.contains (asciiText ((46 :: bs).take 2)) with
  | true => exact ⟨2, by simp only [formAt, two]; rfl⟩
  | false => exact ⟨1, by simp only [formAt, two, one]; rfl⟩

/-- `%arg` and the dot after it are two tokens. -/
theorem shaped_unplaced {t : Tok} (h : t.shaped = true) : Unplaced t.text := by
  rintro ⟨cs, chars⟩
  have bytes : bytesOf t.text = 37 :: 97 :: 114 :: 103 :: 46 :: cs.map Char.toNat := by
    unfold bytesOf
    rw [← chars, mark]
    rfl
  unfold Tok.shaped at h
  rw [bytes] at h
  split at h
  · rename_i u formed
    generalize cs.map Char.toNat = rest at formed
    have first : formAt 0 (37 :: 97 :: 114 :: 103 :: 46 :: rest) = .token .oper 4 := rfl
    unfold formSegment at formed
    rcases token_first (fuel := (37 :: 97 :: 114 :: 103 :: 46 :: rest).length) first with
      ⟨e, bad⟩ | ⟨_, ts, eq, later⟩
    · rw [bad] at formed
      cases formed
    rw [eq] at formed
    obtain rfl := (List.cons.inj (Except.ok.inj formed)).2
    have later : formTokens ((97 :: 114 :: 103 :: 46 :: rest).length + 1) 4 (46 :: rest) = .ok [] := later
    obtain ⟨n, dot⟩ := dot_token 4 rest
    rcases token_first (fuel := (97 :: 114 :: 103 :: 46 :: rest).length) dot with ⟨e, bad⟩ | ⟨_, _, eq, _⟩
    · rw [bad] at later
      cases later
    · rw [eq] at later
      cases later
  · cases h

/-- A source read truly has no token that starts as an input's name. -/
theorem reads_unplaced {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} (reads : StateReading src prm sp bound) {f : SourceFn} (hf : f ∈ src.fns) :
    FnNamesOf Unplaced f := by
  obtain ⟨d, hd, _, rfl⟩ := reads.functions f hf
  refine SourceNames.readFn_names fun x hx => ?_
  rcases Bool.or_eq_true_iff.1 ((reads.derived d hd).tokens x hx) with h | h
  · exact shaped_unplaced h
  · rintro ⟨cs, chars⟩
    have head := ReadTrees.given_head h
    rw [← chars, mark] at head
    have head : some '%' = some '@' := head
    exact absurd (Option.some.inj head) (by decide)

private theorem used_unplaced {f : SourceFn} (own : FnNamesOf Unplaced f) {ps : List SPos} :
    ∀ n ∈ usedRefs f ps, Unplaced n := by
  intro n mem
  cases ps with
  | nil => cases mem
  | cons p ps =>
    have mem := List.mem_eraseDups.1 (List.mem_filter.1 mem).1
    obtain ⟨t, _, found⟩ := List.mem_filterMap.1 mem
    split at found
    · exact (SourceNames.scopeAt own p).lookup found
    · cases found

variable {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p t j : Nat} {z y : StrandId} {st : Strand SourcePt} {g : Frame SourcePt}
  {entries : Launch.Entries SourcePt} {cells : List Cell} {next : SourcePt}
  {i : Nat} {entry : SourcePt × Launch.Args} {ty : SourceTyping} {name : String} {d : ActId}

/-- The references a point saves have no input's name. -/
theorem saved_apart (inputs : CalleeRows.Inputs c ty) (run : RunTo c env ms t)
    (active : RunningFrame c env (ms t) z st g)
    (names : ∀ f ∈ c.code.base.source.fns, FnNamesOf Unplaced f) :
    ∀ arg ∈ g.point.refs, ∀ name, arg.1 ≠ "%arg." ++ name := by
  intro arg mem name
  obtain ⟨⟨f, own, ps, used⟩, _⟩ := HandBackCaptures.captured inputs run active arg.1 arg.2 mem
  exact (used_unplaced (names f own) arg.1 used).apart name

#print axioms saved_apart

/-! ## The input and its home -/

/-- The entry of a launch has the input `name`, of the binding at home `d`: a
call the starter's own, another member one of its outer names. -/
def Supplied (g : Frame SourcePt) (entry : SourcePt × Launch.Args) (name : String) (d : ActId) : Prop :=
  (entry.1.caller = some (.call g.act) ∧ d = g.act ∧
    ("%arg." ++ name, Held.ref (Place.binding d name)) ∈ entry.2) ∨
  ∃ w, entry.1.caller = some (.member w) ∧ (name, d) ∈ w.outer

/-- The role of a supplied name and what the member's binding for it holds
come from the row that launched the member. -/
theorem input (at_ : WrapperInput.InstalledAt c env ms p j st g entries cells next y i)
    (index : entries[i]? = some entry) (given : Supplied g entry name d)
    (fresh : ∀ arg ∈ g.point.refs, arg.1 ≠ "%arg." ++ name) :
    ∃ names, InputRole entry.1 g (y, 0) d name names ∧
      (bindArgs {} (y, 0) entry.2).root? (.binding (y, 0) ("%arg." ++ name)) =
        some (.ref (Place.binding d name)) ∧
      names (.binding g.act name) = .binding d name := by
  rcases given with ⟨called, rfl, listed⟩ | ⟨w, role, outer⟩
  · obtain ⟨s, found, kind⟩ := HandBackHomes.entryRole at_.1 index
    have form : s.form = .run := by
      rcases kind with ⟨form, _⟩ | ⟨w, inside⟩
      · exact form
      · simp [SourcePt.inside, called] at inside
    have atCall : entry.1.callAct? = some g.act := by simp only [SourcePt.callAct?, called]
    obtain ⟨inRange, atIndex⟩ := List.getElem?_eq_some_iff.mp index
    obtain ⟨_, _, _, _, _, _, _, _, args⟩ :=
      WrapperInput.arguments (caller := g.act) at_.1 found form inRange (by rw [atIndex]; exact atCall)
    rw [atIndex] at args
    refine ⟨id, Or.inl ⟨called, rfl, rfl⟩, ?_, rfl⟩
    refine Launch.bindSuffix {} (y, 0) [] entry.2 _ _ listed ?_
    intro arg mem key
    rw [args] at mem
    rcases List.mem_append.mp mem with own | captured
    · unfold memberBindings at own
      obtain ⟨m, _, rfl⟩ := List.mem_map.mp own
      have same : m = name := (String.append_right_inj "%arg.").mp key
      rw [same]
    · exact (fresh arg captured key).elim
  · obtain ⟨_, _, _, batch⟩ := at_.batch
    have inside : entry.1.inside = some w := by simp only [SourcePt.inside, role]
    have saved := HandBackHomes.ordinaryInput at_.1 batch index inside outer fresh
    have actor : y = g.origin ++ [((ms j).counts g.origin).started + i] := at_.2.1
    dsimp only at saved
    rw [← actor] at saved
    obtain ⟨home, owner, bound, _⟩ := saved
    exact ⟨_, Or.inr ⟨w, role, outer, home.symm, owner, rfl⟩, bound, by simp [swapOwner, ← home]⟩

#print axioms input

/-- An access at the root of a binding the launch named has the bare name as
its operand, for either schedule and any role of the member. -/
theorem ofBinding {T : Type} [DecidableEq T] {r : Realization T SourcePt} {fn : String} {k : Nat}
    {raw : List RStep} {a : Access}
    (at_ : WrapperInput.InstalledAt c env ms p j st g entries cells next y i)
    (index : entries[i]? = some entry) (given : Supplied g entry name d)
    (fresh : ∀ arg ∈ g.point.refs, arg.1 ≠ "%arg." ++ name)
    (site : r.site g.point = some (fn, k))
    (resolved : (r.states fn k).resolve ⟨.binding name, raw⟩ = some (.path ⟨.binding name, []⟩))
    (root : a.place.root = .binding d name) : InputOperand r ms j g (y, 0) entry a := by
  obtain ⟨names, role, bound, mapped⟩ := input at_ index given fresh
  refine ⟨name, d, names, fn, k, raw, role, bound, site, [], .path ⟨.binding name, []⟩,
    .one (Place.binding g.act name), Place.binding d name, resolved, .inl rfl, rfl, ?_, ?_⟩
  · have moved : MemberSelections.renamed names (.one (Place.binding g.act name)) =
        .one (Place.binding d name) := by
      simp [MemberSelections.renamed, Place.renamed, Place.binding, mapped]
    rw [moved]
    cases a.writes <;> exact List.mem_singleton.mpr rfl
  · exact ov_covers_iff.mpr ⟨root, List.nil_prefix⟩

#print axioms ofBinding

end Kernel.CallProof.InputOperands

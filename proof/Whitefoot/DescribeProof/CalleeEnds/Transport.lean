module

public import Whitefoot.DescribeProof.CalleeEnds.Derived
public import Whitefoot.StateProof.FramesAlike
public import Whitefoot.ConcurrencyProof.JoinFrozen

/-!
# From a callee's return frame to the caller's (part L8, #2189)

The two frames agree on values and types. Only the parameters through
which a clause reads need agree on validity and on the two contents of
the reference. In particular the result can be placed at another root.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open FramesAlike ClauseReads ClauseRoots StateProof

variable {σ : StateSetting} {info : CallInfo σ}
  {xs ys : List (RootEntry σ.toRelSetting)} {r t : RootEntry σ.toRelSetting}
  {before after start finish : Store} {hist past : σ.History}

/-- The two frames have the same named arguments. Each argument read
through leads to the same contents at the two moments. -/
structure SameArguments (info : CallInfo σ) (xs ys : List (RootEntry σ.toRelSetting))
    (before after start finish : Store) (hist past : σ.History) : Prop where
  left : (info.contract.result :: xs.map (·.name)).Nodup
  right : (info.contract.result :: ys.map (·.name)).Nodup
  names : xs.map (·.name) = ys.map (·.name)
  agree : ∀ e ∈ xs, ∃ d ∈ ys, d.name = e.name ∧ e.held = d.held ∧ e.ty = d.ty ∧
    (ReturnReference σ info e.name → info.readsThrough e.name →
      σ.refValid hist e.root = σ.refValid past d.root ∧ HeldAgree before start e.held ∧ HeldAgree after finish e.held)

theorem SameArguments.like (args : SameArguments info xs ys before after start finish hist past)
    (first : ConstantsKept σ.toRelSetting before start) (last : ConstantsKept σ.toRelSetting after finish)
    (rn : r.name = info.contract.result) (tn : t.name = info.contract.result)
    (held : r.held = t.held) (typed : r.ty = t.ty) :
    Like (returnFrame σ xs r before after hist) (returnFrame σ ys t start finish past)
      (fun _ => True) (fun x => x ≠ info.contract.result ∧ ReturnReference σ info x ∧ info.readsThrough x) := by
  let f := returnFrame σ xs r before after hist
  let g := returnFrame σ ys t start finish past
  have left : ((r :: xs).map (·.name)).Nodup := by rw [List.map_cons, rn]; exact args.left
  have right : ((t :: ys).map (·.name)).Nodup := by rw [List.map_cons, tn]; exact args.right
  have matching : ∀ e ∈ r :: xs, ∃ d, g.lookup e.name = some d ∧ e.held = d.held ∧ e.ty = d.ty ∧
      (e.name ≠ info.contract.result → ReturnReference σ info e.name → info.readsThrough e.name → LeadsLike f g e.root d.root e.held) := by
    intro e he
    rcases List.mem_cons.1 he with rfl | mem
    · refine ⟨t, ?_, held, typed, fun ne => absurd rn ne⟩
      rw [rn, ← tn]
      exact FormsProof.lookup_named right List.mem_cons_self
    · obtain ⟨d, hd, name, same, ty, through⟩ := args.agree e mem
      refine ⟨d, ?_, same, ty, fun _ ref reads => ?_⟩
      · rw [← name]
        exact FormsProof.lookup_named right (List.mem_cons_of_mem _ hd)
      · obtain ⟨valid, old, now⟩ := through ref reads
        exact ⟨valid, old, now⟩
  refine ⟨rfl, fun x _ _ => ?_, fun x reads _ e d hf hg => ?_⟩
  · cases hf : f.lookup x with
    | some e =>
      have eq : e.name = x := by simpa using List.find?_some hf
      obtain ⟨d, hd, same, ty, _⟩ := matching e (List.mem_of_find?_eq_some hf)
      rw [eq] at hd
      exact .inl ⟨e, d, hf, hd, same, ty⟩
    | none =>
      refine .inr ⟨hf, ?_, fun constant => ?_⟩
      · change (t :: ys).find? (·.name == x) = none
        apply List.find?_eq_none.2
        intro d hd
        have mem : d.name ∈ (r :: xs).map (·.name) := by
          rw [List.map_cons, rn, args.names, ← tn, ← List.map_cons]
          exact List.mem_map_of_mem hd
        obtain ⟨e, he, eq⟩ := List.mem_map.1 mem
        rw [← eq]
        exact List.find?_eq_none.1 hf e he
      · obtain ⟨⟨ty, k⟩, hk⟩ := Option.isSome_iff_exists.1 constant
        simp only [returnFrame, JoinFrozen.get_nil]
        exact ⟨first x ty k hk, last x ty k hk⟩
  · have eq : e.name = x := by simpa using List.find?_some hf
    obtain ⟨d', hd, _, _, through⟩ := matching e (List.mem_of_find?_eq_some hf)
    rw [eq] at hd through
    cases Option.some.inj (hd.symm.trans hg)
    exact through reads.1 reads.2.1 reads.2.2

theorem read_parameter (laws : StateLaws σ)
    (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none)
    (shape : ReturnShape info) (outside : info.contract.result ∉ info.ctx.params.map (·.1))
    {s : Stated} {tag : Option String} (hs : (s, tag) ∈ info.returnClauses)
    (x : String) (through : StatedThrough x s) : x ≠ info.contract.result ∧ ReturnReference σ info x ∧ Mentions info x := by
  have ref := statedRooted_through s (return_rooted laws plain shape hs) through
  obtain ⟨ty, hp, refers⟩ := ref
  exact ⟨fun eq => outside (List.mem_map.2 ⟨_, hp, eq⟩), ⟨ty, hp, refers⟩, s, tag, hs, stated_used s through⟩

/-- Taking a count across the return changes neither the binding nor
its type. No claim about either store or the validity bits is used. -/
theorem counts_like {f g : RelFrame σ.toRelSetting} {T : String → Prop}
    (same : Like f g (fun _ => True) T) (c : Contract) (free : f.bound = []) :
    contractCount σ c f = contractCount σ c g := by
  funext x
  rcases same.entries x trivial (by rw [free]; rfl) with
    ⟨e, d, left, right, held, ty⟩ | ⟨left, right, _⟩
  · have count : f.retainedLength x = g.retainedLength x := by
      simp [RelFrame.retainedLength, left, right, held, ty, free, same.bound.symm]
    unfold contractCount
    rw [left, right, count]
    by_cases param : x ∈ c.params <;> simp [param, ty]
  · unfold contractCount
    rw [left, right]
    by_cases param : x ∈ c.params <;> simp [param]

def CountsRetained (info : CallInfo σ) (f : RelFrame σ.toRelSetting) : Prop :=
  ∀ x, Mentions info x → ¬ info.readsThrough x → ∃ n, contractCount σ info.contract f x = some n

theorem retained_of_counts {f : RelFrame σ.toRelSetting} (free : f.bound = [])
    (counts : ReturnCounts σ info f) : CountsRetained info f := by
  rintro x ⟨s, tag, hc, u, hu, rfl, sel⟩ absent
  have yes : info.capturedCount u = true := by
    cases h : info.capturedCount u with
    | true => rfl
    | false => exact False.elim (absent ⟨s, tag, hc, u, hu, rfl, sel, h⟩)
  obtain ⟨param, available⟩ := counts s tag hc u hu yes
  obtain ⟨n, value, _⟩ := available.value (by rw [free]; rfl)
  obtain ⟨_, e, ty, _, _, _, _, _, found, ref, ordinary, _⟩ := available
  refine ⟨n, ?_⟩
  unfold contractCount
  rw [found]
  simp [param, ref, ordinary, value]
  rfl

/-- A joined call has no reference arguments. -/
theorem counts_of_plain {st : State σ} {v : SValuation}
    (args : ReturnArgs σ st info v xs)
    (plain : ∀ e ∈ xs, (σ.referent e.ty).isSome = true → False)
    {f : RelFrame σ.toRelSetting} : ReturnCounts σ info f := by
  intro _ _ _ u _ cap
  obtain ⟨_, cls⟩ := Bool.and_eq_true_iff.mp cap
  unfold EntrySig.captures CallInfo.sig at cls
  obtain ⟨p, mem, yes⟩ := List.any_eq_true.mp cls
  rw [← args.1] at mem
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp mem
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
  exact False.elim (plain e he (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp yes).1).2)

theorem remaining_parameter {f : RelFrame σ.toRelSetting} (laws : StateLaws σ)
    (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none)
    (shape : ReturnShape info) (outside : info.contract.result ∉ info.ctx.params.map (·.1))
    (counts : CountsRetained info f)
    {s : Stated} {tag : Option String} (hs : (s, tag) ∈ info.returnClauses)
    (x : String) (through : StatedThrough x (s.withCounts (contractCount σ info.contract f))) :
    x ≠ info.contract.result ∧ ReturnReference σ info x ∧ info.readsThrough x := by
  obtain ⟨u, mem, root, sel, other⟩ := remaining_used s through
  have original := uses_through s (return_rooted laws plain shape hs) u mem sel
  rw [root] at original
  obtain ⟨ne, ref, mention⟩ := read_parameter laws plain shape outside hs x original
  refine ⟨ne, ref, ?_⟩
  refine Classical.byContradiction fun absent => ?_
  obtain ⟨n, count⟩ := counts x mention absent
  obtain ⟨_, _, early, _, direct⟩ := only_counts laws plain shape absent hs mem root sel
  exact other n count early direct

theorem transfer {f g : RelFrame σ.toRelSetting} (laws : StateLaws σ)
    (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none)
    (shape : ReturnShape info) (outside : info.contract.result ∉ info.ctx.params.map (·.1))
    (same : Like f g (fun _ => True) (fun x => x ≠ info.contract.result ∧ ReturnReference σ info x ∧ info.readsThrough x))
    (free : f.bound = []) (counts : CountsRetained info f)
    (posts : PostconditionsAtReturn σ info f) (invs : InvariantsAtReturn σ info f) :
    PostconditionsAtReturn σ info g ∧ InvariantsAtReturn σ info g := by
  constructor
  · intro e he
    have mem : e.atResult info.contract.result ∈ info.returnClauses :=
      List.mem_append_left _ (List.mem_map.2 ⟨e, he, rfl⟩)
    unfold returnClause
    rw [← counts_like same info.contract free]
    exact exitHolds_like same trivial (returnClause σ info.contract f (e.atResult info.contract.result))
      (fun _ _ => trivial) (remaining_parameter laws plain shape outside counts mem) (posts e he)
  · intro s hs
    have mem : (s, none) ∈ info.returnClauses := List.mem_append_right _ (List.mem_map.2 ⟨s, hs, rfl⟩)
    rw [← counts_like same info.contract free]
    exact holds_like same _ (fun _ _ => trivial)
      (remaining_parameter laws plain shape outside counts mem) (invs s hs)

theorem argument_ref {st : State σ} {v : SValuation} (args : ReturnArgs σ st info v xs)
    {e : RootEntry σ.toRelSetting} (he : e ∈ xs) (ref : ReturnReference σ info e.name) :
    (σ.referent e.ty).isSome = true := by
  obtain ⟨ty, hp, refers⟩ := ref
  rw [← args.1] at hp
  obtain ⟨d, hd, eq⟩ := List.mem_map.1 hp
  have same := eq_of_name RootEntry.name (List.nodup_cons.1 args.2.1).2 hd he (Prod.mk.inj eq).1
  subst d
  rw [(Prod.mk.inj eq).2]
  exact refers

theorem result_of_exit {R : Reader} {src : SourceProgram} {info : CallInfo (R.setting src)}
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    {a a1 a2 : ArrivalAt (R.setting src)} {st : State (R.setting src)} {v : SValuation}
    (laws : StateLaws (R.setting src)) (reads : R.Reads src) (shape : ReturnShape info)
    (args : ReturnArgs (R.setting src) st info v params)
    (named : result.name = info.contract.result ∧ result.ty = info.resultTy)
    (value : ∃ w, result.held = .owned w) (typed : typedHeld (R.setting src) result.held result.ty = true)
    (first : ConstantsKept (R.setting src).toRelSetting a.entry a1.store)
    (last : ConstantsKept (R.setting src).toRelSetting a.store a2.store)
    (agree : ∀ e ∈ params, ((R.setting src).referent e.ty).isSome = true → info.readsThrough e.name →
      (R.setting src).refValid a.history e.root = (R.setting src).refValid a2.history e.root ∧
      HeldAgree a.entry a1.store e.held ∧ HeldAgree a.store a2.store e.held)
    (counts : ReturnCounts (R.setting src) info (returnFrame (R.setting src) params result a1.store a2.store a2.history))
    (ends : PostconditionsAtReturn (R.setting src) info
        (returnFrame (R.setting src) params result a.entry a.store a.history) ∧
      InvariantsAtReturn (R.setting src) info (returnFrame (R.setting src) params result a.entry a.store a.history)) :
    ResultGiven R src info a1 a2 params result := by
  have same : SameArguments info params params a.entry a.store a1.store a2.store a.history a2.history :=
    ⟨args.2.1, args.2.1, rfl, fun e he => ⟨e, he, rfl, rfl, rfl, fun ref => agree e he (argument_ref args he ref)⟩⟩
  have outside : info.contract.result ∉ info.ctx.params.map (·.1) := by
    rw [← args.1, List.map_map]
    exact (List.nodup_cons.1 args.2.1).1
  have like := same.like (r := result) (t := result) first last named.1 named.1 rfl rfl
  have retained := retained_of_counts rfl counts
  unfold CountsRetained at retained
  rw [← counts_like like info.contract rfl] at retained
  have moved := transfer laws (fun x ty k h => (reads.constants x ty k h).1) shape outside
    like rfl retained ends.1 ends.2
  obtain ⟨w, hw⟩ := value
  rw [hw, named.2] at typed
  exact ⟨⟨named.1, named.2, w, hw, typed_of_typedHeld typed⟩, moved.1, moved.2⟩

end Kernel.DescribeProof.CalleeEnds

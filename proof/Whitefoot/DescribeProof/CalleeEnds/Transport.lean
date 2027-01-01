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
    (x : String) (through : StatedThrough x s) : x ≠ info.contract.result ∧ ReturnReference σ info x ∧ info.readsThrough x := by
  have ref := statedRooted_through s (return_rooted laws plain shape hs) through
  obtain ⟨ty, hp, refers⟩ := ref
  exact ⟨fun eq => outside (List.mem_map.2 ⟨_, hp, eq⟩), ⟨ty, hp, refers⟩, s, tag, hs, stated_used s through⟩

theorem transfer {f g : RelFrame σ.toRelSetting} (laws : StateLaws σ)
    (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none)
    (shape : ReturnShape info) (outside : info.contract.result ∉ info.ctx.params.map (·.1))
    (same : Like f g (fun _ => True) (fun x => x ≠ info.contract.result ∧ ReturnReference σ info x ∧ info.readsThrough x))
    (posts : PostconditionsAtReturn σ info f) (invs : InvariantsAtReturn σ info f) :
    PostconditionsAtReturn σ info g ∧ InvariantsAtReturn σ info g := by
  constructor
  · intro e he
    have mem : e.atResult info.contract.result ∈ info.returnClauses :=
      List.mem_append_left _ (List.mem_map.2 ⟨e, he, rfl⟩)
    exact exitHolds_like same trivial _ (fun _ _ => trivial)
      (read_parameter laws plain shape outside mem) (posts e he)
  · intro s hs
    have mem : (s, none) ∈ info.returnClauses := List.mem_append_right _ (List.mem_map.2 ⟨s, hs, rfl⟩)
    exact holds_like same s (fun _ _ => trivial) (read_parameter laws plain shape outside mem) (invs s hs)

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

/-- What a callee gives in the frame of its own exit holds in the caller's
frame of the return, where the two frames hold the same arguments and agree on
what each clause reads through them. -/
theorem ends_moved {st : State σ} {v : SValuation} (laws : StateLaws σ)
    (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none) (shape : ReturnShape info)
    (args : ReturnArgs σ st info v xs) (named : r.name = info.contract.result ∧ r.ty = info.resultTy)
    (value : ∃ w, r.held = .owned w) (typed : typedHeld σ r.held r.ty = true)
    (first : ConstantsKept σ.toRelSetting before start) (last : ConstantsKept σ.toRelSetting after finish)
    (agree : ∀ e ∈ xs, (σ.referent e.ty).isSome = true → info.readsThrough e.name →
      σ.refValid hist e.root = σ.refValid past e.root ∧ HeldAgree before start e.held ∧ HeldAgree after finish e.held)
    (ends : PostconditionsAtReturn σ info (returnFrame σ xs r before after hist) ∧
      InvariantsAtReturn σ info (returnFrame σ xs r before after hist)) :
    ResultEntry σ info r ∧ PostconditionsAtReturn σ info (returnFrame σ xs r start finish past) ∧
      InvariantsAtReturn σ info (returnFrame σ xs r start finish past) := by
  have same : SameArguments info xs xs before after start finish hist past :=
    ⟨args.2.1, args.2.1, rfl, fun e he => ⟨e, he, rfl, rfl, rfl, fun ref => agree e he (argument_ref args he ref)⟩⟩
  have outside : info.contract.result ∉ info.ctx.params.map (·.1) := by
    rw [← args.1, List.map_map]
    exact (List.nodup_cons.1 args.2.1).1
  have moved := transfer laws plain shape outside (same.like first last named.1 named.1 rfl rfl) ends.1 ends.2
  obtain ⟨w, hw⟩ := value
  rw [hw, named.2] at typed
  exact ⟨⟨named.1, named.2, w, hw, typed_of_typedHeld typed⟩, moved.1, moved.2⟩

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
    (ends : PostconditionsAtReturn (R.setting src) info
        (returnFrame (R.setting src) params result a.entry a.store a.history) ∧
      InvariantsAtReturn (R.setting src) info (returnFrame (R.setting src) params result a.entry a.store a.history)) :
    ResultGiven R src info a1 a2 params result := by
  obtain ⟨entry, posts, invs⟩ := ends_moved laws (fun x ty k h => (reads.constants x ty k h).1) shape args named value
    typed first last agree ends
  exact ⟨entry, posts, invs⟩

end Kernel.DescribeProof.CalleeEnds

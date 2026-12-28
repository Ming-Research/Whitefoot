import Whitefoot.DescribeProof.Expressions.FoundMeasures
import Whitefoot.DescribeProof.Expressions.FoundPlaces
import Whitefoot.DescribeProof.Expressions.PlaceSteps
import Whitefoot.DescribeProof.Operations
import Whitefoot.StateProof.JudgedViews

/-!
# The variant a payload step selects in (part L8, #2200)

Acceptance asks at each payload step of a place that the enum before it holds the
step's variant [REF-1], once the enum has been evaluated (`judgePayloads`). The enum
the store has there then has the variant (`root_variant`), which is what a walk along
the place takes of the step (`StepHolds`).
-/

namespace Kernel

namespace FormsProof

open StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend

variable {σ : StateSetting}

/-! ## Where the variant is asked -/

/-- The acts after those a payload step is judged after give the place before the step no
name and the step no variant. -/
theorem settled_split (p : ActPath) (n : Nat) (acts : List (Act σ)) :
    ∃ rest, acts = p.settled n acts ++ rest ∧
      ∀ a ∈ rest, (p.namesTo n).any a.gives = false ∧ a.opensPayload p.base = false := by
  let still : Act σ → Bool := fun a => !((p.namesTo n).any a.gives || a.opensPayload p.base)
  refine ⟨(acts.reverse.takeWhile still).reverse, ?_, fun a inside => ?_⟩
  · have both : acts.reverse.takeWhile still ++ acts.reverse.dropWhile still = acts.reverse :=
      List.takeWhile_append_dropWhile
    have back := congrArg List.reverse both
    rw [List.reverse_append, List.reverse_reverse] at back
    exact back.symm
  · have each := List.all_eq_true.1 (List.all_takeWhile (p := still) (l := acts.reverse)) a (List.mem_reverse.1 inside)
    simpa only [still, Bool.not_eq_true', Bool.or_eq_false_iff] using each

/-- Each payload step of an act's place is judged in the enum before it. -/
theorem payload_at {c : SrcCode σ} {derives : State σ → Obligation → Bool} (accepted : payloadRejections c derives = [])
    {p : SPt} {st : State σ} {pre post : List (Act σ)} {act : Act σ}
    (transfer : (p, some st, pre ++ act :: post) ∈ c.transfers derives) {base : PathBase} {variant f : String}
    {front tail : SPath} (place : act.place? = some ⟨base, front ++ .payload variant f :: tail⟩) :
    ∃ view enum ty, (st.applyAll ((⟨base, front ++ .payload variant f :: tail⟩ : ActPath).settled front.length pre)).bindPlace
        ⟨base, front⟩ = some (view, enum, ty) ∧ askRel derives view (.isV enum false variant) = [] := by
  unfold payloadRejections at accepted
  have one := List.flatMap_eq_nil_iff.1 accepted _ transfer
  dsimp only at one
  have at_ : (act, pre.length) ∈ (pre ++ act :: post).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simp
  have here := DescribeProof.refusedAt_nil (List.flatMap_eq_nil_iff.1 one _ at_)
  dsimp only at here
  rw [place, List.take_left] at here
  have judged : judgePayloads derives st pre ⟨base, front ++ .payload variant f :: tail⟩ = [] := by
    simpa only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil] using here
  unfold judgePayloads at judged
  have atStep : (SStep.payload variant f, front.length) ∈ (front ++ .payload variant f :: tail).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simp
  have step := List.flatMap_eq_nil_iff.1 judged _ atStep
  dsimp only at step
  rw [List.take_left] at step
  cases bound : (st.applyAll ((⟨base, front ++ .payload variant f :: tail⟩ : ActPath).settled front.length pre)).bindPlace
      ⟨base, front⟩ with
  | none => rw [bound] at step; cases step
  | some r =>
    obtain ⟨view, enum, ty⟩ := r
    rw [bound] at step
    exact ⟨view, enum, ty, rfl, step⟩

/-! ## What the answer says of the value -/

/-- A value whose variant is derived in a view of it has the variant. -/
theorem asked_variant (laws : StateLaws σ) {derives : State σ → Obligation → Bool} (sound : DerivesSound σ derives)
    {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v)
    (folds : StoresFold a) {y variant f : String} {U : Owned} {ty : σ.Ty} {idx : String → Option Int}
    (content : contentIn (evalAll σ v st) (st.canon y) = some (.owned U)) (type : st.tyOf (st.canon y) = some ty)
    (typed : σ.typed U ty = true)
    (asked : askRel derives (st.bindOperand "the base" "the base's version" y).1
      (.isV (st.bindOperand "the base" "the base's version" y).2 false variant) = []) :
    StepHolds σ idx U ty (.payload variant f) := by
  have fits : typedHeld σ (.owned U) ty = true := by
    unfold typedHeld
    rw [Bool.and_eq_true]
    exact ⟨inTypeRange_of_typed laws typed, typed⟩
  have base : OperandHolds σ st v y (.owned U) := ⟨content, ty, type, fits⟩
  have V0 := OperandView.refl (σ := σ) well
  obtain ⟨_, has_, _⟩ := holds_in_view well V0 base
  obtain ⟨bs, V, grown, reads⟩ := bindOperandViews σ st st [] "the base" "the base's version" y V0
    (madeName_of (by decide)) (madeName_of (by decide)) has_
  obtain ⟨content', _, ty', type', stType, _⟩ := holds_in_view well V base
  rw [type] at stType
  cases stType
  have bound : BoundTyped σ st (st.bindOperand "the base" "the base's version" y).1 v bs := by
    intro e inside c t held is_
    have which : e.2 = st.canon y := by
      rcases grown.only e inside with old | new
      · cases old
      · simpa using new
    rw [which] at held is_
    rw [content'] at held
    rw [type'] at is_
    cases held
    cases is_
    exact fits
  have described := view_models laws well covers folds V bound boundRoot
  have held := reads.holds V (a := a) (root := boundRoot) content' type'
  have true_ := derived_holds sound described (askRel_nil asked) (fun t inside => held.reads t inside)
    (fun w inside => held.uses w inside)
  obtain ⟨⟨ty', w⟩, operand, is_⟩ := Option.bind_eq_some_iff.1
    (show (variantOperand σ.toRelSetting _ (st.bindOperand "the base" "the base's version" y).2).bind
      (holdsVariant σ.toRelSetting false variant) = some true from true_)
  have same : ty' = ty ∧ w = U := by
    rcases reads with ⟨r, name_, listed⟩ | ⟨b, s, z, u, lit, _⟩
    · have looked := V.lookup_bound (a := a) (root := boundRoot) listed content' type'
      have free : (viewFrame σ st (st.bindOperand "the base" "the base's version" y).1 v a boundRoot bs).bound = [] := rfl
      have there : readAt σ.toRelSetting (viewFrame σ st (st.bindOperand "the base" "the base's version" y).1 v a boundRoot bs)
          false (.name r) = some (.held (boundRoot r) (.owned U), ty, false) := by
        simp [readAt, free, looked]
      rw [name_] at operand
      unfold variantOperand at operand
      rw [ite_eq_right (by simp [Term.isRow]), there] at operand
      cases operand
      exact ⟨rfl, rfl⟩
    · rw [lit] at operand
      simp [variantOperand, Term.isRow, readAt] at operand
  obtain ⟨rfl, rfl⟩ := same
  unfold holdsVariant at is_
  dsimp only at is_
  split at is_
  · rename_i vs listed
    split at is_
    · rename_i n tag index tagged
      have eq : tag = n := by simpa using is_
      exact ⟨vs, listed, by rw [tagged]; rfl, by rw [index, tagged, eq]⟩
    · cases is_
  · cases is_

/-! ## An enum below a root -/

/-- The name the base of a judged step is read by is new to the state. -/
theorem base_fresh (laws : StateLaws σ) (st : State σ) : st.fresh (st.unused "the base read") = true := by
  have new := versionName_unused laws st (base := "the base read") [] ⟨by decide, by decide⟩
  obtain ⟨s, starts⟩ := unused_begins st "the base read" []
  have starts : (st.unused "the base read").toList = "the base read".toList ++ s := starts
  rw [show "the base read".toList = 't' :: ['h', 'e', ' ', 'b', 'a', 's', 'e', ' ', 'r', 'e', 'a', 'd'] by decide,
    List.cons_append] at starts
  unfold State.fresh State.madeByTransfer
  rw [new.new, new.free, new.noConst,
    startsWith_apart starts (show "entry ".toList = 'e' :: ['n', 't', 'r', 'y', ' '] by decide) (by decide),
    startsWith_apart starts (show "v ".toList = 'v' :: [' '] by decide) (by decide),
    startsWith_apart starts (show "&".toList = '&' :: [] by decide) (by decide),
    startsWith_apart starts (show "K ".toList = 'K' :: [' '] by decide) (by decide),
    startsWith_apart starts (show "exit ".toList = 'e' :: ['x', 'i', 't', ' '] by decide) (by decide),
    startsWith_apart starts
      (show (State.alternateReadName "v ").toList = 'r' :: ['e', 'a', 'd', ' ', 'v', ' '] by decide) (by decide)]
  rfl

/-- The enum the store has where a root's path leads has the variant that is derived of
the place. Where no contract names the place, the state has a new value for it, of
which the variant is derived whatever the value is, so of the one the store has. -/
theorem root_variant (laws : StateLaws σ) {derives : State σ → Obligation → Bool} (sound : DerivesSound σ derives)
    {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v)
    (folds : StoresFold a) {root variant f : String} {path : SPath} {q : Place} {U : Owned} {ty : σ.Ty}
    {idx : String → Option Int}
    (formed : ∀ name, st.fresh name = true → (Act.read name root path : Act σ).formedIn st = true)
    (place : placeUnder σ st v root path = some q) (got : a.store.get? q = some (.owned U))
    (type : st.versionType root path = some ty) (typed : σ.typed U ty = true)
    (below : ∀ d, st.formal? root = some d → FormalReadAt σ st v a root path q U d) {view : State σ} {enum : Term} {t : σ.Ty}
    (bound : st.bindPlace ⟨.root root, path⟩ = some (view, enum, t))
    (asked : askRel derives view (.isV enum false variant) = []) : StepHolds σ idx U ty (.payload variant f) := by
  obtain ⟨name, called⟩ : ∃ name, st.unused "the base read" = name := ⟨_, rfl⟩
  have fresh := base_fresh laws st
  rw [called] at fresh
  have formed := formed name fresh
  obtain ⟨⟨batch, new, taken⟩, after⟩ := root_read_taken laws well formed covers place got type below
  obtain ⟨content, _⟩ := after batch new taken
  have next : (st.readPlace name root path).WellFormed = true :=
    wellFormed_iff.2 (perform_addsWF laws (wellFormed_iff.1 well) _ formed).2
  have content : contentIn (evalAll σ (v.supply batch) (st.readPlace name root path))
      ((st.readPlace name root path).canon name) = some (.owned U) := content
  have named := readPlace_named laws (readable_of_wf well) (fresh_parts fresh).1 (fresh_alias fresh)
    (fresh_ne_entry fresh) root path
  have covers := readSpec_covers laws well next named.spec (by rw [content]; rfl) (coversUnder_supply batch new covers)
  obtain ⟨ver, at_, typeVer⟩ : ∃ ver, st.rootVer root = some ver ∧ (st.tyOf ver).bind (fun t => pathTy σ t path) = some ty := by
    unfold State.versionType at type
    cases at_ : st.rootVer root with
    | none => rw [at_] at type; simp at type
    | some ver =>
      rw [at_, Option.bind_some] at type
      cases node : st.node? ver with
      | none => rw [node] at type; simp at type
      | some n =>
        obtain ⟨_, kind, base⟩ := n
        rw [node] at type
        cases kind with
        | val _ => simp at type
        | ver _ =>
          refine ⟨ver, rfl, ?_⟩
          unfold State.tyOf
          rw [node]
          exact type
  obtain ⟨m, mem, is_, ofType, _⟩ := readPlace_found laws (readable_of_wf well) (fresh_parts fresh).1 (fresh_alias fresh)
    at_ typeVer
  have typeName : (st.readPlace name root path).tyOf ((st.readPlace name root path).canon name) = some ty := by
    rw [← is_, ← ofType]
    exact tyOf_of_mem (wf_parts next).1 mem
  have view_ : st.bindPlace ⟨.root root, path⟩ =
      some (((st.readPlace name root path).bindOperand "the base" "the base's version" name).1,
        ((st.readPlace name root path).bindOperand "the base" "the base's version" name).2, ty) := by
    unfold State.bindPlace
    rw [called]
    show ((st.readPlace name root path).tyOf ((st.readPlace name root path).canon name)).map _ = _
    rw [typeName]
    rfl
  rw [view_] at bound
  cases bound
  exact asked_variant laws sound next covers folds content typeName typed asked

end FormsProof

end Kernel

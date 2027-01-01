module

public import Whitefoot.DescribeProof.Expressions.FoundMeasures
public import Whitefoot.DescribeProof.LedAlike
public import Whitefoot.DescribeProof.Operations
public import Whitefoot.StateProof.JudgedViews

/-!
# What a derived bound says of a length no contract names (part L8, #2191)

The bound of a subscript is asked in a view that gives the base a value of its own
(`State.lengthAt`). Where neither the row nor the contract names the base or its length,
that value is a new one of the base's type, so the bound holds whatever the value is
(`below_length`): of what the version holds there as of what the store does. Where the
contract names the length, the value is the part of the version, whose length the bound
is then of.
-/

@[expose] public section


namespace Kernel

namespace LedAlike

open StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend StateProof.Bounds StateProof.Iterations

variable {σ : StateSetting}

/-! ## The length a type fixes -/

/-- The literal a type fixes for `len` is the length of the value a name reads. -/
theorem fixed_length (laws : StateLaws σ) {ty : σ.Ty} {r : String} {l : Term} (fixed : fixedLen σ ty (.name r) = some l)
    {f : RelFrame σ.toRelSetting} (free : f.bound = []) (apart : r ≠ lenProbe) {U : Owned} {n : Int}
    (value : evalVal σ.toRelSetting f (.name r) = some (Val.ofOwned U)) (long : σ.measure ty "len" U = some n) :
    ∃ bits signed, l = .lit bits signed n := by
  unfold fixedLen at fixed
  obtain ⟨rel, listed, is_⟩ := List.exists_of_findSome?_eq_some fixed
  let g : RelFrame σ.toRelSetting := { f with bound := [(lenProbe, n)] }
  have holds : evalRel σ.toRelSetting g rel = some true := by
    refine laws.literal_measures ty "len" (.name r) (.name lenProbe) g U n ?_ long ?_ rel listed
    · have none_ : List.lookup r [(lenProbe, n)] = none := by
        simp [List.lookup, beq_false_of_ne apart]
      simp only [evalVal] at value ⊢
      rw [free] at value
      show (match List.lookup r [(lenProbe, n)] with | some z => _ | none => _) = _
      rw [none_]
      exact value
    · simp [evalVal, g]
  split at is_
  · next y b sg z =>
    split at is_
    · next same =>
      cases is_
      have same : y = lenProbe := by simpa using same
      subst same
      have eq : n = z := by simpa [evalRel, evalVal, g, Cmp.eval] using holds
      exact ⟨b, sg, by rw [eq]⟩
    · cases is_
  · cases is_

/-- The length `State.lengthAt` takes of a base bound to the term `t` of the view `V`. -/
def boundLength (σ : StateSetting) (V : State σ) (t : Term) (ty : σ.Ty) : Option (State σ × Term) :=
  match fixedLen σ ty t with
  | some n => some (V, n)
  | none => if σ.hasMeasure ty "len" then some (V, .measure t "len") else none

theorem madeName_apart {r : String} (made : MadeName r) : r ≠ lenProbe := by
  rintro rfl
  obtain ⟨c, t, is_, _, space⟩ := made
  have listed : lenProbe.toList = ['%', 'l', 'e', 'n'] := by decide
  rw [listed] at is_
  cases is_
  simp at space

/-- A bound asked of the length of a value the state has is a bound of its length. The value
is no literal: a literal is asked as itself and has no length to read. -/
theorem asked_bound (laws : StateLaws σ) {derives : State σ → Obligation → Bool} (sound : DerivesSound σ derives)
    {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v)
    (folds : StoresFold a) {x y : String} {z n : Int} {b : Nat} {g : Bool} {U : Owned} {node : SNode σ}
    (offset : OperandHolds σ st v x (.owned (.int b g z))) (mem : node ∈ st.nodes) (called : node.name = st.canon y)
    (written : ∀ w, node.kind ≠ .val (.lit w)) (content : contentIn (evalAll σ v st) node.name = some (.owned U))
    (fits : σ.typed U node.ty = true) (long : σ.measure node.ty "len" U = some n) {view : State σ} {len : Term}
    (is_ : boundLength σ (st.bindOperand "the base" "the base's version" y).1
      (st.bindOperand "the base" "the base's version" y).2 node.ty = some (view, len))
    (asked : askRel derives (view.bindOperand "the offset" "the offset's version" x).1
      (.cmp .lt (view.bindOperand "the offset" "the offset's version" x).2 len) = []) : z < n := by
  have type : st.tyOf (st.canon y) = some node.ty := by
    rw [← called]
    exact tyOf_of_mem (wf_parts well).1 mem
  have base : OperandHolds σ st v y (.owned U) := by
    refine ⟨by rw [← called]; exact content, node.ty, type, ?_⟩
    unfold typedHeld
    rw [Bool.and_eq_true]
    exact ⟨inTypeRange_of_typed laws fits, fits⟩
  have V0 := OperandView.refl (σ := σ) well
  obtain ⟨_, hasX, _⟩ := holds_in_view well V0 offset
  obtain ⟨_, hasY, _⟩ := holds_in_view well V0 base
  obtain ⟨bs1, V1, g1, r1⟩ := bindOperandViews σ st st [] "the base" "the base's version" y V0
    (madeName_of (by decide)) (madeName_of (by decide)) hasY
  have same : view = (st.bindOperand "the base" "the base's version" y).1 := by
    unfold boundLength at is_
    split at is_
    · cases is_
      rfl
    · split at is_
      · cases is_
        rfl
      · cases is_
  subst same
  -- The base's term is a name bound to it.
  obtain ⟨r, name_, bound⟩ : ∃ r, (st.bindOperand "the base" "the base's version" y).2 = .name r ∧
      (r, st.canon y) ∈ bs1 := by
    rcases r1 with found | ⟨b', s', z', ty', _, lit⟩
    · exact found
    · exfalso
      have one := node?_of_mem V1.distinct lit
      have two := node?_of_mem V1.distinct (g1.nodes _ mem)
      rw [called] at two
      have one : (some (⟨st.canon y, .val (.lit (.int b' s' z')), ty'⟩ : SNode σ)) = some node := one.symm.trans two
      cases one
      exact written _ rfl
  rw [name_] at is_
  obtain ⟨bs2, V2, g2, r2⟩ := bindOperandViews σ st _ bs1 "the offset" "the offset's version" x V1
    (madeName_of (by decide)) (madeName_of (by decide)) (by rw [V1.canon]; exact V1.has hasX)
  obtain ⟨cx, _, tx, htx, _, typx⟩ := holds_in_view well V2 offset
  obtain ⟨cy, _, ty, hty, stTy, typy⟩ := holds_in_view well V2 base
  rw [type] at stTy
  cases stTy
  have typed : BoundTyped σ st ((st.bindOperand "the base" "the base's version" y).1.bindOperand
      "the offset" "the offset's version" x).1 v bs2 := by
    intro e he c t hct ht
    have which : e.2 = st.canon y ∨ e.2 = st.canon x := by
      rcases g2.only e he with he | he
      · rcases g1.only e he with he | he
        · cases he
        · exact .inl (by simpa using he)
      · exact .inr (by simpa using he)
    rcases which with e' | e'
    · rw [e'] at hct ht
      rw [cy] at hct
      rw [hty] at ht
      cases hct
      cases ht
      exact typy
    · rw [e'] at hct ht
      rw [cx] at hct
      rw [htx] at ht
      cases hct
      cases ht
      exact typx
  have described := view_models laws well covers folds V2 typed boundRoot
  have bound2 := g2.bound _ bound
  have looked := V2.lookup_bound (a := a) (root := boundRoot) bound2 cy hty
  generalize frame : viewFrame σ st ((st.bindOperand "the base" "the base's version" y).1.bindOperand
      "the offset" "the offset's version" x).1 v a boundRoot bs2 = f at described looked
  have free : f.bound = [] := by
    rw [← frame]
    rfl
  have value : evalVal σ.toRelSetting f (.name r) = some (Val.ofOwned U) := by
    simp [evalVal, free, looked]
  have readBase : readAt σ.toRelSetting f false (.name r) = some (.held (boundRoot r) (.owned U), node.ty, false) := by
    simp [readAt, free, looked]
  have ends : TermHolds σ f len (.int 64 false n) (σ.int 64 false) ∨
      ∃ bits signed, len = .lit bits signed n := by
    unfold boundLength at is_
    cases fixed : fixedLen σ node.ty (.name r) with
    | some l =>
      rw [fixed] at is_
      cases is_
      exact .inr (fixed_length laws fixed free (madeName_apart (V2.made _ bound2)) value long)
    | none =>
      rw [fixed] at is_
      dsimp only at is_
      split at is_
      · next measured =>
        cases is_
        have measure_ : evalVal σ.toRelSetting f (.measure (.name r) "len") = some (.int n) := by
          simp only [evalVal, readBase, Cursor.measure, Cursor.value?, Option.bind_some, long, Option.map_some]
        refine .inl ⟨by rw [measure_]; rfl, .inl ?_, ?_, ?_⟩
        · simp [typeOf, RelFrame.tyOf, free, looked, measured]
        · intro u inside
          have which : u = .name r ∨ u = .measure (.name r) "len" := by
            simpa [Term.reads, Term.norm, Term.normAt, Term.formedReads] using inside
          rcases which with rfl | rfl
          · unfold readHolds
            rw [readBase]
          · unfold readHolds
            rw [show readAt σ.toRelSetting f false (.measure (.name r) "len") = none by simp [readAt]]
            dsimp only
            rw [measure_]
            rfl
        · intro u inside
          have which : u = ⟨[], r, .measure (.name r) "len", none⟩ := by
            simpa [Term.readUses, Term.norm, Term.normAt, Term.usesIn] using inside
          subst which
          have here : readHolds σ.toRelSetting f (.name r) = true ∧
              ∀ e, f.lookup r = some e → σ.referent e.ty = none → ∃ w, e.held = .owned w := by
            refine ⟨by unfold readHolds; rw [readBase], fun e he _ => ?_⟩
            rw [looked] at he
            cases he
            exact ⟨U, rfl⟩
          exact ⟨rfl, here⟩
      · cases is_
  have low : TermHolds σ f ((st.bindOperand "the base" "the base's version" y).1.bindOperand
      "the offset" "the offset's version" x).2 (.int b g z) tx := by
    rw [← frame]
    exact r2.holds V2 cx htx
  have less : Cmp.eval .lt z n = true := by
    rcases ends with high | ⟨bits, signed, rfl⟩
    · exact asked_cmp sound described low high asked
    · refine asked_cmp (ty' := σ.int bits signed) (b' := bits) (g' := signed) sound described low
        ⟨by simp [evalVal, Val.ofOwned], .inr ⟨bits, signed, n, rfl, by simp [typeOf]⟩, ?_, ?_⟩ asked
      · intro u inside
        simp [Term.reads, Term.norm, Term.normAt, Term.formedReads] at inside
      · intro u inside
        simp [Term.readUses, Term.norm, Term.normAt, Term.usesIn] at inside
  simpa [Cmp.eval] using less

/-! ## The bound of a subscript below a root -/

/-- Where a state knows neither a place nor its length, the value a judged length is of is
a new one of the place's type, so some valuation gives it `U`, whatever `U` is. The operands
keep their values. -/
theorem fresh_read (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ} {v : SValuation}
    (covers : CoversUnder σ st a v) {root ver : String} {path : SPath} {base ty : σ.Ty} {U : Owned}
    (subs : path.subscripts.all st.readsVal = true) (at_ : st.rootVer root = some ver) (typeVer : st.tyOf ver = some base)
    (pathType : pathTy σ base path = some ty) (unread : st.versionRead root path = false)
    (known : st.measureKnown root path "len" ≠ true) (fits : σ.typed U ty = true) :
    ∃ (u : SValuation) (S : State σ) (node : SNode σ), S.WellFormed = true ∧ CoversUnder σ S a u ∧ node ∈ S.nodes ∧
      node.name = S.canon (st.unused "the base read") ∧ node.ty = ty ∧ (∀ w, node.kind ≠ .val (.lit w)) ∧
      contentIn (evalAll σ u S) node.name = some (.owned U) ∧
      (∀ x h, OperandHolds σ st v x h → OperandHolds σ S u x h) ∧
      st.bindMeasured ⟨.root root, path⟩ "len" =
        some ((S.bindOperand "the base" "the base's version" (st.unused "the base read")).1,
          (S.bindOperand "the base" "the base's version" (st.unused "the base read")).2, ty) := by
  have xname : VersionName st (st.unused "the base read") := versionName_unused laws st [] ⟨by decide, by decide⟩
  have entry : ∀ y, st.unused "the base read" ≠ entryVerName y :=
    madeName_ne_entry (MadeName.unused st (madeName_of (by decide)) [])
  have readW := (readMeasured_wf laws (wellFormed_iff.1 well) (root := root) xname (subscripts_has subs) "len").2.wellFormed
  have named := readMeasured_named laws (readable_of_wf well) xname.new xname.free entry root path "len"
  have type' : (st.tyOf ver).bind (fun t => pathTy σ t path) = some ty := by
    rw [typeVer]
    exact pathType
  have inRange := inTypeRange_of_typed laws fits
  have unknown : st.measureKnown root path "len" = false := by simpa using known
  have read : st.readMeasured (st.unused "the base read") root path "len" =
      st.readPlace (st.unused "the base read") root path := by
    unfold State.readMeasured
    rw [ite_eq_left (by rw [unknown]; simp)]
  have found := readPlace_found laws (readable_of_wf well) xname.new xname.free at_ type'
  rw [← read] at found
  obtain ⟨node, mem, called, ofType, _, found⟩ := found
  obtain ⟨_, own, kind⟩ : st.versionRead root path = false ∧ node.name = st.unused "the base read" ∧
      node.kind = .val .own := by
    rcases found with own | ⟨known', _⟩
    · exact own
    · rw [unread] at known'
      cases known'
  let batch : List (String × Option Held) := [(st.unused "the base read", some (.owned U))]
  have fresh : ∀ n ∈ st.nodes, batch.lookup n.name = none := by
    intro n inside
    have apart : n.name ≠ st.unused "the base read" := not_named xname.new inside
    simp [batch, List.lookup, beq_false_of_ne apart]
  have given_ : (v.supply batch).own (st.unused "the base read") = some (.owned U) :=
    supply_own v (by simp [batch, List.lookup])
  have content := (holds1_of_node (v := v.supply batch) readW mem kind (by
    rw [own_content _ _ _ kind, own]
    exact given_) (by rw [ofType]; exact inRange)).content
  have covered : CoversUnder σ (st.readMeasured (st.unused "the base read") root path "len") a (v.supply batch) :=
    readSpec_covers laws well readW named.spec (by rw [← called, content]; rfl) (coversUnder_supply batch fresh covers)
  have same := evalAll_supply v st batch fresh
  have view_ : st.bindMeasured ⟨.root root, path⟩ "len" =
      some (((st.readMeasured (st.unused "the base read") root path "len").bindOperand "the base" "the base's version"
        (st.unused "the base read")).1, ((st.readMeasured (st.unused "the base read") root path "len").bindOperand
          "the base" "the base's version" (st.unused "the base read")).2, ty) := by
    have type_ : (st.readMeasured (st.unused "the base read") root path "len").tyOf
        ((st.readMeasured (st.unused "the base read") root path "len").canon (st.unused "the base read")) = some ty := by
      rw [← called, ← ofType]
      exact tyOf_of_mem (wf_parts readW).1 mem
    unfold State.bindMeasured
    show ((st.readMeasured (st.unused "the base read") root path "len").tyOf _).map _ = _
    rw [type_]
    rfl
  refine ⟨v.supply batch, _, node, readW, covered, mem, called, ofType, fun w is_ => ?_, content,
    fun x h holds => ?_, view_⟩
  · rw [kind] at is_
    cases is_
  · obtain ⟨content', t, type_, typed⟩ := holds
    have hasI := has_of_content content'
    have apart : x ≠ st.unused "the base read" := by
      intro eq
      have canon_ : st.canon x = st.unused "the base read" := by
        rw [eq]
        exact canon_unaliased xname.free
      rw [canon_, xname.new] at hasI
      cases hasI
    refine ⟨?_, t, ?_, typed⟩
    · rw [named.spec.canon x apart, content_cases (v.supply batch) well readW named.spec.sub (.inl hasI), same]
      exact content'
    · rw [named.spec.canon x apart, tyOf_cases well readW named.spec.sub (.inl hasI)]
      exact type_

/-- An unobserved length is the length of a fresh value. The derived
bound therefore holds for any value of the base type. -/
theorem below_length (laws : StateLaws σ) {derives : State σ → Obligation → Bool} (sound : DerivesSound σ derives)
    {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v)
    (folds : StoresFold a) {root ver i : String} {path : SPath} {base ty : σ.Ty} {z n : Int} {b : Nat} {g : Bool}
    {U : Owned} (subs : path.subscripts.all st.readsVal = true)
    (offset : OperandHolds σ st v i (.owned (.int b g z))) (at_ : st.rootVer root = some ver)
    (typeVer : st.tyOf ver = some base) (pathType : pathTy σ base path = some ty)
    (unread : st.versionRead root path = false) (fits : σ.typed U ty = true) (long : σ.measure ty "len" U = some n)
    (known : st.measureKnown root path "len" ≠ true)
    {view : State σ} {len : Term}
    (is_ : ((st.bindMeasured ⟨.root root, path⟩ "len").bind fun (V, t, u) => boundLength σ V t u) = some (view, len))
    (asked : askRel derives (view.bindOperand "the offset" "the offset's version" i).1
      (.cmp .lt (view.bindOperand "the offset" "the offset's version" i).2 len) = []) : z < n := by
  obtain ⟨u, S, node, readW, covered, mem, called, ofType, written, content, keeps, view_⟩ :=
    fresh_read laws well covers subs at_ typeVer pathType unread known fits
  rw [view_, Option.bind_some] at is_
  subst ofType
  exact asked_bound laws sound readW covered folds (keeps i _ offset) mem called written content fits long is_ asked

/-- Below its first step the length of a place is that of the value there, whatever a
reference captured. -/
theorem lengthAt_whole {st : State σ} {root : String} {path : SPath}
    (whole : path ≠ [] ∨ st.projectionOf root = none) :
    st.lengthAt ⟨.root root, path⟩ =
      (st.bindMeasured ⟨.root root, path⟩ "len").bind fun (V, t, u) => boundLength σ V t u := by
  unfold State.lengthAt
  cases path with
  | nil =>
    rcases whole with steps | plain
    · exact absurd rfl steps
    · dsimp only
      rw [plain]
      rfl
  | cons _ _ => rfl

/-- What a judged subscript asks: a length for its base, and its offset below it. -/
def Bounded (derives : State σ → Obligation → Bool) (st : State σ) (root : String) (path : SPath) (i : String) : Prop :=
  ∃ view len, st.lengthAt ⟨.root root, path⟩ = some (view, len) ∧
    askRel derives (view.bindOperand "the offset" "the offset's version" i).1
      (.cmp .lt (view.bindOperand "the offset" "the offset's version" i).2 len) = []

/-- The two judgments of a step are about the same state. No later offset's
evaluation is needed for either one. -/
theorem step_checked {c : SrcCode σ} {derives : State σ → Obligation → Bool}
    (listed : PartReadsListed derives (c.transfers derives)) (accepted : subscriptRejections c derives = [])
    {p : SPt} {st : State σ} {pre post : List (Act σ)} {act : Act σ}
    (transfer : (p, some st, pre ++ act :: post) ∈ c.transfers derives)
    {root : String} {front tail : SPath} {s : SStep}
    (place : act.place? = some ⟨.root root, front ++ s :: tail⟩) :
    let path : ActPath := ⟨.root root, front ++ s :: tail⟩
    let before := st.applyAll (evaluating (path.namesTo (front.length + 1)) pre)
    before.partListed derives root front s = true ∧ ∀ i, s = .index i → Bounded derives before root front i := by
  have each := listed p st _ transfer pre act post rfl
  unfold Act.partsListed at each
  rw [place] at each
  have atStep : (s, front.length) ∈ (front ++ s :: tail).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simp
  dsimp only at each ⊢
  constructor
  · have one := List.all_eq_true.1 each _ atStep
    dsimp only at one
    rw [List.take_left] at one
    exact one
  · rintro i rfl
    obtain ⟨⟨view, len⟩, made, asked⟩ :=
      DescribeProof.subscript_at (front := front) (tl := tail) accepted transfer place
    exact ⟨view, len, made, asked⟩

/-- A write through a whole known reference has the same part observation
as a direct use. Its bound, however, reads the length through the reference,
and the evaluation prefix includes the reference itself. -/
theorem step_written {c : SrcCode σ} {derives : State σ → Obligation → Bool}
    (listed : PartReadsListed derives (c.transfers derives)) (accepted : subscriptRejections c derives = [])
    {p : SPt} {st : State σ} {pre post : List (Act σ)} {ref root ver : String} {w : WriteKind}
    {front tail : SPath} {s : SStep}
    (transfer : (p, some st, pre ++ .through ref (front ++ s :: tail) w ver :: post) ∈ c.transfers derives)
    (whole : (st.applyAll pre).refersWhole ref root = true) :
    let path : ActPath := ⟨.through ref, front ++ s :: tail⟩
    let before := st.applyAll (evaluating (path.namesTo (front.length + 1)) pre)
    before.partListed derives root front s = true ∧ ∀ i, s = .index i →
      ∃ view len, before.lengthAt ⟨.through ref, front⟩ = some (view, len) ∧
        askRel derives (view.bindOperand "the offset" "the offset's version" i).1
          (.cmp .lt (view.bindOperand "the offset" "the offset's version" i).2 len) = [] := by
  have known : (st.applyAll pre).writeRoot? ref = some root := by
    have check := whole
    unfold State.refersWhole at check
    split at check
    · rename_i t targets
      simp only [Bool.and_eq_true, beq_iff_eq] at check
      have eq := check.1.1.1.1
      unfold State.writeRoot?
      rw [targets]
      simp only [eq, whole, ite_true]
    · cases check
  constructor
  · have each := listed p st _ transfer pre (.through ref (front ++ s :: tail) w ver) post rfl
    simp only [Act.partsListed, Act.place?, known] at each
    have atStep : (s, front.length) ∈ (front ++ s :: tail).zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]
      simp
    have one := List.all_eq_true.1 each _ atStep
    dsimp only at one
    rw [List.take_left] at one
    exact one
  · rintro i rfl
    obtain ⟨⟨view, len⟩, made, asked⟩ :=
      DescribeProof.subscript_at (front := front) (tl := tail) (base := .through ref) (i := i)
        accepted transfer rfl
    exact ⟨view, len, made, asked⟩

/-- The state that checked the offset may precede the cut where the two
values are compared. If the length is observed, equal lengths give equal
slots even when both are absent. Otherwise the bound holds for either
typed value, regardless of the version at the check. -/
theorem slot_bounded (laws : StateLaws σ) {derives : State σ → Obligation → Bool} (sound : DerivesSound σ derives)
    {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v)
    (folds : StoresFold a) {root ver i : String} {path : SPath} {base ty el : σ.Ty} {z : Int} {b : Nat} {g : Bool}
    {V X : Owned} (whole : path ≠ [] ∨ st.projectionOf root = none) (subs : path.subscripts.all st.readsVal = true)
    (offset : OperandHolds σ st v i (.owned (.int b g z))) (at_ : st.rootVer root = some ver)
    (typeVer : st.tyOf ver = some base) (pathType : pathTy σ base path = some ty) (element : σ.element ty = some el)
    (plain : slotIsOffset σ ty = true) (single : σ.selectsElement ty = true) (typedV : σ.typed V ty = true)
    (typedX : σ.typed X ty = true) (read : st.versionRead root path = true → V = X)
    (known : st.measureKnown root path "len" = true → σ.measure ty "len" V = σ.measure ty "len" X)
    (bounded : Bounded derives st root path i) : σ.slot ty V z = σ.slot ty X z := by
  by_cases reads : st.versionRead root path = true
  · rw [read reads]
  have unread : st.versionRead root path = false := by simpa using reads
  obtain ⟨view, len, is_, asked⟩ := bounded
  rw [lengthAt_whole whole] at is_
  have measured := laws.element_len ty el element
  obtain ⟨n, lenV, _⟩ := laws.measure_present ty "len" V typedV measured
  obtain ⟨n', lenX, _⟩ := laws.measure_present ty "len" X typedX measured
  by_cases same : st.measureKnown root path "len" = true
  · have len := (known same).symm.trans lenV
    by_cases low : z < n
    · exact slot_offset laws element plain single typedV typedX lenV len low low
    rw [(laws.slot_outside ty el V z element fun _ eq inside => by
      cases lenV.symm.trans eq
      exact low inside.2).1, (laws.slot_outside ty el X z element fun _ eq inside => by
      cases len.symm.trans eq
      exact low inside.2).1]
  exact slot_offset laws element plain single typedV typedX lenV lenX
    (below_length laws sound well covers folds subs offset at_ typeVer pathType unread typedV lenV same is_ asked)
    (below_length laws sound well covers folds subs offset at_ typeVer pathType unread typedX lenX same is_ asked)

end LedAlike

end Kernel

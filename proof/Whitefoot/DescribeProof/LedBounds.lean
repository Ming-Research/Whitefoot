import Whitefoot.DescribeProof.Expressions.FoundMeasures
import Whitefoot.DescribeProof.LedAlike
import Whitefoot.DescribeProof.Operations
import Whitefoot.StateProof.JudgedViews

/-!
# What a derived bound says of a length no contract names (part L8, #2191)

The bound of a subscript is asked in a view that gives the base a value of its own
(`State.lengthAt`). Where neither the row nor the contract names the base or its length,
that value is a new one of the base's type, so the bound holds whatever the value is
(`below_length`): of what the version holds there as of what the store does. Where the
contract names the length, the value is the part of the version, whose length the bound
is then of.
-/

namespace Kernel

namespace LedAlike

open StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend StateProof.Bounds StateProof.Iterations
open FormsProof (rootPart measured_private)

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
    refine laws.measures ty "len" (.name r) (.name lenProbe) g U n ?_ long ?_ rel listed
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

/-- The part of a root's version, as the value a private name of it stands for has it. -/
theorem private_content {st W : State σ} (well : st.WellFormed = true) (wellW : W.WellFormed = true)
    (sub : ∀ n ∈ st.nodes, n ∈ W.nodes) {v : SValuation} {root ver : String} {path : SPath}
    (at_ : st.rootVer root = some ver) (subs : path.subscripts.all st.readsVal = true) {n : SNode σ}
    (kind : n.kind = .val (rootPart st root path ver)) :
    nodeContent σ v (evalAll σ v W) W.tyOf n =
      nodeContent σ v (evalAll σ v st) st.tyOf ⟨"", .val (rootPart st root path ver), n.ty⟩ := by
  have each : ∀ y ∈ n.reads, st.has y = true := by
    intro y inside
    unfold SNode.reads at inside
    rw [kind] at inside
    have hasVer : st.has ver = true := StateProof.has_of_isVer (root_isVer (wellFormed_iff.1 well) at_)
    have subs := subscripts_has subs
    unfold rootPart at inside
    cases projection : st.projectionOf root with
    | none =>
      rw [projection] at inside
      have listed : y ∈ ver :: SPath.subscripts (path.canonical st.canon) := inside
      rcases List.mem_cons.1 listed with rfl | listed
      · exact hasVer
      · exact subs y listed
    | some ref =>
      rw [projection] at inside
      have hasRef : st.has ref = true :=
        StateProof.has_of_isVal (projectionOf_isVal (wellFormed_iff.1 well) projection)
      have source : st.rangeSource root ref = ⟨root, ref, some ref, []⟩ := by
        unfold State.rangeSource
        rw [projection, canon_of_has well hasRef]
      dsimp only at inside
      rw [source] at inside
      have listed : y ∈ ver :: ref :: ref :: SPath.subscripts (path.canonical st.canon) := inside
      simp only [List.mem_cons] at listed
      rcases listed with same | same | same | listed
      · rw [same]; exact hasVer
      · rw [same]; exact hasRef
      · rw [same]; exact hasRef
      · exact subs y listed
  rw [nodeContent_congr v n (fun y inside => content_cases v well wellW sub (.inl (each y inside)))
    (fun y inside => tyOf_cases well wellW sub (.inl (each y inside)))]
  obtain ⟨nm, k, t⟩ := n
  cases kind
  unfold rootPart
  cases st.projectionOf root <;> rfl

/-- The bound of a subscript of the place at `path` holds of the length of any value of the
place's type, where the state reads the place of no version; and where it knows the length,
of the length of what the version has there. -/
theorem below_length (laws : StateLaws σ) {derives : State σ → Obligation → Bool} (sound : DerivesSound σ derives)
    {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v)
    (folds : StoresFold a) {root ver i : String} {path : SPath} {base ty : σ.Ty} {z n : Int} {b : Nat} {g : Bool}
    {U : Owned} (subs : path.subscripts.all st.readsVal = true)
    (offset : OperandHolds σ st v i (.owned (.int b g z))) (at_ : st.rootVer root = some ver)
    (typeVer : st.tyOf ver = some base) (pathType : pathTy σ base path = some ty)
    (unread : st.versionRead root path = false) (fits : σ.typed U ty = true) (long : σ.measure ty "len" U = some n)
    (held : st.measureKnown root path "len" = true →
      nodeContent σ v (evalAll σ v st) st.tyOf ⟨"", .val (rootPart st root path ver), ty⟩ = some (.owned U))
    {view : State σ} {len : Term}
    (is_ : ((st.bindMeasured ⟨.root root, path⟩ "len").bind fun (V, t, u) => boundLength σ V t u) = some (view, len))
    (asked : askRel derives (view.bindOperand "the offset" "the offset's version" i).1
      (.cmp .lt (view.bindOperand "the offset" "the offset's version" i).2 len) = []) : z < n := by
  have xname : VersionName st (st.unused "the base read") := versionName_unused laws st [] ⟨by decide, by decide⟩
  have entry : ∀ y, st.unused "the base read" ≠ entryVerName y :=
    madeName_ne_entry (MadeName.unused st (madeName_of (by decide)) [])
  have readW := (readMeasured_wf laws (wellFormed_iff.1 well) (root := root) xname (subscripts_has subs) "len").2.wellFormed
  have named := readMeasured_named laws (readable_of_wf well) xname.new xname.free entry root path "len"
  have type' : (st.tyOf ver).bind (fun t => pathTy σ t path) = some ty := by
    rw [typeVer]
    exact pathType
  have inRange := inTypeRange_of_typed laws fits
  -- The value the length is asked of, under a valuation that gives it `U`.
  obtain ⟨u, node, covered, mem, called, ofType, written, content, same⟩ : ∃ u node,
      CoversUnder σ (st.readMeasured (st.unused "the base read") root path "len") a u ∧
      node ∈ (st.readMeasured (st.unused "the base read") root path "len").nodes ∧
      node.name = (st.readMeasured (st.unused "the base read") root path "len").canon (st.unused "the base read") ∧
      node.ty = ty ∧ (∀ w, node.kind ≠ .val (.lit w)) ∧
      contentIn (evalAll σ u (st.readMeasured (st.unused "the base read") root path "len")) node.name =
        some (.owned U) ∧ evalAll σ u st = evalAll σ v st := by
    cases known : st.measureKnown root path "len" with
    | true =>
      obtain ⟨node, mem, called, ofType, kind⟩ := measured_private laws well (x := st.unused "the base read")
        xname.new xname.free at_ type' unread known
      have content := (holds1_of_node (v := v) readW mem kind (by
        rw [private_content well readW named.spec.sub at_ subs kind, ofType]
        exact held known) (by rw [ofType]; exact inRange)).content
      refine ⟨v, node, readSpec_covers laws well readW named.spec ?_ covers, mem, called, ofType, fun w is_ => ?_,
        content, rfl⟩
      · rw [← called, content]
        rfl
      · rw [kind] at is_
        unfold rootPart at is_
        split at is_ <;> cases is_
    | false =>
      have read : st.readMeasured (st.unused "the base read") root path "len" =
          st.readPlace (st.unused "the base read") root path := by
        unfold State.readMeasured
        rw [ite_eq_left (by rw [known]; simp)]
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
      refine ⟨v.supply batch, node, readSpec_covers laws well readW named.spec ?_ (coversUnder_supply batch fresh covers),
        mem, called, ofType, fun w is_ => ?_, content, evalAll_supply v st batch fresh⟩
      · rw [← called, content]
        rfl
      · rw [kind] at is_
        cases is_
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
  rw [view_, Option.bind_some] at is_
  obtain ⟨content', t, type_, typed⟩ := offset
  have hasI := has_of_content content'
  have apart : i ≠ st.unused "the base read" := by
    intro eq
    have canon_ : st.canon i = st.unused "the base read" := by
      rw [eq]
      exact canon_unaliased xname.free
    rw [canon_, xname.new] at hasI
    cases hasI
  have offset' : OperandHolds σ (st.readMeasured (st.unused "the base read") root path "len") u i
      (.owned (.int b g z)) := by
    refine ⟨?_, t, ?_, typed⟩
    · rw [named.spec.canon i apart, content_cases u well readW named.spec.sub (.inl hasI), same]
      exact content'
    · rw [named.spec.canon i apart, tyOf_cases well readW named.spec.sub (.inl hasI)]
      exact type_
  subst ofType
  exact asked_bound laws sound readW covered folds offset' mem called written content fits long is_ asked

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

/-- A subscript whose bound is derived selects one slot in the value `V` the version has at
its base and in the value `X` the store has there. The offset is below the length of both:
the bound is of any value where the state does not know the length (`below_length`), and
where it does the two have one length. -/
theorem slot_bounded (laws : StateLaws σ) {derives : State σ → Obligation → Bool} (sound : DerivesSound σ derives)
    {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v)
    (folds : StoresFold a) {root ver i : String} {path : SPath} {base ty el : σ.Ty} {z : Int} {b : Nat} {g : Bool}
    {V X : Owned} (whole : path ≠ [] ∨ st.projectionOf root = none) (subs : path.subscripts.all st.readsVal = true)
    (offset : OperandHolds σ st v i (.owned (.int b g z))) (at_ : st.rootVer root = some ver)
    (typeVer : st.tyOf ver = some base) (pathType : pathTy σ base path = some ty) (element : σ.element ty = some el)
    (plain : slotIsOffset σ ty = true) (single : σ.selectsElement ty = true) (typedV : σ.typed V ty = true)
    (typedX : σ.typed X ty = true) (read : st.versionRead root path = true → V = X)
    (known : st.measureKnown root path "len" = true → σ.measure ty "len" V = σ.measure ty "len" X)
    (part : nodeContent σ v (evalAll σ v st) st.tyOf ⟨"", .val (rootPart st root path ver), ty⟩ = some (.owned V))
    (bounded : Bounded derives st root path i) : σ.slot ty V z = σ.slot ty X z := by
  by_cases reads : st.versionRead root path = true
  · rw [read reads]
  have unread : st.versionRead root path = false := by simpa using reads
  obtain ⟨view, len, is_, asked⟩ := bounded
  rw [lengthAt_whole whole] at is_
  have measured := laws.element_len ty el element
  obtain ⟨n, lenV, _⟩ := laws.measure_present ty "len" V typedV measured
  obtain ⟨n', lenX, _⟩ := laws.measure_present ty "len" X typedX measured
  have low : z < n := below_length laws sound well covers folds subs offset at_ typeVer pathType unread typedV lenV
    (fun _ => part) is_ asked
  have low' : z < n' := by
    cases same : st.measureKnown root path "len" with
    | true =>
      have eq := known same
      rw [lenV, lenX] at eq
      cases eq
      exact low
    | false =>
      exact below_length laws sound well covers folds subs offset at_ typeVer pathType unread typedX lenX
        (fun known' => by rw [same] at known'; cases known') is_ asked
  exact slot_offset laws element plain single typedV typedX lenV lenX low low'

end LedAlike

end Kernel

module

public import Whitefoot.DescribeProof.ClauseReads.EntryFree
public import Whitefoot.DescribeProof.ExitReads
public import Whitefoot.StateProof.CallReads
public import Whitefoot.StateProof.Header.Iterations
public import Whitefoot.StateProof.JudgedViews
public import Whitefoot.StateProof.ViewTargets

/-!
# A callee's clauses hold of what a call passes (part L8, #1992)

A caller's judgment derives each requirement and type invariant of the callee
with the call's arguments for its parameters, in a view of the caller's state
that binds the arguments (`callArgView`). The view's frame has what the clauses
read: a bound name holds the argument, and a bound reference is valid and holds
what the caller's state selects for it (`Handed`). So each instance holds in
the view's frame. The callee's frame binds each parameter to what the argument
holds, over the same store, so the clause itself holds there (`handed_holds`).
-/

@[expose] public section


namespace Kernel

namespace EntryFrame

open StateProof ExitProof ClauseReads ClauseRoots RelSubst
open StateProof.Growing (canon_of_has)
open StateProof.Iterations (has_of_content)

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation} {a : ArrivalAt σ}
  {params : List (RootEntry σ.toRelSetting)} {callee : RelFrame σ.toRelSetting}

/-- The callee's frame right after a call hands its arguments over, over the
caller's store: `params` holds what the call passes for each parameter. A
passed reference is valid, holds what a capture of its referent's type gives,
and is what the caller's state selects for it. -/
structure Handed (st : State σ) (info : CallInfo σ) (v : SValuation) (a : ArrivalAt σ)
    (params : List (RootEntry σ.toRelSetting)) (callee : RelFrame σ.toRelSetting) : Prop where
  args : ReturnArgs σ st info v params
  bound : callee.bound = []
  now : callee.now = a.store
  entry : callee.entry = a.store
  only : ∀ x, (callee.lookup x).isSome = true → x ∈ params.map (·.name)
  looks : ∀ e ∈ params, ∃ root, callee.lookup e.name = some { e with root } ∧
    ((σ.referent e.ty).isSome = true → σ.refValid callee.history root = true)
  source : ∀ e ∈ params, ∀ r rty, info.refs.lookup e.name = some r → σ.referent e.ty = some rty →
    st.readsTarget r = true → SelectedSource σ st v a.store r e.held rty
  captured : ∀ e ∈ params, ∀ rty, σ.referent e.ty = some rty →
    ∃ mode q, captureTyped σ rty mode a.store q e.held = true
  counted : ∀ e ∈ params, e.held.counted

/-! ## The arguments -/

/-- What the call passes for a parameter is a value of the state, which holds
the parameter's content and has its type. -/
structure Given (st : State σ) (info : CallInfo σ) (v : SValuation) (e : RootEntry σ.toRelSetting) (y : String) :
    Prop where
  passed : info.passed e.name = some y
  content : contentIn (evalAll σ v st) (st.canon y) = some e.held
  type : st.tyOf (st.canon y) = some e.ty
  typed : typedHeld σ e.held e.ty = true
  kind : (σ.referent e.ty = none ∧ ∃ w, e.held = .owned w) ∨
    ((σ.referent e.ty).isSome = true ∧ info.refs.lookup e.name = some y ∧
      ((∃ p ks, e.held = .ref p ks) ∨ ∃ b es ks, e.held = .range b es ks))

private theorem lookup_mem_keys {β : Type} {x : String} {b : β} {l : List (String × β)} (h : l.lookup x = some b) :
    x ∈ l.map (·.1) := List.mem_map.2 ⟨_, StateProof.mem_of_lookup _ h, rfl⟩

theorem given (formed : info.argumentsFormed st = true) (args : ReturnArgs σ st info v params) :
    params.map (·.name) = info.contract.params ∧ ∀ e ∈ params, ∃ y, Given st info v e y := by
  simp only [CallInfo.argumentsFormed, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, named⟩, -⟩, keys⟩, -⟩, -⟩, each⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := formed
  have keys : (info.values.map (·.1) ++ info.refs.map (·.1)).Nodup := of_decide_eq_true keys
  obtain ⟨same, -, holds⟩ := args
  constructor
  · rw [← beq_iff_eq.1 named, ← same, List.map_map]
    rfl
  · intro e he
    obtain ⟨typed, one⟩ := holds e he
    rcases one with ⟨x, w, passed, owned, content, type⟩ | ⟨r, rty, passed, content, type, referent, shape⟩
    · refine ⟨x, by unfold CallInfo.passed; rw [passed]; rfl, content, type, typed, .inl ⟨?_, w, owned⟩⟩
      have here := List.all_eq_true.1 each (e.name, e.ty) (by rw [← same]; exact List.mem_map.2 ⟨e, he, rfl⟩)
      cases hr : σ.referent e.ty with
      | none => rfl
      | some rty =>
        simp only [hr, Option.isSome_some, ite_true, Option.any_eq_true] at here
        obtain ⟨r, hl, -⟩ := here
        exact absurd (lookup_mem_keys hl) (CallReads.nodup_apart keys _ (lookup_mem_keys passed))
    · have none' : info.values.lookup e.name = none := by
        cases hv : info.values.lookup e.name with
        | none => rfl
        | some x => exact absurd (lookup_mem_keys passed) (CallReads.nodup_apart keys _ (lookup_mem_keys hv))
      exact ⟨r, by unfold CallInfo.passed; rw [none', passed]; rfl, content, type, typed,
        .inr ⟨by rw [referent]; rfl, passed, shape⟩⟩

theorem Given.holds {e : RootEntry σ.toRelSetting} {y : String} (h : Given st info v e y) :
    OperandHolds σ st v y e.held := ⟨h.content, e.ty, h.type, h.typed⟩

/-- An arrival is covered with any history: a state's facts read no referent. -/
theorem covers_history (hw : st.WellFormed = true) (hc : CoversUnder σ st a v) (history : σ.History) :
    CoversUnder σ st { a with history } v :=
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, factsHold_of_agreement hw (fun _ _ => rfl) (fun _ _ h => h)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) hc.2.2.2.2⟩

/-! ## The view's frame -/

/-- A name a clause may read in a frame: its reads reach what the frame holds. -/
def ReadsName (f : RelFrame σ.toRelSetting) (x : String) : Prop :=
  readHolds σ.toRelSetting f (.name x) = true ∧
    ∀ e, f.lookup x = some e → σ.referent e.ty = none → ∃ w, e.held = .owned w

/-- A name a clause may read through at the point, in the frame of a view: its
referent is there, and is the one the view selects. -/
def ReadsThrough (V : State σ) (u : SValuation) (f : RelFrame σ.toRelSetting) (x : String) : Prop :=
  readHolds σ.toRelSetting f (.deref (.name x)) = true ∧
    ∀ use : ReadUse, use.root = x → use.selection = some false → use.available σ f ∧
      ∀ r ver, V.names.lookup x = some r → V.rootVer r = some ver → V.readsTarget ver = true →
        ∃ e ty, f.lookup x = some e ∧ σ.referent e.ty = some ty ∧ SelectedSource σ V u f.now ver e.held ty

/-- A clause with no entry former that reads such names has in the view's frame
what the derivation asks of its reads. -/
theorem clause_reads {V : State σ} {u : SValuation} {f : RelFrame σ.toRelSetting} {Ok : String → Prop} {s : Stated}
    (formals : ∀ r ∈ V.roots, (V.formal? r.1).isSome = true → (u.place r.1).isSome = true)
    (rooted : StatedRooted (ReadsName f) (ReadsThrough V u f) s) (over : StatedOver Ok s) :
    frameReads σ f s.rootReads = true ∧ FrameSources σ V u f s.readUses := by
  refine ⟨List.all_eq_true.2 fun r hr => ?_, formals, fun use hu => ?_⟩
  · obtain ⟨y, ⟨rfl, reads⟩ | ⟨rfl, -, through⟩⟩ := rootReads_plain rooted over r hr
    · exact reads.1
    · exact through.1
  · obtain ⟨named, through⟩ := stated_uses rooted use hu
    cases sel : use.selection with
    | none =>
      refine ⟨?_, fun _ no => by cases no⟩
      unfold ReadUse.available
      rw [sel]
      exact named
    | some atEntry =>
      cases atEntry with
      | true => exact absurd sel (uses_plain over use hu)
      | false =>
        obtain ⟨there, source⟩ := (through (by rw [sel]; rfl)).2 use rfl sel
        refine ⟨there, fun atEntry same r ver hl hv ht => ?_⟩
        cases same
        exact source r ver hl hv ht

section View

variable {V : State σ} {bs : List (String × String)} {root : Root}

/-- A name the view binds to an argument holds in the view's frame what the
callee's parameter holds. -/
theorem bound_lookup (hw : st.WellFormed = true) (h : OperandView st V bs) {n y : String}
    (hb : (n, st.canon y) ∈ bs) {e : RootEntry σ.toRelSetting} (g : Given st info v e y) :
    (viewFrame σ st V v a (fun _ => root) bs).lookup n = some { name := n, root, held := e.held, ty := e.ty } := by
  have has := has_of_content g.content
  exact h.lookup_bound hb ((h.content hw v has).trans g.content) ((h.tyOf hw has).trans g.type)

theorem bound_reads (hw : st.WellFormed = true) (h : OperandView st V bs) {n y : String}
    (hb : (n, st.canon y) ∈ bs) {e : RootEntry σ.toRelSetting} (g : Given st info v e y) :
    ReadsName (viewFrame σ st V v a (fun _ => root) bs) n := by
  have look := bound_lookup (a := a) (root := root) hw h hb g
  refine ⟨holds_root rfl (.inl ⟨_, look⟩), fun e' he plain => ?_⟩
  rw [look] at he
  cases he
  rcases g.kind with ⟨-, w, hw⟩ | ⟨refers, -⟩
  · exact ⟨w, hw⟩
  · have plain : σ.referent e.ty = none := plain
    rw [plain] at refers
    cases refers

theorem bound_through (laws : StateLaws σ)
    (counts : ∀ z : Int, inRange 64 false z = true → σ.typed (.int 64 false z) (σ.int 64 false) = true)
    (hw : st.WellFormed = true) (h : OperandView st V bs) {n y : String} (hb : (n, st.canon y) ∈ bs)
    {e : RootEntry σ.toRelSetting} (g : Given st info v e y) {rty : σ.Ty} (referent : σ.referent e.ty = some rty)
    (valid : σ.refValid a.history root = true) {mode : Option RangeMode} {q : Place}
    (captured : captureTyped σ rty mode a.store q e.held = true) (counted : e.held.counted)
    (source : st.readsTarget y = true → SelectedSource σ st v a.store y e.held rty) :
    ReadsThrough V (viewValuation st V v) (viewFrame σ st V v a (fun _ => root) bs) n := by
  have look := bound_lookup (a := a) (root := root) hw h hb g
  have canon : st.canon (st.canon y) = st.canon y := canon_of_has hw (has_of_content g.content)
  have paths := CallReads.targetsOf_canon canon st.nodes.length
  constructor
  · refine FormsProof.readHolds_deref (e := { name := n, root, held := e.held, ty := e.ty }) (flag := false)
      (by simp [readAt, look, show (viewFrame σ st V v a (fun _ => root) bs).bound = [] from rfl])
      ⟨by show (σ.referent e.ty).isSome = true; rw [referent]; rfl, valid, fun w held => ?_, fun p ks held => ?_⟩
    · have held : e.held = .owned w := held
      rw [held] at captured
      cases captured
    · have held : e.held = .ref p ks := held
      rw [held] at captured
      simp only [captureTyped, Bool.and_eq_true, Option.any_eq_true] at captured
      obtain ⟨⟨-, at_⟩, w, hw, -⟩ := captured
      rw [beq_iff_eq.1 at_] at hw
      show (a.store.get? p).isSome = true
      rw [ownedAt_get hw]
      rfl
  · rintro use rfl sel
    refine ⟨available_captured laws counts sel look valid referent (mode := mode) (q := q) captured counted,
      fun r ver hl hv reads => ⟨_, rty, look, referent, ?_⟩⟩
    obtain ⟨r', ver', ty, h1, h2, h3, -⟩ := h.bound _ hb
    cases h1.symm.trans hl
    cases h2.symm.trans hv
    have has := has_of_content g.content
    rw [h.readsTarget hw h3 has] at reads
    have reads : st.readsTarget y = true := by
      unfold State.readsTarget State.singleTarget State.hasAlternatives at reads ⊢
      rw [paths] at reads
      exact reads
    refine h.selectedSource hw h3 has ?_
    obtain ⟨tg, only, at_⟩ := source reads
    exact ⟨tg, by rw [paths]; exact only, at_⟩

/-- A named constant no binding in scope has the name of is no root of the
view's frame. -/
theorem constant_free (laws : StateLaws σ) (h : OperandView st V bs)
    (apart : st.bindingsApart (st.names.map (·.1)) = true) {x : String} (constant : (σ.constant x).isSome = true) :
    (viewFrame σ st V v a (fun _ => root) bs).lookup x = none := by
  have out : x ∉ bs.map (·.1) := fun mem => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 mem
    rw [Option.isNone_iff_eq_none.1 (madeName_not_const laws (h.made b hb))] at constant
    cases constant
  rw [OperandView.lookup_kept out]
  cases look : (pointFrame σ st v a).lookup x with
  | none => rfl
  | some e =>
    obtain ⟨-, r, ver, -, hl, hv, -⟩ := pointEntry_spec (pointFrame_lookup_some look)
    rw [constant_none_of_bindingsApart apart x (HeaderBinder.name_mem_valueReads
      (List.mem_map.2 ⟨_, StateProof.mem_of_lookup _ hl, rfl⟩) hl hv)] at constant
    cases constant

end View

/-! ## The callee's clauses -/

/-- What the reading of the source says of constants and integers. -/
structure Read (σ : StateSetting) : Prop where
  constants : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none
  counts : ∀ z : Int, inRange 64 false z = true → σ.typed (.int 64 false z) (σ.int 64 false) = true
  integers : ∀ (bits : Nat) (signed : Bool) (z : Int) (ty : σ.Ty), σ.typed (.int bits signed z) ty = true →
    ty = σ.int bits signed
  unmeasured : ∀ (bits : Nat) (signed : Bool) (m : String) (w : Owned), σ.measure (σ.int bits signed) m w = none

/-- The callee's signature `sig` at its entry, as the call `info` has it: the
parameters and the requirements are the same, and the call owes each type
invariant the entry takes. The postconditions may differ: a caller of a close
reads the invariants of the state it hands back beside the declared ones. -/
structure Entered (sig : EntrySig σ) (info : CallInfo σ) : Prop where
  formed : sig.formed = true
  params : sig.params.map (fun p => (p.1, p.2.1)) = info.ctx.params
  named : info.contract.params = sig.contract.params
  requires : info.contract.requires = sig.contract.requires
  required : ∀ x c, (x, c, PlaceKind.requirement) ∈ invariantPositions σ.toRelSetting sig.ctx →
    (x, c, PlaceKind.requirement) ∈ invariantPositions σ.toRelSetting info.ctx

theorem Entered.same {sig : EntrySig σ} (h : Entered sig info) : info.sig.params = sig.params := by
  show (info.ctx.params.map fun (x, ty) => (x, ty, (σ.referent ty).isSome)) = sig.params
  rw [← h.params, List.map_map]
  conv => rhs; rw [← List.map_id sig.params]
  refine List.map_congr_left fun p hp => ?_
  show (p.1, p.2.1, (σ.referent p.2.1).isSome) = p
  rw [((params_apart h.formed).2.2 p hp).2]

/-- The call owes each clause of the entry. -/
theorem Entered.owes {sig : EntrySig σ} (h : Entered sig info) :
    ∀ s ∈ entryClauses σ sig, s ∈ entryClauses σ info.sig := by
  intro s hs
  rcases List.mem_append.1 hs with hs | hs
  · refine List.mem_append_left _ ?_
    show s ∈ info.contract.requires
    rw [h.requires]
    exact hs
  · refine List.mem_append_right _ ?_
    unfold entryInvariants at hs ⊢
    obtain ⟨⟨x, c, k⟩, mem, eq⟩ := List.mem_map.1 hs
    obtain ⟨mem, kind⟩ := List.mem_filter.1 mem
    have kind : k = .requirement := beq_iff_eq.1 kind
    subst kind
    refine List.mem_map.2 ⟨(x, c, .requirement), List.mem_filter.2 ⟨h.required x c mem, rfl⟩, ?_⟩
    rw [h.same]
    exact eq

/-- Each clause of a callee's entry holds in its frame where the caller's
judgment derives what the call owes. -/
theorem handed_holds_at (laws : StateLaws σ) (read : Read σ) {derives : State σ → Obligation → Bool}
    (sound : CallViewSound st info derives) (hw : st.WellFormed = true) (hc : CoversUnder σ st a v) (folds : StoresFold a)
    (stand : ∀ x, (σ.constant x).isSome = true → (a.store.get? ⟨.constant x, []⟩).isSome = true)
    (apart : st.bindingsApart (st.names.map (·.1)) = true) (formed : info.argumentsFormed st = true)
    {sig : EntrySig σ} (entered : Entered sig info)
    (derived : rejectAt (stateDerivation σ derives) (callArgView st info).1 info.site
      (info.owed (callArgView st info).2) = none)
    (h : Handed st info v a params callee) :
    ∀ s ∈ entryClauses σ sig, Holds σ.toRelSetting callee s := by
  intro s hs
  obtain ⟨names, passes⟩ := given formed h.args
  have param : ∀ x ∈ info.contract.params, ∃ e ∈ params, e.name = x := fun x hx => by
    rw [← names] at hx
    exact List.mem_map.1 hx
  -- One root is valid for every bound reference: any passed one's.
  obtain ⟨root, valid⟩ : ∃ root, ∀ e ∈ params, (σ.referent e.ty).isSome = true →
      σ.refValid callee.history root = true := by
    by_cases some' : ∃ e ∈ params, (σ.referent e.ty).isSome = true
    · obtain ⟨e, he, refers⟩ := some'
      obtain ⟨root, -, valid⟩ := h.looks e he
      exact ⟨root, fun _ _ _ => valid refers⟩
    · exact ⟨boundRoot "", fun e he refers => absurd ⟨e, he, refers⟩ some'⟩
  let a' : ArrivalAt σ := { a with history := callee.history }
  have hc' : CoversUnder σ st a' v := covers_history hw hc _
  have folds' : StoresFold a' := constantsInStore_stores folds rfl rfl
  have passed : ∀ x ∈ info.contract.params, ∀ y, info.passed x = some y → ∃ c, OperandHolds σ st v y c := by
    intro x hx y hy
    obtain ⟨e, he, rfl⟩ := param x hx
    obtain ⟨y', g⟩ := passes e he
    cases g.passed.symm.trans hy
    exact ⟨_, g.holds⟩
  obtain ⟨_, _, _, length, _⟩ := callArgView_views hw info fun x hx y hy =>
    (passed x hx y hy).elim fun _ e => has_of_content e.1
  obtain ⟨bs, hV, reads, holds⟩ := required_holds_at laws hw hc' folds' info passed (fun _ => root) sound derived
  generalize (callArgView st info).1 = V at hV reads holds
  generalize (callArgView st info).2 = args at length reads holds
  -- What the term of a parameter reads.
  have term : ∀ x u, (x, u) ∈ info.contract.params.zip args → ∃ e ∈ params, e.name = x ∧ ∃ y,
      Given st info v e y ∧ ReadsValue V bs u (st.canon y) := by
    intro x u mem
    obtain ⟨i, h1, h2⟩ := zip_get mem
    obtain ⟨e, he, rfl⟩ := param x (List.mem_of_getElem? h1)
    obtain ⟨y, g⟩ := passes e he
    exact ⟨e, he, rfl, y, g, reads u e.name (zip_mem h2 h1) y g.passed⟩
  -- A literal is passed only for a value.
  have literal : ∀ {e : RootEntry σ.toRelSetting} {y : String} {b : Nat} {g : Bool} {z : Int} {ty : σ.Ty},
      Given st info v e y → (⟨st.canon y, .val (.lit (.int b g z)), ty⟩ : SNode σ) ∈ V.nodes →
        e.held = .owned (.int b g z) := fun given mem =>
    lit_content hV mem ((hV.content hw v (has_of_content given.content)).trans given.content)
  have constant : ∀ x, (σ.constant x).isSome = true →
      callee.lookup x = none ∧ (viewFrame σ st V v a' (fun _ => root) bs).lookup x = none := by
    refine fun x hx => ⟨?_, constant_free laws hV apart hx⟩
    cases look : callee.lookup x with
    | none => rfl
    | some e =>
      have mem := h.only x (by rw [look]; rfl)
      rw [names] at mem
      have listed : x ∈ sig.params.map (·.1) := by
        have same : sig.params.map (·.1) = info.ctx.params.map (·.1) := by
          rw [← entered.params, List.map_map]
          rfl
        rw [same, ← h.args.1, List.map_map]
        rw [← names] at mem
        exact mem
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 listed
      rw [Option.isNone_iff_eq_none.1 ((params_apart entered.formed).2.2 p hp).1] at hx
      cases hx
  obtain ⟨k, i, owed⟩ := clause_owed (args := args) (entered.owes s hs)
  have over := entryClause_over entered.formed s hs
  rw [← entered.named] at over
  have rooted := entry_rooted laws read.constants entered.formed s hs
  have carries : ClauseRoots.Carries (EntryName σ sig) (EntryReference σ sig)
      (ReadsName (viewFrame σ st V v a' (fun _ => root) bs))
      (ReadsThrough V (viewValuation st V v) (viewFrame σ st V v a' (fun _ => root) bs))
      (info.contract.params.zip args) := by
    intro x
    cases look : List.lookup x (info.contract.params.zip args) with
    | some u =>
      rw [img_some look]
      obtain ⟨e, he, rfl, y, g, ⟨n, rfl, hb⟩ | ⟨b, sg, z, ty, rfl, hn⟩⟩ := term x u (RelSubst.mem_of_lookup look)
      · refine ⟨fun _ => .inr (bound_reads hw hV hb g), ?_⟩
        rintro ⟨ty, mem⟩ x' hx'
        cases Option.some.inj hx'
        rw [← entered.same] at mem
        obtain ⟨⟨x0, ty0⟩, mem0, same⟩ := List.mem_map.1 mem
        simp only [Prod.mk.injEq] at same
        obtain ⟨rfl, rfl, refers⟩ := same
        rcases g.kind with ⟨plain, -⟩ | ⟨refers', refs, -⟩
        · -- The parameter's type is the entry's, by the names' being apart.
          rw [← h.args.1] at mem0
          obtain ⟨e0, he0, same0⟩ := List.mem_map.1 mem0
          simp only [Prod.mk.injEq] at same0
          have nodup : (params.map (·.name)).Nodup := (List.nodup_cons.1 h.args.2.1).2
          have one : e0 = e := eq_of_name (·.name) nodup he0 he same0.1
          rw [← same0.2, one, plain] at refers
          cases refers
        · obtain ⟨rty, referent⟩ := Option.isSome_iff_exists.1 refers'
          obtain ⟨mode, q, captured⟩ := h.captured e he rty referent
          exact bound_through laws read.counts hw hV hb g referent (valid e he refers') captured (h.counted e he)
            (h.source e he y rty refs referent)
      · exact ⟨fun _ => trivial, fun _ _ no => by cases no⟩
    | none =>
      rw [img_none look]
      have out : x ∉ info.contract.params := by
        have := not_mem_of_lookup_none look
        rwa [fst_zip _ _ length.symm] at this
      have unlisted : ∀ ty r, (x, ty, r) ∉ sig.params := fun ty r mem => by
        rw [← entered.same] at mem
        obtain ⟨⟨x0, ty0⟩, mem0, same⟩ := List.mem_map.1 mem
        simp only [Prod.mk.injEq] at same
        obtain ⟨rfl, -⟩ := same
        rw [← h.args.1] at mem0
        obtain ⟨e0, he0, same0⟩ := List.mem_map.1 mem0
        simp only [Prod.mk.injEq] at same0
        exact out (by rw [← names]; exact List.mem_map.2 ⟨e0, he0, same0.1⟩)
      refine ⟨fun named => .inr ?_, fun ⟨ty, mem⟩ => absurd mem (unlisted ty true)⟩
      rcases named with ⟨ty, r, mem⟩ | hx
      · exact absurd mem (unlisted ty r)
      · obtain ⟨⟨ty, k⟩, hk⟩ := Option.isSome_iff_exists.1 hx
        refine ⟨holds_root rfl (.inr ⟨ty, k, hk, stand x hx⟩), fun e he => ?_⟩
        rw [(constant x hx).2] at he
        cases he
  have instance' : StatedOver (fun _ => True) (s.substMany (info.contract.params.zip args)) := by
    refine CarriedOwed.statedOver_subst (fun x _ => ⟨?_, fun _ _ => trivial⟩) s over
    cases look : List.lookup x (info.contract.params.zip args) with
    | none => rw [img_none look]; trivial
    | some u =>
      rw [img_some look]
      obtain ⟨-, -, -, -, -, ⟨n, rfl, -⟩ | ⟨b, sg, z, ty, rfl, -⟩⟩ := term x u (RelSubst.mem_of_lookup look) <;>
        trivial
  obtain ⟨there, sources⟩ := clause_reads (hV.formals hc') (rooted_subst carries s rooted) instance'
  have inst : Holds σ.toRelSetting (viewFrame σ st V v a' (fun _ => root) bs)
      (s.substMany (info.contract.params.zip args)) := holds _ owed there sources
  have ints : IntRootsUnmeasured callee := by
    intro x e' b sg z look held m b' sg'
    have mem := h.only x (by rw [look]; rfl)
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 mem
    obtain ⟨root', look', -⟩ := h.looks e he
    cases look.symm.trans look'
    obtain ⟨y, g⟩ := passes e he
    have typed := g.typed
    have held : e.held = .owned (.int b sg z) := held
    rw [held] at typed
    show σ.measure e.ty m _ = none
    rw [read.integers b sg z e.ty (typedHeld_owned typed)]
    exact read.unmeasured b sg m _
  refine stated_call ints ⟨length.symm, h.bound, rfl, h.now, h.entry, fun x hx => ?_, constant, fun x u mem => ?_⟩ s
    over inst
  · have := h.only x hx
    rwa [names] at this
  · obtain ⟨e, he, rfl, y, g, reads⟩ := term x u mem
    obtain ⟨root', look, valid'⟩ := h.looks e he
    refine ⟨by rcases reads with ⟨n, rfl, -⟩ | ⟨b, sg, z, ty, rfl, -⟩ <;> rfl, _, look, ?_, ?_⟩
    · rcases reads with ⟨n, rfl, hb⟩ | ⟨b, sg, z, ty, rfl, hn⟩
      · simp [typeOf, RelFrame.tyOf, show (viewFrame σ st V v a' (fun _ => root) bs).bound = [] from rfl,
          bound_lookup (a := a') (root := root) hw hV hb g]
      · have held := literal g hn
        have typed := g.typed
        rw [held] at typed
        show some (σ.int b sg) = some e.ty
        rw [read.integers b sg z e.ty (typedHeld_owned typed)]
    · rcases g.kind with ⟨-, w, held⟩ | ⟨refers, -, shape⟩
      · refine .inl ⟨w, held, ?_⟩
        have has := has_of_content g.content
        exact (reads.holds hV ((hV.content hw v has).trans (g.content.trans (congrArg some held)))
          ((hV.tyOf hw has).trans g.type)).value
      · rcases reads with ⟨n, rfl, hb⟩ | ⟨b, sg, z, ty, rfl, hn⟩
        · refine .inr ⟨e.held, n, _, rfl, bound_lookup (a := a') (root := root) hw hV hb g, rfl, rfl, shape, ?_⟩
          show σ.refValid callee.history root = σ.refValid callee.history root'
          rw [valid e he refers, valid' refers]
        · rw [literal g hn] at shape
          rcases shape with ⟨_, _, no⟩ | ⟨_, _, _, no⟩ <;> cases no

theorem handed_holds (laws : StateLaws σ) (read : Read σ) {derives : State σ → Obligation → Bool}
    (sound : DerivesSound σ derives) (hw : st.WellFormed = true) (hc : CoversUnder σ st a v) (folds : StoresFold a)
    (stand : ∀ x, (σ.constant x).isSome = true → (a.store.get? ⟨.constant x, []⟩).isSome = true)
    (apart : st.bindingsApart (st.names.map (·.1)) = true) (formed : info.argumentsFormed st = true)
    {sig : EntrySig σ} (entered : Entered sig info)
    (derived : rejectAt (stateDerivation σ derives) (callArgView st info).1 info.site
      (info.owed (callArgView st info).2) = none)
    (h : Handed st info v a params callee) :
    ∀ s ∈ entryClauses σ sig, Holds σ.toRelSetting callee s := by
  exact handed_holds_at laws read sound.at_call hw hc folds stand apart formed entered derived h

end EntryFrame

end Kernel

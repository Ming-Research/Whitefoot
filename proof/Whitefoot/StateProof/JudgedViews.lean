module

public import Whitefoot.DescribeStatements.Common
public import Whitefoot.StateProof.DomainAtom
public import Whitefoot.StateProof.Header.Iterations
public import Whitefoot.StateProof.OperandViews

/-!
# What the judgments that bind operands say of them

Each judgment of acceptance that asks a relation of operands binds them first
(`OperandViews.lean`). This file gives what it says where it refuses nothing,
at an arrival the state covers and operands that hold values of their types:

- of an operation, that its Domain does not fail (`judged_occurrence`);
- of a subscript of a run and of a run's endpoints, the comparison asked, of
  the elements the reference holds (`asked_length`, `asked_two`);
- of a call and of a type invariant, that the obligations hold in the frame of
  the view (`required_holds`, `carried_holds`).
-/

@[expose] public section


namespace Kernel

open StateProof StateProof.Growing StateProof.Iterations

variable {σ : StateSetting}

/-! ## Lists -/

theorem zip_mem {α β : Type} {l : List α} {r : List β} {i : Nat} {a : α} {b : β} (h1 : l[i]? = some a)
    (h2 : r[i]? = some b) : (a, b) ∈ l.zip r :=
  List.mem_of_getElem? (i := i) (List.getElem?_zip_eq_some.2 ⟨h1, h2⟩)

theorem zip_get {α β : Type} {l : List α} {r : List β} {a : α} {b : β} (h : (a, b) ∈ l.zip r) :
    ∃ i : Nat, l[i]? = some a ∧ r[i]? = some b := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h
  exact ⟨i, List.getElem?_zip_eq_some.1 hi⟩

theorem get_of_length {α β : Type} {l : List α} {r : List β} (h : l.length = r.length) {i : Nat} {a : α}
    (ha : l[i]? = some a) : ∃ b, r[i]? = some b := by
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.1 ha
  exact ⟨r[i]'(h ▸ hi), List.getElem?_eq_getElem (h ▸ hi)⟩

theorem mapM_get {α β : Type} {g : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM g = some r →
    ∀ {i : Nat} {b : β}, r[i]? = some b → ∃ a, l[i]? = some a ∧ g a = some b
  | [], r, h, i, b, hb => by
    have e : r = [] := by simpa using h.symm
    subst e
    simp at hb
  | a :: l, r, h, i, b, hb => by
    obtain ⟨c, r', rfl, hc, hl⟩ := DomainAtom.mapM_cons_some h
    cases i with
    | zero =>
      have e : c = b := by simpa using hb
      exact ⟨a, rfl, e ▸ hc⟩
    | succ i =>
      obtain ⟨a', ha, hg⟩ := mapM_get hl (i := i) (b := b) (by simpa using hb)
      exact ⟨a', by simpa using ha, hg⟩

theorem map_eq_of_zip {α β γ : Type} {f : α → γ} {g : β → γ} : ∀ {l : List α} {r : List β}, l.length = r.length →
    (∀ a b, (a, b) ∈ l.zip r → f a = g b) → l.map f = r.map g
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l, b :: r, h, e => by
    rw [List.map_cons, List.map_cons, e a b (by simp), map_eq_of_zip (by simpa using h) fun a' b' hm =>
      e a' b' (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hm)]

theorem lookup_key {β : Type} {x : String} : ∀ {m : List (String × β)}, x ∈ m.map (·.1) →
    ∃ b, m.lookup x = some b ∧ (x, b) ∈ m
  | [], h => by simp at h
  | (y, b) :: m, h => by
    by_cases e : x = y
    · subst e
      exact ⟨b, by simp [List.lookup], List.mem_cons_self⟩
    · have hb : (x == y) = false := by simpa using e
      obtain ⟨c, h1, h2⟩ := lookup_key (m := m) (by simpa [e] using h)
      exact ⟨c, by simp only [List.lookup, hb]; exact h1, List.mem_cons_of_mem _ h2⟩

/-! ## The reads of a relation over named terms -/

/-- A list of the parts of terms and relations, such as their reads, that an
arithmetic term, a comparison and a query's operands have from their own
parts. -/
structure PartsOf (α : Type) where
  term : Term → List α
  terms : Terms → List α
  rel : Rel → List α
  lit : ∀ b s z, term (.lit b s z) = []
  add : ∀ a b, term (.add a b) = term a ++ term b
  sub : ∀ a b, term (.sub a b) = term a ++ term b
  mul : ∀ a b, term (.mul a b) = term a ++ term b
  nil : terms .nil = []
  cons : ∀ t ts, terms (.cons t ts) = term t ++ terms ts
  cmp : ∀ op a b, rel (.cmp op a b) = term a ++ term b
  defined : ∀ q a b, rel (.defined q a b) = term a ++ term b
  truth2 : ∀ op a b, rel (.truth2 op a b) = rel a ++ rel b
  query : ∀ q tys ts, rel (.bare (.row q tys ts)) = terms ts

/-- The reads of terms and relations. -/
def readParts : PartsOf Term where
  term := Term.reads
  terms ts := Terms.formedReads (Terms.normAt ts)
  rel := Rel.reads
  lit _ _ _ := rfl
  add _ _ := rfl
  sub _ _ := rfl
  mul _ _ := rfl
  nil := rfl
  cons _ _ := rfl
  cmp _ _ _ := rfl
  defined _ _ _ := rfl
  truth2 _ _ _ := rfl
  query _ _ _ := rfl

/-- What they read through (`ReadUse`). -/
def useParts : PartsOf ReadUse where
  term := Term.readUses []
  terms ts := Terms.usesIn [] (Terms.normAt ts)
  rel := Rel.readUses []
  lit _ _ _ := rfl
  add _ _ := rfl
  sub _ _ := rfl
  mul _ _ := rfl
  nil := rfl
  cons _ _ := rfl
  cmp _ _ _ := rfl
  defined _ _ _ := rfl
  truth2 _ _ _ := rfl
  query _ _ _ := rfl

theorem PartsOf.append {α β : Type} {m : List β} {f : β → List α} {l r : List α}
    (hl : ∀ u ∈ l, ∃ p ∈ m, u ∈ f p) (hr : ∀ u ∈ r, ∃ p ∈ m, u ∈ f p) : ∀ u ∈ l ++ r, ∃ p ∈ m, u ∈ f p :=
  fun u hu => (List.mem_append.1 hu).elim (hl u) (hr u)

theorem PartsOf.over_term {α : Type} (P : PartsOf α) (m : List (String × Term)) : ∀ (t : Term),
    t.overNames (m.map (·.1)) = true → ∀ u ∈ P.term (t.substMany m), ∃ p ∈ m, u ∈ P.term p.2
  | .lit b s z, _, u, hu => by
    have e : (Term.lit b s z).substMany m = .lit b s z := by simp only [Term.substMany]
    rw [e, P.lit] at hu
    cases hu
  | .name x, h, u, hu => by
    obtain ⟨t, h1, h2⟩ := lookup_key (m := m) (x := x) (by simpa [Term.overNames] using h)
    have e : (Term.name x).substMany m = t := by simp only [Term.substMany, h1]
    rw [e] at hu
    exact ⟨_, h2, hu⟩
  | .add a b, h, u, hu => by
    simp only [Term.overNames, Bool.and_eq_true] at h
    rw [show (Term.add a b).substMany m = .add (a.substMany m) (b.substMany m) from rfl, P.add] at hu
    exact PartsOf.append (P.over_term m a h.1) (P.over_term m b h.2) u hu
  | .sub a b, h, u, hu => by
    simp only [Term.overNames, Bool.and_eq_true] at h
    rw [show (Term.sub a b).substMany m = .sub (a.substMany m) (b.substMany m) from rfl, P.sub] at hu
    exact PartsOf.append (P.over_term m a h.1) (P.over_term m b h.2) u hu
  | .mul a b, h, u, hu => by
    simp only [Term.overNames, Bool.and_eq_true] at h
    rw [show (Term.mul a b).substMany m = .mul (a.substMany m) (b.substMany m) from rfl, P.mul] at hu
    exact PartsOf.append (P.over_term m a h.1) (P.over_term m b h.2) u hu
  | .entry _, h, _, _ => by simp [Term.overNames] at h
  | .field _ _, h, _, _ => by simp [Term.overNames] at h
  | .payload _ _ _, h, _, _ => by simp [Term.overNames] at h
  | .deref _, h, _, _ => by simp [Term.overNames] at h
  | .index _ _, h, _, _ => by simp [Term.overNames] at h
  | .measure _ _, h, _, _ => by simp [Term.overNames] at h
  | .row _ _ _, h, _, _ => by simp [Term.overNames] at h

theorem PartsOf.over_rel {α : Type} (P : PartsOf α) (m : List (String × Term)) : ∀ (r : Rel),
    r.overNames (m.map (·.1)) = true → ∀ u ∈ P.rel (r.substMany m), ∃ p ∈ m, u ∈ P.term p.2 := by
  intro r
  induction r with
  | cmp op a b =>
    intro h u hu
    simp only [Rel.overNames, Bool.and_eq_true] at h
    rw [show (Rel.cmp op a b).substMany m = .cmp op (a.substMany m) (b.substMany m) from rfl, P.cmp] at hu
    exact PartsOf.append (P.over_term m a h.1) (P.over_term m b h.2) u hu
  | truth2 op p q ihp ihq =>
    intro h u hu
    simp only [Rel.overNames, Bool.and_eq_true] at h
    rw [show (Rel.truth2 op p q).substMany m = .truth2 op (p.substMany m) (q.substMany m) from rfl, P.truth2] at hu
    exact PartsOf.append (ihp h.1) (ihq h.2) u hu
  | _ => intro h; simp [Rel.overNames] at h

/-! ## Views the judgments make -/

/-- Whether a text is a name a view makes. -/
def madeName (s : String) : Bool :=
  match s.toList with
  | c :: t => decide (c ≠ 'e') && t.contains ' '
  | [] => false

theorem madeName_of {s : String} (h : madeName s = true) : MadeName s := by
  unfold madeName at h
  split at h
  · rename_i c t hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨c, t, hs, h.1, by simpa using h.2⟩
  · cases h

/-- The machine roots `viewFrame` takes, where no read goes through a bound
reference. -/
def boundRoot (x : String) : Root := .binding ([], 0) x

/-- A view describes its frame where what it binds are values of their
types. -/
theorem view_models (hl : StateLaws σ) {st V : State σ} (hw : st.WellFormed = true) {a : ArrivalAt σ}
    {v : SValuation} (hc : CoversUnder σ st a v) (folds : StoresFold a) {bs : List (String × String)}
    (h : OperandView st V bs) (typed : BoundTyped σ st V v bs) (root : String → Root) :
    FrameDescribed σ V (viewFrame σ st V v a root bs) (viewValuation st V v) :=
  ⟨(viewsDescribe σ st V bs a v root hl hw hc h typed).1, h.formals hc, constantsInStore_stores folds rfl rfl⟩

/-- What a derivation gives in a view holds in the view's frame, where the
frame holds what it reads, and each reference it reads through points where the
view records. -/
theorem view_derives (hl : StateLaws σ) {derives : State σ → Obligation → Bool} (sound : DerivesSound σ derives)
    {st V : State σ} (hw : st.WellFormed = true) {a : ArrivalAt σ} {v : SValuation} (hc : CoversUnder σ st a v)
    (folds : StoresFold a) {bs : List (String × String)} (h : OperandView st V bs) (typed : BoundTyped σ st V v bs)
    (root : String → Root) {o : Obligation} (hd : derives V o = true)
    (hr : frameReads σ (viewFrame σ st V v a root bs) o.rootReads = true)
    (hs : FrameSources σ V (viewValuation st V v) (viewFrame σ st V v a root bs) o.readUses) :
    ObligationHolds σ.toRelSetting (viewFrame σ st V v a root bs) o :=
  have d := view_models hl hw hc folds h typed root
  sound V o _ _ hd d.models hr hs d.constants

theorem firstRefused_nil {derives : State σ → Obligation → Bool} {asked : Obligation → State σ}
    {os : List Obligation} (h : firstRefused derives asked os = []) : ∀ o ∈ os, derives (asked o) o = true := by
  intro o ho
  unfold firstRefused at h
  cases hf : os.find? fun o => !derives (asked o) o with
  | some x => rw [hf] at h; cases h
  | none =>
    have h1 := List.find?_eq_none.1 hf o ho
    simpa using h1

/-! ### Operands -/

theorem madeName_operand (i : Nat) : MadeName s!"operand {i}" ∧ MadeName s!"operand version {i}" := by
  have h1 : MadeName "operand " := madeName_of (by decide)
  have h2 : MadeName "operand version " := madeName_of (by decide)
  constructor
  · first
      | exact h1.append _
      | exact (h1.append _).append _
  · first
      | exact h2.append _
      | exact (h2.append _).append _

/-- The bindings of an occurrence's operands are a view, and each of its terms
reads its operand. -/
theorem bindOperands_views {st : State σ} (hw : st.WellFormed = true) : ∀ (l : List (String × Nat)),
    (∀ p ∈ l, st.has (st.canon p.1) = true) → ∀ (r : State σ × List Term),
    r = l.foldr (fun (x, i) (acc : State σ × List Term) =>
      let (view, t) := acc.1.bindOperand s!"operand {i}" s!"operand version {i}" x
      (view, t :: acc.2)) (st, []) →
    ∃ bs, OperandView st r.1 bs ∧ (∀ b ∈ bs, ∃ p ∈ l, b.2 = st.canon p.1) ∧ r.2.length = l.length ∧
      ∀ t p, (t, p) ∈ r.2.zip l → ReadsValue r.1 bs t (st.canon p.1)
  | [], _, r, hr => by
    subst hr
    exact ⟨[], OperandView.refl hw, (fun _ h => by cases h), rfl, fun _ _ h => by cases h⟩
  | (x, i) :: l, hx, r, hr => by
    obtain ⟨bs, hv, only, len, reads⟩ := bindOperands_views hw l (fun p hp => hx p (List.mem_cons_of_mem _ hp)) _ rfl
    rw [List.foldr_cons] at hr
    generalize l.foldr (fun (x, i) (acc : State σ × List Term) =>
      let (view, t) := acc.1.bindOperand s!"operand {i}" s!"operand version {i}" x
      (view, t :: acc.2)) (st, []) = q at hv only len reads hr
    obtain ⟨bs', hv', grows, read⟩ := bindOperandViews σ st q.1 bs _ _ x hv (madeName_operand i).1
      (madeName_operand i).2 (by rw [hv.canon]; exact hv.has (hx _ List.mem_cons_self))
    have hr1 : r.1 = (q.1.bindOperand s!"operand {i}" s!"operand version {i}" x).1 := by rw [hr]
    have hr2 : r.2 = (q.1.bindOperand s!"operand {i}" s!"operand version {i}" x).2 :: q.2 := by rw [hr]
    rw [hr1, hr2]
    refine ⟨bs', hv', fun b hb => ?_, by simp [len], fun t p hp => ?_⟩
    · rcases grows.only b hb with hb | hb
      · obtain ⟨p, hp, e⟩ := only b hb
        exact ⟨p, List.mem_cons_of_mem _ hp, e⟩
      · exact ⟨_, List.mem_cons_self, by simpa using hb⟩
    · rw [List.zip_cons_cons] at hp
      rcases List.mem_cons.1 hp with e | hp
      · cases e
        exact read
      · exact (reads t p hp).mono grows

/-- An operand's content and type in the state are those in a view. -/
theorem holds_in_view {st V : State σ} {bs : List (String × String)} (hw : st.WellFormed = true)
    (h : OperandView st V bs) {v : SValuation} {x : String} {c : Held} (hx : OperandHolds σ st v x c) :
    contentIn (viewContents σ st V v) (st.canon x) = some c ∧ st.has (st.canon x) = true ∧
      ∃ ty, V.tyOf (st.canon x) = some ty ∧ st.tyOf (st.canon x) = some ty ∧ typedHeld σ c ty = true := by
  obtain ⟨hc, ty, ht, typed⟩ := hx
  have hh := has_of_content hc
  exact ⟨by rw [h.content hw v hh]; exact hc, hh, ty, by rw [h.tyOf hw hh]; exact ht, ht, typed⟩

theorem typedHeld_owned {w : Owned} {ty : σ.Ty} (h : typedHeld σ (.owned w) ty = true) : σ.typed w ty = true := by
  unfold typedHeld at h
  exact (Bool.and_eq_true _ _ ▸ h).2

/-! ### The length of a run -/

/-- The reference a base's captured length is taken of. -/
def PathBase.captured (st : State σ) : PathBase → Option String
  | .through ref => some ref
  | .root r => st.projectionOf r

/-- The length of a base that starts in a run is the value of its reference
that `State.lengthNode` gives, bound. -/
theorem lengthAt_run {st : State σ} {base : PathBase} (hs : st.startsInRun base = true) {r : State σ × Term}
    (h : st.lengthAt ⟨base, []⟩ = some r) : ∃ ref, base.captured st = some ref ∧
      r = (st.lengthNode ref).1.bindOperand "the length" "the length's version" (st.lengthNode ref).2 := by
  have hs' : (base.captured st).any (fun ref =>
      (st.targetsOf st.nodes.length ref).any (·.capture.isRun)) = true := by
    cases base <;> exact hs
  obtain ⟨ref, href, hrun⟩ := (Option.any_eq_true _ _).1 hs'
  refine ⟨ref, href, ?_⟩
  obtain ⟨t, ht, hr⟩ := List.any_eq_true.1 hrun
  have h1 : (st.targetsOf st.nodes.length ref).isEmpty = false := by
    cases he : st.targetsOf st.nodes.length ref with
    | nil => rw [he] at ht; cases ht
    | cons _ _ => rfl
  have h2 : (st.targetsOf st.nodes.length ref).all (fun t => !t.capture.isRun) = false := by
    cases ha : (st.targetsOf st.nodes.length ref).all (fun t => !t.capture.isRun) with
    | false => rfl
    | true =>
      have := List.all_eq_true.1 ha t ht
      rw [hr] at this
      cases this
  have key : st.lengthAt ⟨base, []⟩ =
      if (st.targetsOf st.nodes.length ref).all (·.capture.isRun) = true then
        some ((st.lengthNode ref).1.bindOperand "the length" "the length's version" (st.lengthNode ref).2)
      else none := by
    cases base with
    | through ref' =>
      obtain rfl : ref' = ref := Option.some.inj href
      unfold State.lengthAt
      dsimp only
      rw [h1, h2]
      cases (st.targetsOf st.nodes.length ref').all (·.capture.isRun) <;> rfl
    | root x =>
      have hp : st.projectionOf x = some ref := href
      unfold State.lengthAt
      dsimp only
      rw [hp]
      dsimp only
      rw [h1, h2]
      cases (st.targetsOf st.nodes.length ref).all (·.capture.isRun) <;> rfl
  rw [key] at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

/-- The run a base's elements are in is the content of the reference its
length is taken of. -/
theorem runElements_captured {st : State σ} (hw : st.WellFormed = true) {v : SValuation} {base : PathBase}
    {ref : String} (hr : base.captured st = some ref) {es : List Place}
    (h : runElements st (evalAll σ v st) base = some es) :
    ∃ b ks, contentIn (evalAll σ v st) (st.canon ref) = some (.range b es ks) := by
  cases base with
  | through ref' =>
    cases hr
    unfold runElements at h
    dsimp only at h
    split at h
    · rename_i b es' ks hc
      cases h
      exact ⟨b, ks, hc⟩
    · cases h
  | root x =>
    have hp : st.projectionOf x = some ref := hr
    unfold runElements at h
    dsimp only at h
    unfold State.projectionOf at hp
    cases hf : st.formal? x with
    | none => rw [hf] at h; cases h
    | some d =>
      rw [hf] at h hp
      have e : d.capture = ref := by
        simp only [Option.bind_eq_bind, Option.bind_some, guard] at hp
        split at hp
        · simpa using hp
        · cases hp
      dsimp only [Option.bind] at h
      split at h
      · rename_i b es' ks hc
        cases h
        rw [← e, canon_of_has hw (has_of_content hc)]
        exact ⟨b, ks, hc⟩
      · cases h

/-- The value of a length in a view is the number of elements the reference
holds, where a `u64` has that number. -/
theorem length_content {st V : State σ} {bs : List (String × String)} (hw : st.WellFormed = true)
    (h : OperandView st V bs) {v : SValuation} {x ref : String} {ty : σ.Ty}
    (hn : (⟨x, .val (.extent ref), ty⟩ : SNode σ) ∈ V.nodes) {b : RunBase} {es ks : List Place}
    (hc : contentIn (evalAll σ v st) ref = some (.range b es ks))
    (hr : inTypeRange σ (.owned (.int 64 false (Int.ofNat es.length))) ty = true) :
    contentIn (viewContents σ st V v) x = some (.owned (.int 64 false (Int.ofNat es.length))) := by
  have h1 := fold_content (viewValuation st V v) V.tyOf V.nodes h.distinct h.older _ hn
  have h2 : contentIn (viewContents σ st V v) x =
      Option.filter (fun c => inTypeRange σ c ty) (nodeContent σ (viewValuation st V v) (viewContents σ st V v)
        V.tyOf ⟨x, .val (.extent ref), ty⟩) := h1
  have h3 : contentIn (viewContents σ st V v) ref = some (.range b es ks) := by
    rw [h.content hw v (has_of_content hc)]
    exact hc
  rw [h2]
  simp only [nodeContent, h3, derefStep]
  exact Option.filter_eq_some_iff.2 ⟨rfl, hr⟩

/-! ## What a judgment says of the operands -/

/-- A comparison of two operands asked in a view of both holds of their
values. -/
theorem asked_two (hl : StateLaws σ) {derives : State σ → Obligation → Bool} (sound : DerivesSound σ derives)
    {st : State σ} (hw : st.WellFormed = true) {a : ArrivalAt σ} {v : SValuation} (hc : CoversUnder σ st a v)
    (folds : StoresFold a) {op : Cmp} {x y root ver root' ver' : String} {b b' : Nat} {g g' : Bool} {m n : Int}
    (hx : OperandHolds σ st v x (.owned (.int b g m))) (hy : OperandHolds σ st v y (.owned (.int b' g' n)))
    (h1 : MadeName root) (h2 : MadeName ver) (h3 : MadeName root') (h4 : MadeName ver')
    (h : askRel derives ((st.bindOperand root ver x).1.bindOperand root' ver' y).1
      (.cmp op (st.bindOperand root ver x).2 ((st.bindOperand root ver x).1.bindOperand root' ver' y).2) = []) :
    op.eval m n = true := by
  have hV0 := OperandView.refl (σ := σ) hw
  obtain ⟨_, hhx, _⟩ := holds_in_view hw hV0 hx
  obtain ⟨_, hhy, _⟩ := holds_in_view hw hV0 hy
  obtain ⟨bs1, hV1, g1, r1⟩ := bindOperandViews σ st st [] root ver x hV0 h1 h2 hhx
  obtain ⟨bs2, hV2, g2, r2⟩ := bindOperandViews σ st _ bs1 root' ver' y hV1 h3 h4
    (by rw [hV1.canon]; exact hV1.has hhy)
  obtain ⟨cx, _, tx, htx, _, typx⟩ := holds_in_view hw hV2 hx
  obtain ⟨cy, _, ty, hty, _, typy⟩ := holds_in_view hw hV2 hy
  have typed : BoundTyped σ st ((st.bindOperand root ver x).1.bindOperand root' ver' y).1 v bs2 := by
    intro e he c t hct ht
    have : e.2 = st.canon x ∨ e.2 = st.canon y := by
      rcases g2.only e he with he | he
      · rcases g1.only e he with he | he
        · cases he
        · exact .inl (by simpa using he)
      · exact .inr (by simpa using he)
    rcases this with e' | e'
    · rw [e'] at hct ht
      rw [cx] at hct; rw [htx] at ht
      cases hct; cases ht
      exact typx
    · rw [e'] at hct ht
      rw [cy] at hct; rw [hty] at ht
      cases hct; cases ht
      exact typy
  exact asked_cmp sound (view_models hl hw hc folds hV2 typed boundRoot)
    ((r1.mono g2).holds hV2 cx htx) (r2.holds hV2 cy hty) h

/-- A comparison of an operand with the length of a run, asked in a view of
both, holds of the operand's value and the number of elements the reference
holds, where that is at most the operand's value. -/
theorem asked_length (hl : StateLaws σ) {derives : State σ → Obligation → Bool} (sound : DerivesSound σ derives)
    (lengths : ∀ (n : Nat) (z : Int) (ty : σ.Ty), σ.typed (.int 64 false z) ty = true → (n : Int) ≤ z →
      typedHeld σ (.owned (.int 64 false n)) (σ.int 64 false) = true)
    {st : State σ} (hw : st.WellFormed = true) {a : ArrivalAt σ} {v : SValuation} (hc : CoversUnder σ st a v)
    (folds : StoresFold a) {op : Cmp} {ref x root ver : String} {b : RunBase} {es ks : List Place} {z : Int}
    (hr : contentIn (evalAll σ v st) (st.canon ref) = some (.range b es ks))
    (hx : OperandHolds σ st v x (.owned (.int 64 false z))) (hle : (es.length : Int) ≤ z)
    (h1 : MadeName root) (h2 : MadeName ver) {r : State σ × Term}
    (e : r = (st.lengthNode ref).1.bindOperand "the length" "the length's version" (st.lengthNode ref).2)
    (h : askRel derives (r.1.bindOperand root ver x).1 (.cmp op (r.1.bindOperand root ver x).2 r.2) = []) :
    op.eval z es.length = true := by
  subst e
  have hV0 := OperandView.refl (σ := σ) hw
  obtain ⟨_, hhx, t0, _, _, typ0⟩ := holds_in_view hw hV0 hx
  have typn := lengths es.length z t0 (typedHeld_owned typ0) hle
  obtain ⟨hV1, _⟩ := lengthNodeViews σ st st [] ref hV0 (has_of_content hr)
  have hn := lengthNode_mem hl st ref
  have hhn := has_of_mem hn
  have hcn := hV1.unaliased _ hhn
  have hcn' : st.canon (st.lengthNode ref).2 = (st.lengthNode ref).2 := by rw [← hV1.canon]; exact hcn
  obtain ⟨bs2, hV2, g2, r2⟩ := bindOperandViews σ st _ [] "the length" "the length's version"
    (st.lengthNode ref).2 hV1 (madeName_of (by decide)) (madeName_of (by decide)) (by rw [hcn]; exact hhn)
  rw [hcn'] at g2 r2
  obtain ⟨bs3, hV3, g3, r3⟩ := bindOperandViews σ st _ bs2 root ver x hV2 h1 h2
    (by rw [hV2.canon]; exact hV2.has hhx)
  have hn3 := g3.nodes _ (g2.nodes _ hn)
  have cn := length_content hw hV3 (v := v) hn3 hr (by
    unfold typedHeld at typn
    exact (Bool.and_eq_true _ _ ▸ typn).1)
  have tn : State.tyOf _ (st.lengthNode ref).2 = some (σ.int 64 false) := tyOf_of_mem hV3.distinct hn3
  obtain ⟨cx, _, tx, htx, _, typx⟩ := holds_in_view hw hV3 hx
  have typed : BoundTyped σ st (((st.lengthNode ref).1.bindOperand "the length" "the length's version"
      (st.lengthNode ref).2).1.bindOperand root ver x).1 v bs3 := by
    intro e he c t hct ht
    have : e.2 = (st.lengthNode ref).2 ∨ e.2 = st.canon x := by
      rcases g3.only e he with he | he
      · rcases g2.only e he with he | he
        · cases he
        · exact .inl (by simpa using he)
      · exact .inr (by simpa using he)
    rcases this with e' | e'
    · rw [e'] at hct ht
      rw [cn] at hct; rw [tn] at ht
      cases hct; cases ht
      exact typn
    · rw [e'] at hct ht
      rw [cx] at hct; rw [htx] at ht
      cases hct; cases ht
      exact typx
  exact asked_cmp sound (view_models hl hw hc folds hV3 typed boundRoot)
    (r3.holds hV3 cx htx) ((r2.mono g3).holds hV3 cn tn) h

/-! ### Operations -/

/-- The value an operand is known to be, where its node is a literal. -/
def constAt (st : State σ) (x : String) : Option Owned :=
  match st.node? (st.canon x) with
  | some ⟨_, .val (.lit w), _⟩ => some w
  | _ => none

/-- The interval of an operand known to be one integer. -/
def constItv : Option Owned → Option Itv
  | some (.int _ _ z) => some ⟨z, z⟩
  | _ => none

/-- The parts of an occurrence read from a state. -/
theorem readOccurrence_spec {ownTy : σ.Ty → Option Ty} {st : State σ} {r : String} {args : List String}
    {occ : Occurrence} (h : readOccurrence ownTy st r args = some occ) :
    OpFamily.ofSpelling? (rowKeyParts r).1 = some (.op occ.op) ∧
      (rowKeyParts r).2.mapM numTyNamed? = some occ.targs ∧
      args.mapM (fun x => (st.tyOf (st.canon x)).bind ownTy) = some occ.tys ∧
      occ.consts = args.map (constAt st) ∧ occ.ctx.tys = occ.tys ∧ occ.ctx.targs = occ.targs ∧
      occ.ctx.itvs = occ.consts.map constItv := by
  unfold readOccurrence at h
  generalize rowKeyParts r = k at h ⊢
  obtain ⟨row, written⟩ := k
  dsimp only at h ⊢
  cases ho : OpFamily.ofSpelling? row with
  | none => rw [ho] at h; cases h
  | some fam =>
    cases fam with
    | win _ => rw [ho] at h; cases h
    | op o =>
      rw [ho] at h
      dsimp only at h
      cases ht : written.mapM numTyNamed? with
      | none => rw [ht] at h; cases h
      | some targs =>
        rw [ht] at h
        cases hty : args.mapM (fun x => (st.tyOf (st.canon x)).bind ownTy) with
        | none => rw [hty] at h; cases h
        | some tys =>
          rw [hty] at h
          have e := Option.some.inj h
          subst e
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem numTyNamed_all {n : String} {t : Ty} (h : numTyNamed? n = some t) : ∃ m ∈ NumTy.all, t = m.ty := by
  obtain ⟨m, hm, e⟩ := Option.map_eq_some_iff.1 h
  exact ⟨m, List.mem_of_find?_eq_some hm, e.symm⟩

/-- An occurrence read from a covering state says of its operand values what
`OperandsRead` asks, in a frame whose terms read them. -/
theorem occurrence_reads {ownTy : σ.Ty → Option Ty}
    (ints : ∀ (t : σ.Ty) (bits : Nat) (signed : Bool) (w : Owned), ownTy t = some (.int bits signed) →
      σ.typed w t = true → ∃ z, w = .int bits signed z)
    {st : State σ} (hw : st.WellFormed = true) {v : SValuation} {r : String} {args : List String}
    {occ : Occurrence} (h : readOccurrence ownTy st r args = some occ) {ws : List Owned}
    (hlen : args.length = ws.length) (holds : ∀ x w, (x, w) ∈ args.zip ws → OperandHolds σ st v x (.owned w))
    {f : RelFrame σ.toRelSetting} {operands : List Term} (hlen' : operands.length = args.length)
    (vals : ∀ t w, (t, w) ∈ operands.zip ws → evalVal σ.toRelSetting f t = some (Val.ofOwned w)) :
    OperandsRead σ.toRelSetting f occ operands ws := by
  obtain ⟨_, htargs, htys, hconsts, hc1, hc2, hc3⟩ := readOccurrence_spec h
  have consts : ∀ (i : Nat) (w : Owned), occ.consts[i]? = some (some w) → ws[i]? = some w := by
    intro i w hi
    rw [hconsts, List.getElem?_map] at hi
    obtain ⟨x, hx, hk⟩ := Option.map_eq_some_iff.1 hi
    obtain ⟨w', hw'⟩ := get_of_length hlen hx
    obtain ⟨hcx, _⟩ := holds x w' (zip_mem hx hw')
    unfold constAt at hk
    split at hk
    · rename_i nm w0 ty hnode
      cases hk
      have hm := List.mem_of_find?_eq_some hnode
      have hnm : nm = st.canon x := by simpa using List.find?_some hnode
      subst hnm
      have h1 := val_content hw hm rfl hcx
      cases h1
      exact hw'
    · cases hk
  refine ⟨hc1, hc2, fun t ht => ?_, fun i b s w ht hwi => ?_, consts, ?_, fun i I hI => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ht
    obtain ⟨n, _, hn⟩ := mapM_get htargs hi
    exact numTyNamed_all hn
  · obtain ⟨x, hx, hb⟩ := mapM_get htys ht
    obtain ⟨ty, hty, ho⟩ := Option.bind_eq_some_iff.1 hb
    obtain ⟨_, ty', hty', typed⟩ := holds x w (zip_mem hx hwi)
    rw [hty] at hty'
    cases hty'
    exact ints ty b s w ho (typedHeld_owned typed)
  · rw [hconsts, List.length_map, hlen]
  · rw [hc3, List.getElem?_map] at hI
    obtain ⟨k, hk, he⟩ := Option.map_eq_some_iff.1 hI
    unfold constItv at he
    split at he
    · rename_i b s z
      cases he
      exact ⟨b, s, z, consts i _ hk, rfl⟩
    · cases he
  · exact map_eq_of_zip (hlen'.trans hlen) vals

theorem PartsOf.of_operands {α : Type} (P : PartsOf α) : ∀ (operands : List Term) (u : α),
    u ∈ P.terms (operands.foldr Terms.cons .nil) → ∃ t ∈ operands, u ∈ P.term t
  | [], u, h => by
    rw [List.foldr_nil, P.nil] at h
    cases h
  | t :: operands, u, h => by
    rw [List.foldr_cons, P.cons] at h
    rcases List.mem_append.1 h with h | h
    · exact ⟨t, List.mem_cons_self, h⟩
    · obtain ⟨s, hs, hu⟩ := P.of_operands operands u h
      exact ⟨s, List.mem_cons_of_mem _ hs, hu⟩

/-- A domain atom reads what its operands read. -/
theorem PartsOf.of_domainAtom {α : Type} (P : PartsOf α) {row : ScalarRow} {occ : Occurrence} {operands : List Term}
    {r : Rel} (h : domainAtom row occ operands = some r) : ∀ u ∈ P.rel r, ∃ t ∈ operands, u ∈ P.term t := by
  unfold domainAtom at h
  obtain ⟨p, _, hr⟩ := Option.map_eq_some_iff.1 h
  intro u hu
  split at hr
  · rename_i s t _
    subst hr
    rw [P.defined] at hu
    rcases List.mem_append.1 hu with hu | hu
    · exact ⟨s, by simp, hu⟩
    · exact ⟨t, by simp, hu⟩
  · subst hr
    rw [P.query] at hu
    exact P.of_operands _ u hu

/-- An occurrence OP-17's judgment does not refuse is not outside its Domain
at the values its operands hold. -/
theorem judged_occurrence_with (hl : StateLaws σ) {derives : State σ → Obligation → Bool}
    (sound : DerivesSound σ derives) {sp : SourceStateParams σ} {ownTy : σ.Ty → Option Ty}
    (ints : ∀ (t : σ.Ty) (bits : Nat) (signed : Bool) (w : Owned), ownTy t = some (.int bits signed) →
      σ.typed w t = true → ∃ z, w = .int bits signed z)
    (queries : QueriesRead σ.toRelSetting ownTy) {st : State σ} (hw : st.WellFormed = true) {a : ArrivalAt σ}
    {v : SValuation} (hc : CoversUnder σ st a v) (folds : StoresFold a) {r : String} {args : List String}
    {inv : Inventory} {bounds : List Bound} {occ : Occurrence}
    (reading : sp.rowReading st r args = some (.occurrence inv bounds occ))
    {raw : Occurrence} (read : readOccurrence ownTy st r args = some raw) {ws : List Owned} (hlen : args.length = ws.length)
    (holds : ∀ x w, (x, w) ∈ args.zip ws → OperandHolds σ st v x (.owned w))
    (lift : ∀ {f : RelFrame σ.toRelSetting} {operands : List Term},
      OperandsRead σ.toRelSetting f raw operands ws → ReadOperands IntervalsRead σ.toRelSetting f occ operands ws)
    (h : judgeRowAct sp derives st r args = []) : occ.op.domainAt occ.targs ws ≠ some false := by
  have has : ∀ p ∈ args.zipIdx, st.has (st.canon p.1) = true := by
    intro p hp
    obtain ⟨w, hwi⟩ := get_of_length hlen (List.mem_zipIdx_iff_getElem?.1 hp)
    exact has_of_content (holds p.1 w (zip_mem (List.mem_zipIdx_iff_getElem?.1 hp) hwi)).1
  obtain ⟨bs, hV, only, len, terms⟩ := bindOperands_views hw args.zipIdx has (st.bindOperands args) rfl
  unfold judgeRowAct at h
  rw [reading] at h
  dsimp only at h
  cases hsel : occ.op.select? inv bounds occ.targs occ.tys with
  | none => rw [hsel] at h; cases h
  | some sel =>
    obtain ⟨row, rt⟩ := sel
    rw [hsel] at h
    dsimp only at h
    generalize st.bindOperands args = q at hV only len terms h
    obtain ⟨V, operands⟩ := q
    dsimp only at hV only len terms h
    rw [List.length_zipIdx] at len
    have each : ∀ t w, (t, w) ∈ operands.zip ws → ∃ ty, σ.typed w ty = true ∧
        TermHolds σ (viewFrame σ st V v a boundRoot bs) t w ty := by
      intro t w htw
      obtain ⟨i, ht, hwi⟩ := zip_get htw
      obtain ⟨x, hx⟩ := get_of_length len ht
      have hz : args.zipIdx[i]? = some (x, i) := by simp [List.getElem?_zipIdx, hx]
      obtain ⟨cx, _, ty, hty, _, typed⟩ := holds_in_view hw hV (holds x w (zip_mem hx hwi))
      exact ⟨ty, typedHeld_owned typed, (terms t (x, i) (zip_mem ht hz)).holds hV cx hty⟩
    have typed : BoundTyped σ st V v bs := by
      intro b hb c t hct ht
      obtain ⟨p, hp, e⟩ := only b hb
      obtain ⟨w, hwi⟩ := get_of_length hlen (List.mem_zipIdx_iff_getElem?.1 hp)
      obtain ⟨cx, _, ty, hty, _, typ⟩ := holds_in_view hw hV
        (holds p.1 w (zip_mem (List.mem_zipIdx_iff_getElem?.1 hp) hwi))
      rw [e] at hct ht
      rw [cx] at hct; rw [hty] at ht
      cases hct; cases ht
      exact typ
    have models := view_models hl hw hc folds hV typed boundRoot
    have reads := lift (occurrence_reads ints hw read hlen holds (f := viewFrame σ st V v a boundRoot bs) len
      fun t w htw => (each t w htw).elim fun _ e => e.2.value)
    have termReads : ∀ t ∈ operands, ∀ u ∈ t.reads,
        readHolds σ.toRelSetting (viewFrame σ st V v a boundRoot bs) u = true := by
      intro t ht u hu
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ht
      obtain ⟨w, hwi⟩ := get_of_length (len.trans hlen) hi
      obtain ⟨_, _, th⟩ := each t w (zip_mem hi hwi)
      exact th.reads u hu
    have termUses : ∀ t ∈ operands, ∀ u ∈ t.readUses [],
        u.selection = none ∧ u.available σ (viewFrame σ st V v a boundRoot bs) := by
      intro t ht u hu
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ht
      obtain ⟨w, hwi⟩ := get_of_length (len.trans hlen) hi
      obtain ⟨_, _, th⟩ := each t w (zip_mem hi hwi)
      exact th.uses u hu
    have accept : judgeOp17 inv bounds
        (fun r => if derives V (.entails [] (.rel (r.substMany (operandNames operands)))) = true then .derived
          else .unproved)
        ((domainAtom row occ operands).any fun r => derives V (.entails [] (.rel r))) occ = .accept := by
      split at h
      · rename_i hv
        exact hv
      · cases h
    refine judged_domain_intervals reads hsel (fun r hover hd => ?_) (fun hf => ?_) accept
    · refine derived_holds sound models ?_ (fun u hu => ?_) fun u hu => ?_
      · split at hd
        · assumption
        · cases hd
      · obtain ⟨p, hp, hu⟩ := readParts.over_rel (operandNames operands) r hover u hu
        obtain ⟨⟨t, i⟩, hti, rfl⟩ := List.mem_map.1 hp
        exact termReads t (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hti)) u hu
      · obtain ⟨p, hp, hu⟩ := useParts.over_rel (operandNames operands) r hover u hu
        obtain ⟨⟨t, i⟩, hti, rfl⟩ := List.mem_map.1 hp
        exact termUses t (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hti)) u hu
    · obtain ⟨atom, hatom, hd⟩ := (Option.any_eq_true _ _).1 hf
      obtain ⟨r0, hr0, hadm⟩ := List.exists_of_findSome?_eq_some hsel
      obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 hadm
      have er : r0 = row := congrArg Prod.fst e
      subst er
      refine domainAtom_holds queries reads (fun tm w htw T hT b s hb => ?_) hr0 hatom
        (derived_holds sound models hd (fun u hu => ?_) fun u hu => ?_)
      · obtain ⟨ty, typ, th⟩ := each tm w htw
        rcases th.type with ht | ⟨b', s', z, rfl, ht⟩
        · rw [ht] at hT
          cases hT
          exact ints _ b s w hb typ
        · rw [ht] at hT
          cases hT
          rw [queries.ints] at hb
          cases hb
          exact ⟨z, rfl⟩
      · obtain ⟨t, ht, hu⟩ := readParts.of_domainAtom hatom u hu
        exact termReads t ht u hu
      · obtain ⟨t, ht, hu⟩ := useParts.of_domainAtom hatom u hu
        exact termUses t ht u hu

/-- Without an interval refinement the raw reading already suffices. -/
theorem judged_occurrence (hl : StateLaws σ) {derives : State σ → Obligation → Bool}
    (sound : DerivesSound σ derives) {sp : SourceStateParams σ} {ownTy : σ.Ty → Option Ty}
    (ints : ∀ (t : σ.Ty) (bits : Nat) (signed : Bool) (w : Owned), ownTy t = some (.int bits signed) →
      σ.typed w t = true → ∃ z, w = .int bits signed z)
    (queries : QueriesRead σ.toRelSetting ownTy) {st : State σ} (hw : st.WellFormed = true) {a : ArrivalAt σ}
    {v : SValuation} (hc : CoversUnder σ st a v) (folds : StoresFold a) {r : String} {args : List String}
    {inv : Inventory} {bounds : List Bound} {occ : Occurrence}
    (reading : sp.rowReading st r args = some (.occurrence inv bounds occ))
    (read : readOccurrence ownTy st r args = some occ) {ws : List Owned} (hlen : args.length = ws.length)
    (holds : ∀ x w, (x, w) ∈ args.zip ws → OperandHolds σ st v x (.owned w))
    (h : judgeRowAct sp derives st r args = []) : occ.op.domainAt occ.targs ws ≠ some false :=
  judged_occurrence_with hl sound ints queries hw hc folds reading read hlen holds
    (fun R => ⟨R.tys, R.targs, R.numeric, R.shape, R.consts, R.length, R.itvs.mem, R.vals⟩) h

/-! ### Calls and type invariants -/

/-- What a call passes for a parameter. -/
def CallInfo.passed (info : CallInfo σ) (x : String) : Option String := info.values.lookup x <|> info.refs.lookup x

theorem madeName_argument (x : String) : MadeName ("call argument " ++ x) ∧ MadeName ("call version " ++ x) :=
  ⟨(madeName_of (by decide) : MadeName "call argument ").append x,
    (madeName_of (by decide) : MadeName "call version ").append x⟩

/-- The view a call's requirements are asked in (`callArgView`) is a view of
the caller's state, and each parameter's term reads what the call passes. -/
theorem callArgView_views {st : State σ} (hw : st.WellFormed = true) (info : CallInfo σ)
    (passed : ∀ x ∈ info.contract.params, ∀ y, info.passed x = some y → st.has (st.canon y) = true) :
    ∃ bs, OperandView st (callArgView st info).1 bs ∧
      (∀ b ∈ bs, ∃ x ∈ info.contract.params, ∃ y, info.passed x = some y ∧ b.2 = st.canon y) ∧
      (callArgView st info).2.length = info.contract.params.length ∧
      ∀ t x, (t, x) ∈ (callArgView st info).2.zip info.contract.params → ∀ y, info.passed x = some y →
        ReadsValue (callArgView st info).1 bs t (st.canon y) := by
  have all : ∀ (l : List String), (∀ x ∈ l, ∀ y, info.passed x = some y → st.has (st.canon y) = true) →
      ∀ r : State σ × List Term, r = l.foldr (fun x (acc : State σ × List Term) =>
        let (view, args) := acc
        match info.values.lookup x <|> info.refs.lookup x with
        | some v =>
          let (view, arg) := view.bindOperand ("call argument " ++ x) ("call version " ++ x) v
          (view, arg :: args)
        | none => (view, .name ("%unpassed " ++ x) :: args)) (st, []) →
      ∃ bs, OperandView st r.1 bs ∧ (∀ b ∈ bs, ∃ x ∈ l, ∃ y, info.passed x = some y ∧ b.2 = st.canon y) ∧
        r.2.length = l.length ∧
        ∀ t x, (t, x) ∈ r.2.zip l → ∀ y, info.passed x = some y → ReadsValue r.1 bs t (st.canon y) := by
    intro l
    induction l with
    | nil =>
      intro _ r hr
      subst hr
      exact ⟨[], OperandView.refl hw, (fun _ h => by cases h), rfl, fun _ _ h => by cases h⟩
    | cons x l ih =>
      intro hp r hr
      obtain ⟨bs, hv, only, len, reads⟩ := ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)) _ rfl
      rw [List.foldr_cons] at hr
      generalize l.foldr _ (st, []) = q at hv only len reads hr
      cases hx : info.passed x with
      | none =>
        have hx' : (info.values.lookup x <|> info.refs.lookup x) = none := hx
        rw [hx'] at hr
        have hr1 : r.1 = q.1 := by rw [hr]
        have hr2 : r.2 = .name ("%unpassed " ++ x) :: q.2 := by rw [hr]
        rw [hr1, hr2]
        refine ⟨bs, hv, fun b hb => ?_, by simp [len], fun t x' ht y hy => ?_⟩
        · obtain ⟨x', hx', h⟩ := only b hb
          exact ⟨x', List.mem_cons_of_mem _ hx', h⟩
        · rw [List.zip_cons_cons] at ht
          rcases List.mem_cons.1 ht with e | ht
          · cases e
            rw [hx] at hy
            cases hy
          · exact reads t x' ht y hy
      | some y0 =>
        have hx' : (info.values.lookup x <|> info.refs.lookup x) = some y0 := hx
        rw [hx'] at hr
        obtain ⟨bs', hv', grows, read⟩ := bindOperandViews σ st q.1 bs _ _ y0 hv (madeName_argument x).1
          (madeName_argument x).2 (by rw [hv.canon]; exact hv.has (hp x List.mem_cons_self y0 hx))
        have hr1 : r.1 = (q.1.bindOperand ("call argument " ++ x) ("call version " ++ x) y0).1 := by rw [hr]
        have hr2 : r.2 = (q.1.bindOperand ("call argument " ++ x) ("call version " ++ x) y0).2 :: q.2 := by rw [hr]
        rw [hr1, hr2]
        refine ⟨bs', hv', fun b hb => ?_, by simp [len], fun t x' ht y hy => ?_⟩
        · rcases grows.only b hb with hb | hb
          · obtain ⟨x', hx', h⟩ := only b hb
            exact ⟨x', List.mem_cons_of_mem _ hx', h⟩
          · exact ⟨x, List.mem_cons_self, y0, hx, by simpa using hb⟩
        · rw [List.zip_cons_cons] at ht
          rcases List.mem_cons.1 ht with e | ht
          · cases e
            rw [hx] at hy
            cases hy
            exact read
          · exact (reads t x' ht y hy).mono grows
  exact all info.contract.params passed (callArgView st info) rfl

/-- Soundness only for the obligations of this call in its argument view.
Binding operands leaves the facts of the caller in that view. -/
def CallViewSound (st : State σ) (info : CallInfo σ) (derives : State σ → Obligation → Bool) : Prop :=
  let V := (callArgView st info).1
  V.facts = st.facts → ∀ o ∈ info.owed (callArgView st info).2,
    ∀ (f : RelFrame σ.toRelSetting) (v : SValuation),
      derives V o = true → ModelsUnder σ V f v → frameReads σ f o.rootReads = true →
      FrameSources σ V v f o.readUses → ConstantsInStore σ.toRelSetting f →
      ObligationHolds σ.toRelSetting f o

theorem DerivesSound.at_call {derives : State σ → Obligation → Bool} (sound : DerivesSound σ derives)
    {st : State σ} {info : CallInfo σ} : CallViewSound st info derives :=
  fun _ o _ => sound (callArgView st info).1 o

/-- The requirements a call's judgment does not refuse hold at the call, in
the frame of its view: each parameter's term holds what the call passes, and a
bound reference is read at the machine root `root` gives it. What a clause
reads is taken as there. -/
theorem required_holds_at (hl : StateLaws σ) {derives : State σ → Obligation → Bool}
    {st : State σ} (hw : st.WellFormed = true) {a : ArrivalAt σ} {v : SValuation} (hc : CoversUnder σ st a v)
    (folds : StoresFold a) (info : CallInfo σ) (passed : ∀ x ∈ info.contract.params, ∀ y, info.passed x = some y →
      ∃ h, OperandHolds σ st v y h) (root : String → Root)
    (sound : CallViewSound st info derives)
    (h : rejectAt (stateDerivation σ derives) (callArgView st info).1 info.site
      (info.owed (callArgView st info).2) = none) :
    ∃ bs, OperandView st (callArgView st info).1 bs ∧
      (∀ t x, (t, x) ∈ (callArgView st info).2.zip info.contract.params → ∀ y, info.passed x = some y →
        ReadsValue (callArgView st info).1 bs t (st.canon y)) ∧
      ∀ o ∈ info.owed (callArgView st info).2,
        frameReads σ (viewFrame σ st (callArgView st info).1 v a root bs) o.rootReads = true →
          FrameSources σ (callArgView st info).1 (viewValuation st (callArgView st info).1 v)
            (viewFrame σ st (callArgView st info).1 v a root bs) o.readUses →
          ObligationHolds σ.toRelSetting (viewFrame σ st (callArgView st info).1 v a root bs) o := by
  obtain ⟨bs, hV, only, _, reads⟩ := callArgView_views hw info fun x hx y hy =>
    (passed x hx y hy).elim fun _ e => has_of_content e.1
  refine ⟨bs, hV, reads, fun o ho hr hs => ?_⟩
  have typed : BoundTyped σ st (callArgView st info).1 v bs := by
    intro b hb c t hct ht
    obtain ⟨x, hx, y, hy, e⟩ := only b hb
    obtain ⟨c', hy'⟩ := passed x hx y hy
    obtain ⟨cy, _, ty, hty, _, typ⟩ := holds_in_view hw hV hy'
    rw [e] at hct ht
    rw [cy] at hct; rw [hty] at ht
    cases hct; cases ht
    exact typ
  have hd : derives (callArgView st info).1 o = true := by
    unfold rejectAt firstUnderived at h
    have h1 := List.find?_eq_none.1 (Option.map_eq_none_iff.1 h) o ho
    simpa [stateDerivation] using h1
  have d := view_models hl hw hc folds hV typed root
  exact sound hV.facts o ho _ _ hd d.models hr hs d.constants

theorem required_holds (hl : StateLaws σ) {derives : State σ → Obligation → Bool} (sound : DerivesSound σ derives)
    {st : State σ} (hw : st.WellFormed = true) {a : ArrivalAt σ} {v : SValuation} (hc : CoversUnder σ st a v)
    (folds : StoresFold a) (info : CallInfo σ) (passed : ∀ x ∈ info.contract.params, ∀ y, info.passed x = some y →
      ∃ h, OperandHolds σ st v y h) (root : String → Root)
    (h : rejectAt (stateDerivation σ derives) (callArgView st info).1 info.site
      (info.owed (callArgView st info).2) = none) :
    ∃ bs, OperandView st (callArgView st info).1 bs ∧
      (∀ t x, (t, x) ∈ (callArgView st info).2.zip info.contract.params → ∀ y, info.passed x = some y →
        ReadsValue (callArgView st info).1 bs t (st.canon y)) ∧
      ∀ o ∈ info.owed (callArgView st info).2,
        frameReads σ (viewFrame σ st (callArgView st info).1 v a root bs) o.rootReads = true →
          FrameSources σ (callArgView st info).1 (viewValuation st (callArgView st info).1 v)
            (viewFrame σ st (callArgView st info).1 v a root bs) o.readUses →
          ObligationHolds σ.toRelSetting (viewFrame σ st (callArgView st info).1 v a root bs) o := by
  exact required_holds_at hl hw hc folds info passed root sound.at_call h

/-- The type invariants `judgeCarried` does not refuse of a value hold of it,
in the frame of the view that binds it. What a clause reads is taken as
there. -/
theorem carried_holds (hl : StateLaws σ) {derives : State σ → Obligation → Bool} (sound : DerivesSound σ derives)
    {st : State σ} (hw : st.WellFormed = true) {a : ArrivalAt σ} {v : SValuation} (hc : CoversUnder σ st a v)
    (folds : StoresFold a) {ty : σ.Ty} {x : String} {c : Held} (hx : OperandHolds σ st v x c) (root : String → Root)
    (h : judgeCarried derives st ty x = []) :
    ∃ bs, OperandView st (st.bindOperand "the value" "the value's version" x).1 bs ∧
      ReadsValue (st.bindOperand "the value" "the value's version" x).1 bs
        (st.bindOperand "the value" "the value's version" x).2 (st.canon x) ∧
      ∀ k ∈ σ.carries ty,
        let clause := (σ.carriedClause k).2.substMany
          [((σ.carriedClause k).1, (st.bindOperand "the value" "the value's version" x).2)]
        let f := viewFrame σ st (st.bindOperand "the value" "the value's version" x).1 v a root bs
        frameReads σ f clause.rootReads = true →
          FrameSources σ (st.bindOperand "the value" "the value's version" x).1
            (viewValuation st (st.bindOperand "the value" "the value's version" x).1 v) f clause.readUses →
          Holds σ.toRelSetting f clause := by
  have hV0 := OperandView.refl (σ := σ) hw
  obtain ⟨_, hhx, _⟩ := holds_in_view hw hV0 hx
  obtain ⟨bs, hV, g, read⟩ := bindOperandViews σ st st [] "the value" "the value's version" x hV0
    (madeName_of (by decide)) (madeName_of (by decide)) hhx
  refine ⟨bs, hV, read, ?_⟩
  intro k hk clause f hr hs
  obtain ⟨cx, _, tx, htx, _, typx⟩ := holds_in_view hw hV hx
  have typed : BoundTyped σ st (st.bindOperand "the value" "the value's version" x).1 v bs := by
    intro e he c t hct ht
    rcases g.only e he with he | he
    · cases he
    · have e' : e.2 = st.canon x := by simpa using he
      rw [e'] at hct ht
      rw [cx] at hct; rw [htx] at ht
      cases hct; cases ht
      exact typx
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hk
  have hz : (k, i) ∈ (σ.carries ty).zipIdx := List.mem_zipIdx_iff_getElem?.2 hi
  let asked : σ.Carried × Nat → Obligation := fun p =>
    .holds .typeInvariant p.2 ((σ.carriedClause p.1).2.substMany
      [((σ.carriedClause p.1).1, (st.bindOperand "the value" "the value's version" x).2)]) none
  have h' : firstRefused derives (fun _ => (st.bindOperand "the value" "the value's version" x).1)
      ((σ.carries ty).zipIdx.map asked) = [] := by
    unfold judgeCarried at h
    exact (List.append_eq_nil_iff.1 h).2
  have hd := firstRefused_nil h' (asked (k, i)) (List.mem_map.2 ⟨(k, i), hz, rfl⟩)
  exact view_derives hl sound hw hc folds hV typed root hd hr hs

end Kernel

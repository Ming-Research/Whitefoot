module

public import Whitefoot.StateProof.Join
public import Whitefoot.StateProof.Extend.Join

/-!
# The bounds a join records of the parts of its joined values

`join` bounds the parts of its joined values in a last stage (`verParts`).
At an arrival that took an input the basis keeps, each placed part of a
joined version has the type and the content of the part the input passes
(`partEnds_same`), so a term over the one has the value of the same term over
the other (`reroot_reads`). Where the joined value holds the variant a bound
is under, the passed value holds it too, so the input is one the bound is
taken over (`input_selected`) and its facts under that variant are true. Its
supremum therefore bounds the form in the join's frame (`part_sup`), and so
does the greatest of the suprema (`bounds_true`).

`joinBoundsHold_of` and `joinKeepsCovered_of` prove `JoinBoundsHold` and
`JoinKeepsCovered` from this stage and what `StateProof/Bounds.lean` and
`StateProof/Join.lean` prove of the stages before it.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace Parts

open Bounds Extend

/-! ## The same part of two values -/

section

variable {τ : RelSetting}

/-- A cursor without the root it is held at, which no part of it reads. -/
def forget : Cursor → Cursor
  | .held _ h => .held (.binding ([], 0) "") h
  | c => c

def unroot (r : ReadSoFar τ) : ReadSoFar τ := (forget r.1, r.2)

theorem forget_value (c : Cursor) : (forget c).value? = c.value? := by
  cases c with
  | held r h => cases h <;> rfl
  | _ => rfl

theorem forget_measure (c : Cursor) (ty : τ.Ty) (m : String) :
    (forget c).measure τ ty m = c.measure τ ty m := by
  cases c with
  | held r h => cases h <;> rfl
  | _ => rfl

theorem forget_part (c : Cursor) (i : Nat) (pre : Path) : (forget c).part i pre = c.part i pre := by
  cases c with
  | held r h => cases h <;> rfl
  | _ => rfl

theorem stepField_unroot (fl : String) (r : ReadSoFar τ) : stepField τ fl (unroot r) = stepField τ fl r := by
  obtain ⟨c, ty, e⟩ := r
  show (match τ.field ty fl with
    | some (i, ty') => ((forget c).part i).map fun c' => ((c', ty', e) : ReadSoFar τ)
    | none => none) = _
  unfold stepField
  dsimp only
  cases τ.field ty fl with
  | none => rfl
  | some p => dsimp only; rw [forget_part]

theorem stepPayload_unroot (w fl : String) (r : ReadSoFar τ) :
    stepPayload τ w fl (unroot r) = stepPayload τ w fl r := by
  obtain ⟨c, ty, e⟩ := r
  unfold stepPayload unroot
  dsimp only
  simp only [forget_value, forget_part]

theorem bind_unroot {β : Type _} {a b : Option (ReadSoFar τ)} {s : ReadSoFar τ → Option β}
    (hs : ∀ r, s (unroot r) = s r) (h : a.map unroot = b.map unroot) : a.bind s = b.bind s := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some y => simp at h
  | some x =>
    cases b with
    | none => simp at h
    | some y =>
      have e : unroot x = unroot y := by simpa using h
      show s x = s y
      rw [← hs x, ← hs y, e]

theorem unroot_some {c c' : Cursor} {ty ty' : τ.Ty} {e e' : Bool}
    (h : unroot ((c, ty, e) : ReadSoFar τ) = unroot (c', ty', e')) : forget c = forget c' ∧ ty = ty' := by
  unfold unroot at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact ⟨h1, (Prod.mk.inj h2).1⟩

theorem measure_unroot {a b : Option (ReadSoFar τ)} (m : String) (h : a.map unroot = b.map unroot) :
    (match (generalizing := false) a with
      | some (c, ty, _) => (c.measure τ ty m).map Val.int
      | none => none) =
    match (generalizing := false) b with
      | some (c, ty, _) => (c.measure τ ty m).map Val.int
      | none => none := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some y => simp at h
  | some x =>
    cases b with
    | none => simp at h
    | some y =>
      obtain ⟨c, ty, e⟩ := x
      obtain ⟨c', ty', e'⟩ := y
      obtain ⟨h1, h2⟩ := unroot_some (by simpa using h)
      subst h2
      show (c.measure τ ty m).map Val.int = (c'.measure τ ty m).map Val.int
      rw [← forget_measure c, h1, forget_measure c']

/-- A variant atom of a read tests its type and its content alone. -/
theorem isV_unroot {f g : RelFrame τ} {a b : Term} {n : Bool} {w : String}
    (h : (readAt τ f false a).map unroot = (readAt τ g false b).map unroot)
    (ha : a.isRow = false) (hb : b.isRow = false) :
    evalRel τ f (.isV a n w) = evalRel τ g (.isV b n w) := by
  simp only [evalRel, variantOperand, ha, hb, Bool.false_eq_true, ↓reduceIte]
  generalize readAt τ f false a = p at h ⊢
  generalize readAt τ g false b = q at h ⊢
  cases p with
  | none =>
    cases q with
    | none => rfl
    | some y => simp at h
  | some x =>
    cases q with
    | none => simp at h
    | some y =>
      obtain ⟨c, ty, e⟩ := x
      obtain ⟨c', ty', e'⟩ := y
      obtain ⟨h1, h2⟩ := unroot_some (by simpa using h)
      subst h2
      show ((c.value?).map fun u => (ty, u)).bind (holdsVariant τ n w) =
        ((c'.value?).map fun u => (ty, u)).bind (holdsVariant τ n w)
      rw [← forget_value c, h1, forget_value c']

/-- A part of one value reads as the same part of another that reads
alike. -/
theorem reroot_reads {f g : RelFrame τ} {x e : String}
    (hr : (readAt τ f false (.name x)).map unroot = (readAt τ g false (.name e)).map unroot)
    (hv : evalVal τ f (.name x) = evalVal τ g (.name e)) : ∀ t : Term, t.partOf = some x →
      (readAt τ f false t).map unroot = (readAt τ g false (t.reroot e)).map unroot ∧
        evalVal τ f t = evalVal τ g (t.reroot e)
  | .name y, h => by
    have e1 : y = x := by simpa [Term.partOf] using h
    rw [e1]
    exact ⟨hr, hv⟩
  | .field t fl, h => by
    have ih := (reroot_reads hr hv t (by simpa only [Term.partOf] using h)).1
    have h1 := bind_unroot (stepField_unroot fl) ih
    simp only [Term.reroot, readAt, evalVal]
    exact ⟨by rw [h1], by rw [h1]⟩
  | .payload t w fl, h => by
    have ih := (reroot_reads hr hv t (by simpa only [Term.partOf] using h)).1
    have h1 := bind_unroot (stepPayload_unroot w fl) ih
    simp only [Term.reroot, readAt, evalVal]
    exact ⟨by rw [h1], by rw [h1]⟩
  | .measure t m, h => by
    have ih := (reroot_reads hr hv t (by simpa only [Term.partOf] using h)).1
    refine ⟨by simp only [Term.reroot, readAt], ?_⟩
    simp only [Term.reroot, evalVal]
    exact measure_unroot m ih
  | .lit .., h => by simp [Term.partOf] at h
  | .entry _, h => by simp [Term.partOf] at h
  | .deref _, h => by simp [Term.partOf] at h
  | .index _ _, h => by simp [Term.partOf] at h
  | .row .., h => by simp [Term.partOf] at h
  | .add _ _, h => by simp [Term.partOf] at h
  | .sub _ _, h => by simp [Term.partOf] at h
  | .mul _ _, h => by simp [Term.partOf] at h

/-- A form with a function applied to each atom that keeps the atom's value
between two frames has one value in the two. -/
theorem mapAtoms_holds {f g : RelFrame τ} {ρ : Term → Term} {F : Lin} {c : Int}
    (h : ∀ p ∈ F.terms, evalVal τ f (ρ p.1) = evalVal τ g p.1)
    (ht : evalRel τ f (.cmp .le (Lin.mapAtoms ρ F).toTerm (.lit 128 true c)) = some true) :
    evalRel τ g (.cmp .le F.toTerm (.lit 128 true c)) = some true := by
  have hterms : (Lin.mapAtoms ρ F).terms = F.terms.map fun p => (ρ p.1, p.2) := rfl
  rw [holds_le] at ht ⊢
  have hi : ∀ p ∈ F.terms, evalInt τ f (ρ p.1) = evalInt τ g p.1 := by
    intro p hp
    unfold evalInt
    rw [h p hp]
  refine ⟨fun p hp => ?_, ?_⟩
  · rw [← hi p hp]
    exact ht.1 (ρ p.1, p.2) (by rw [hterms]; exact List.mem_map.2 ⟨p, hp, rfl⟩)
  · have h2 := ht.2
    unfold linVal at h2 ⊢
    rw [hterms, sumL_map] at h2
    rw [sumL_congr (r := Bounds.intOf τ g) (r' := fun t => Bounds.intOf τ f (ρ t)) F.terms fun p hp => by
      unfold Bounds.intOf
      rw [hi p hp]]
    exact h2

theorem isV_true {f : RelFrame τ} {t : Term} {w : String} (h : evalRel τ f (.isV t false w) = some true)
    (ht : t.isRow = false) :
    ∃ c ty b vs u n, readAt τ f false t = some (c, ty, b) ∧ τ.variants ty = some vs ∧ c.value? = some u ∧
      indexIn w vs = some n ∧ u.tag? = some n := by
  simp only [evalRel, variantOperand, ht, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨⟨ty, u⟩, ho, hv⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨c, ty', b⟩, hr, ho⟩ := Option.bind_eq_some_iff.1 ho
  have ho' : (c.value?).map (fun x => (ty', x)) = some (ty, u) := ho
  obtain ⟨u', hval, e⟩ := Option.map_eq_some_iff.1 ho'
  have e' : (ty', u') = (ty, u) := e
  obtain ⟨e1, e2⟩ := Prod.mk.inj e'
  subst e1
  subst e2
  cases hvs : τ.variants ty' with
  | none => simp [holdsVariant, hvs] at hv
  | some vs =>
    cases hix : indexIn w vs with
    | none => simp [holdsVariant, hvs, hix] at hv
    | some n =>
      cases htag : u'.tag? with
      | none => simp [holdsVariant, hvs, hix, htag] at hv
      | some tag =>
        have e3 : tag = n := by simpa [holdsVariant, hvs, hix, htag] using hv
        exact ⟨c, ty', b, vs, u', n, hr, hvs, hval, hix, by rw [htag, e3]⟩

theorem indexIn_get {x : String} : ∀ {l : List String} {n : Nat}, indexIn x l = some n → l[n]? = some x
  | [], n, h => by simp [indexIn] at h
  | y :: ys, n, h => by
    unfold indexIn at h
    split at h
    · rename_i e
      have e1 : y = x := by simpa using e
      have e2 : 0 = n := by simpa using h
      rw [← e1, ← e2]
      rfl
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨m, hm, e⟩ := h
      rw [← e, List.getElem?_cons_succ]
      exact indexIn_get hm

end

variable {σ : StateSetting}

/-! ## An input's facts of the parts it passes -/

section

variable {st T : State σ} {v : SValuation} {entry now : Store} {history : σ.History}

local notation "fr" => frameOf σ st (evalAll σ v st) entry now history
local notation "frT" => frameOf σ T (evalAll σ v T) entry now history

theorem value_entry {s : State σ} (hw : s.WellFormed = true) {n : SNode σ} (hn : n ∈ s.nodes) {sv : SVal}
    (hk : n.kind = .val sv) :
    (frameOf σ s (evalAll σ v s) entry now history).lookup n.name =
      (frameHeld σ (evalAll σ v s) n).map fun h =>
        { name := n.name, root := .binding ([], 0) n.name, held := h, ty := n.ty } := by
  rw [frame_lookup _ _ _ _ (wf_parts hw).1, node?_of_mem (wf_parts hw).1 hn]
  simp only [Option.bind_some, frameEntry, hk]

/-- Two values of one type and one content read alike by their names. -/
theorem same_name (hw : st.WellFormed = true) (hT : T.WellFormed = true) {e x : String}
    (h : Same v st T e x) :
    (readAt σ.toRelSetting frT false (.name x)).map unroot = (readAt σ.toRelSetting fr false (.name e)).map unroot ∧
      evalVal σ.toRelSetting frT (.name x) = evalVal σ.toRelSetting fr (.name e) := by
  obtain ⟨n, hn, m, hm, rfl, rfl, ⟨sv, hsv⟩, ⟨sv', hsv'⟩, ht, hc⟩ := h
  have l1 := value_entry (v := v) (entry := entry) (now := now) (history := history) hw hn hsv
  have l2 := value_entry (v := v) (entry := entry) (now := now) (history := history) hT hm hsv'
  have hh : frameHeld σ (evalAll σ v st) n = frameHeld σ (evalAll σ v T) m := by
    unfold frameHeld
    rw [hc, ht]
  have c1 : σ.constant n.name = none := Option.isNone_iff_eq_none.1 ((wf_parts hw).2.2.1 n hn)
  have c2 : σ.constant m.name = none := Option.isNone_iff_eq_none.1 ((wf_parts hT).2.2.1 m hm)
  have b1 : (fr).bound = [] := rfl
  have b2 : (frT).bound = [] := rfl
  rw [hh] at l1
  cases hf : frameHeld σ (evalAll σ v T) m with
  | none =>
    rw [hf, Option.map_none] at l1 l2
    refine ⟨?_, ?_⟩
    · simp only [readAt, b1, b2, List.lookup_nil, l1, l2, constRead, c1, c2, Option.map_none]
    · simp only [evalVal, b1, b2, List.lookup_nil, l1, l2, constRead, c1, c2, Option.bind_none, Option.map_none]
  | some w =>
    rw [hf, Option.map_some] at l1 l2
    refine ⟨?_, ?_⟩
    · simp only [readAt, b1, b2, List.lookup_nil, l1, l2, Option.map_some, unroot, forget, ht]
    · simp only [evalVal, b1, b2, List.lookup_nil, l1, l2]

theorem content_of_read (A : Arrived st T v entry now history []) {e x : String} (hr : st.readPlain e = true)
    (hs : Same v st T e x) : (contentIn (evalAll σ v st) e).isSome = true := by
  obtain ⟨n, hn, _, _, hne, _, ⟨sv, hk⟩, _⟩ := hs
  obtain ⟨y, hy, hp⟩ := List.any_eq_true.1 hr
  simp only [Bool.and_eq_true] at hp
  refine (A.fact hy hp.1.2).2 (by simpa using hp.1.1) e (by simpa using hp.2) ?_
  rw [← hne]
  exact isVal_of_node (wf_parts A.wf).1 hn hk

/-- A term over the parts of a joined value has the value of the input's
term. -/
theorem ends_passed (A : Arrived st T v entry now history []) {ends : List (String × String)}
    (hE : ∀ p ∈ ends, Same v st T p.1 p.2) {t : Term}
    (h : ((t.partOf.bind fun x => ends.find? (·.2 == x)).isSome ||
      t.names.all fun y => st.isVal y || ((σ.constant y).isSome && !st.has y)) = true) :
    evalVal σ.toRelSetting fr (partPassed st ends t) = evalVal σ.toRelSetting frT t := by
  unfold partPassed
  cases hf : t.partOf.bind fun x => ends.find? (·.2 == x) with
  | none =>
    rw [hf, Option.isSome_none, Bool.false_or] at h
    refine A.eval fun y hy => ?_
    have h1 := List.all_eq_true.1 h y hy
    rw [Bool.or_eq_true, Bool.and_eq_true] at h1
    rcases h1 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1.1
  | some p =>
    obtain ⟨e, x'⟩ := p
    rw [Option.bind_eq_some_iff] at hf
    obtain ⟨x, hx, hfd⟩ := hf
    have hs := hE _ (List.mem_of_find?_eq_some hfd)
    have hxx : x' = x := by simpa using List.find?_some hfd
    dsimp only at hs
    rw [hxx] at hs
    obtain ⟨r1, r2⟩ := same_name (entry := entry) (now := now) (history := history) A.wf A.wfJ hs
    have main := (reroot_reads r1 r2 t hx).2
    cases t with
    | name y =>
      have hy : y = x := by simpa [Term.partOf] using hx
      dsimp only
      rw [hy]
      split
      · rename_i hrp
        exact same_eval v A.wf A.wfJ hs (content_of_read A hrp hs) entry now history
      · exact r2.symm
    | _ => exact main.symm

/-- A relation an input states with no condition, or under a variant that the
value it passes holds, is true. -/
theorem rels_true (A : Arrived st T v entry now history []) {keep : Fact → Bool} {route : Option (String × String)}
    (hroute : ∀ x w, route = some (x, w) → Holds σ.toRelSetting fr (routeTest x w)) {r : Rel}
    (hr : r ∈ (st.facts.filter fun g => g.cond.isEmpty && (g.route.isNone || g.route == route) && keep g).filterMap
      fun g => match g.stated with
        | .rel r => some r
        | _ => none) : evalRel σ.toRelSetting fr r = some true := by
  obtain ⟨g, hg, hgr⟩ := List.mem_filterMap.1 hr
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hg
  rw [Bool.and_eq_true, Bool.and_eq_true] at h2
  have hc : v.holds g.cond = true := by
    rw [List.isEmpty_iff.1 h2.1.1]
    rfl
  have hsel : g.Selected fr := by
    unfold Fact.Selected
    cases hgt : g.route with
    | none => trivial
    | some p =>
      obtain ⟨x, w⟩ := p
      refine hroute x w ?_
      have h3 := h2.1.2
      rw [hgt] at h3
      have h4 : some (x, w) = route := by simpa using h3
      exact h4.symm
  have hh := (A.facts g h1 hc).1 hsel
  cases hs : g.stated with
  | range c => rw [hs] at hgr; cases hgr
  | rel r' =>
    rw [hs] at hgr hh
    have e : r' = r := Option.some.inj hgr
    rw [← e]
    exact hh

/-- Where the joined value holds the variant a form is under, the value the
input passes holds it. -/
theorem route_passed (A : Arrived st T v entry now history []) {ends : List (String × String)}
    (hE : ∀ p ∈ ends, Same v st T p.1 p.2) {f : PartForm}
    (hsel : ∀ x w, f.route = some (x, w) → Holds σ.toRelSetting frT (routeTest x w)) {e x w : String}
    (hr : f.route = some (x, w)) {q : String × String} (hq : ends.find? (·.2 == x) = some q) (he : q.1 = e) :
    Holds σ.toRelSetting fr (routeTest e w) := by
  have hs := hE q (List.mem_of_find?_eq_some hq)
  have hx : q.2 = x := by simpa using List.find?_some hq
  rw [he, hx] at hs
  have h1 := isV_unroot (n := false) (w := w)
    (same_name (entry := entry) (now := now) (history := history) A.wf A.wfJ hs).1 rfl rfl
  have h2 : evalRel σ.toRelSetting frT (.isV (.name x) false w) = some true := hsel x w hr
  show evalRel σ.toRelSetting fr (.isV (.name e) false w) = some true
  rw [← h1]
  exact h2

/-- The supremum an input has of a form over parts bounds it in the join's
frame. -/
theorem part_sup (A : Arrived st T v entry now history []) (laws : StateLaws σ) {ends : List (String × String)}
    (hE : ∀ p ∈ ends, Same v st T p.1 p.2) {f : PartForm}
    (hsel : ∀ x w, f.route = some (x, w) → Holds σ.toRelSetting frT (routeTest x w)) {c : Int}
    (hc : partSup σ st ends f = some c) :
    evalRel σ.toRelSetting frT (.cmp .le f.F.toTerm (.lit 128 true c)) = some true := by
  unfold partSup at hc
  split at hc
  · rename_i hall
    dsimp only at hc
    have heval : ∀ p ∈ f.F.terms, evalVal σ.toRelSetting fr (partPassed st ends p.1) =
        evalVal σ.toRelSetting frT p.1 :=
      fun p hp => ends_passed A hE (List.all_eq_true.1 hall p hp)
    have hroute : ∀ x w, (f.route.bind fun (y, variant) =>
        (ends.find? (·.2 == y)).map fun p => (p.1, variant)) = some (x, w) →
        Holds σ.toRelSetting fr (routeTest x w) := by
      intro x w h
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨⟨y, w'⟩, hy, h⟩ := h
      dsimp only at h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨q, hq, e⟩ := h
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rw [← e2]
      exact route_passed A hE hsel hy hq e1
    refine mapAtoms_holds heval (laws.sup_holds _ _ c fr (constants_read A.wf A.stores) hc fun r hr => ?_)
    rcases List.mem_append.1 hr with hr | hr
    · rcases (connected_spec (P := fun _ => True) (fun _ _ => trivial) (fun _ _ _ _ => trivial)).2 r hr with hr | hr
      · exact rels_true A hroute hr
      · exact rels_true A hroute hr
    · unfold rangeRels at hr
      obtain ⟨y, hy, hr⟩ := List.mem_flatMap.1 hr
      have hval : st.isVal y = true := (List.mem_filter.1 hy).2
      cases hty : st.tyOf y with
      | none => rw [hty] at hr; cases hr
      | some ty =>
        rw [hty] at hr
        obtain ⟨s, hs, hsr⟩ := List.mem_filterMap.1 hr
        obtain ⟨n, hn, hny, sv, hk⟩ := isVal_mem hval
        have ht : n.ty = ty := by
          have h1 := tyOf_of_mem (wf_parts A.wf).1 hn
          rw [hny, hty] at h1
          exact (Option.some.inj h1).symm
        have hh := typeFacts_hold laws A.wf v entry now history hn hk s (by rw [hny, ht]; exact hs)
        cases s with
        | range c => cases hsr
        | rel r' =>
          have e : r' = r := Option.some.inj hsr
          rw [← e]
          exact hh
  · cases hc

theorem read_value {s : State σ} (hw : s.WellFormed = true) {n : SNode σ} (hn : n ∈ s.nodes) {sv : SVal}
    (hk : n.kind = .val sv) {h : Held} (hc : contentIn (evalAll σ v s) n.name = some h) :
    readAt σ.toRelSetting (frameOf σ s (evalAll σ v s) entry now history) false (.name n.name) =
      some (.held (.binding ([], 0) n.name) h, n.ty, false) := by
  have l1 := value_entry (v := v) (entry := entry) (now := now) (history := history) hw hn hk
  have hh : frameHeld σ (evalAll σ v s) n = some h := by
    unfold frameHeld
    rw [hc]
  have b1 : (frameOf σ s (evalAll σ v s) entry now history).bound = [] := rfl
  rw [hh, Option.map_some] at l1
  simp only [readAt, b1, List.lookup_nil, l1]

/-- A value that holds a variant may hold it. -/
theorem may_hold (A : Arrived st T v entry now history []) {e x w : String}
    (h : Holds σ.toRelSetting fr (routeTest e w)) (S : Same v st T e x) : st.mayHold e w = true := by
  have h' : evalRel σ.toRelSetting fr (.isV (.name e) false w) = some true := h
  obtain ⟨c, ty, b, vs, u, n, hread, hvs, hval, hix, htag⟩ := isV_true h' rfl
  unfold State.mayHold
  rw [Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [Bool.not_eq_true', List.any_eq_false]
    intro g hg hh
    rw [Bool.and_eq_true] at hh
    have hold := (A.fact hg hh.1).1
    have h2 := hh.2
    split at h2
    · rename_i y w' hs
      rw [hs] at hold
      rw [Bool.and_eq_true] at h2
      have hy : y = e := by simpa using h2.1
      have hw' : w' ≠ w := by simpa using h2.2
      rw [hy] at hold
      have hold' : evalRel σ.toRelSetting fr (.isV (.name e) false w') = some true := hold
      obtain ⟨c2, ty2, b2, vs2, u2, n2, hread2, hvs2, hval2, hix2, htag2⟩ := isV_true hold' rfl
      rw [hread] at hread2
      obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj hread2)
      have e3 := (Prod.mk.inj e2).1
      rw [← e1, hval] at hval2
      rw [← e3, hvs] at hvs2
      have e4 := Option.some.inj hval2
      have e5 := Option.some.inj hvs2
      rw [← e4, htag] at htag2
      have e6 := Option.some.inj htag2
      rw [← e5, ← e6] at hix2
      have h3 := indexIn_get hix2
      rw [indexIn_get hix] at h3
      exact hw' (Option.some.inj h3).symm
    · cases h2
  · split
    · rename_i nm tag flds ty' hnode
      cases hrp : st.readPlain e with
      | false => rfl
      | true =>
        obtain ⟨hmem, hnm⟩ := node?_mem hnode
        obtain ⟨h0, hc0⟩ := Option.isSome_iff_exists.1 (content_of_read A hrp S)
        have hc1 : contentIn (evalAll σ v st) (⟨nm, .val (.construct tag flds), ty'⟩ : SNode σ).name = some h0 := by
          rw [hnm]
          exact hc0
        have hr0 := read_value (entry := entry) (now := now) (history := history) A.wf hmem rfl hc1
        have hn0 := Growing.val_content A.wf hmem rfl hc1
        rw [hnm, hread] at hr0
        obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj hr0)
        have e3 : ty = ty' := (Prod.mk.inj e2).1
        have hn1 : (((flds.map (·.2)).mapM (contentValue (evalAll σ v st))).map fun ws =>
            Held.owned (.agg false tag (Parts.ofList (ws.map some)))) = some h0 := hn0
        rw [Option.map_eq_some_iff] at hn1
        obtain ⟨ws, _, ew⟩ := hn1
        rw [e1, ← ew] at hval
        have e4 : Owned.agg false tag (Parts.ofList (ws.map some)) = u := Option.some.inj hval
        rw [← e4] at htag
        have e5 : tag = n := Option.some.inj htag
        have hvs' : σ.variants ty' = some vs := by
          rw [← e3]
          exact hvs
        rw [hvs']
        dsimp only
        rw [hix, e5]
        simp
    · rfl

/-- The input taken is one a form is bounded over, where the joined value
holds the form's variant. -/
theorem input_selected (A : Arrived st T v entry now history []) {ends : List (String × String)}
    (hE : ∀ p ∈ ends, Same v st T p.1 p.2) {f : PartForm}
    (hsel : ∀ x w, f.route = some (x, w) → Holds σ.toRelSetting frT (routeTest x w)) :
    partInput st ends f = true := by
  unfold partInput
  cases hr : f.route with
  | none => rfl
  | some p =>
    obtain ⟨x, w⟩ := p
    show ((ends.find? (·.2 == x)).all fun p => st.mayHold p.1 w) = true
    cases hf : ends.find? (·.2 == x) with
    | none => rfl
    | some q =>
      show st.mayHold q.1 w = true
      exact may_hold A (route_passed A hE hsel hr hf rfl) (hE q (List.mem_of_find?_eq_some hf))

end

/-! ## The parts a join places -/

/-- A state names a value as the read of a version along a path. -/
def ReadNode (T : State σ) (ver : String) (p : SPath) (y : String) : Prop :=
  ∃ t, (⟨y, .val (.read ver p), t⟩ : SNode σ) ∈ T.nodes

/-- A state names a value as a part of a version. -/
structure PartNode (T : State σ) (ver : String) (k : PartKey) (x : String) : Prop where
  subs : k.1.subscripts = []
  value : k.2 = none → ReadNode T ver k.1 x
  measure : ∀ m, k.2 = some m → ∃ y t, (⟨x, .val (.measure y m), t⟩ : SNode σ) ∈ T.nodes ∧ ReadNode T ver k.1 y

theorem PartNode.grow {T T' : State σ} (h : ∀ n ∈ T.nodes, n ∈ T'.nodes) {ver x : String} {k : PartKey}
    (p : PartNode T ver k x) : PartNode T' ver k x := by
  refine ⟨p.subs, fun hk => ?_, fun m hm => ?_⟩
  · obtain ⟨t, ht⟩ := p.value hk
    exact ⟨t, h _ ht⟩
  · obtain ⟨y, t, h1, t', h2⟩ := p.measure m hm
    exact ⟨y, t, h _ h1, t', h _ h2⟩

theorem partAt_reads {st : State σ} {ver e : String} {p : SPath} (h : st.partAt? ver (p, none) = some e) :
    ReadsAt st ver p e := by
  simp only [State.partAt?] at h
  split at h
  · rename_i hp
    exact Or.inl ⟨List.isEmpty_iff.1 hp, h⟩
  · right
    rw [Option.map_eq_some_iff] at h
    obtain ⟨m, hf, hy⟩ := h
    have hm := List.mem_of_find?_eq_some hf
    have hk := List.find?_some hf
    obtain ⟨a, k, t⟩ := m
    dsimp only at hk hy
    split at hk
    · rename_i u q
      rw [Bool.and_eq_true] at hk
      have hu : u = ver := by simpa using hk.1
      have hq : q = p := by simpa using hk.2
      subst hu
      subst hq
      subst hy
      exact ⟨t, hm⟩
    · cases hk

/-- A joined version holds no written value, so its whole value is a read. -/
theorem readsAt_node {T : State σ} (hw : T.WellFormed = true) {ver j y : String} {ins : List String} {ty : σ.Ty}
    {p : SPath} (hj : (⟨ver, .ver (.joined j ins), ty⟩ : SNode σ) ∈ T.nodes) (h : ReadsAt T ver p y) :
    ReadNode T ver p y := by
  rcases h with ⟨rfl, h⟩ | h
  · rcases valueOf_cases h with ⟨x, t, hm, _⟩ | h
    · have e := congrArg SNode.kind (node_unique hw hj hm rfl)
      simp at e
    · exact h
  · exact h

theorem placePart_cases (ver : String) (acc : State σ × List (PartKey × String)) (k : PartKey) :
    placePart ver acc k = acc ∨
      (∃ x, k.1.subscripts = [] ∧ acc.1.partAt? ver k = some x ∧
        placePart ver acc k = (acc.1, acc.2 ++ [(k, x)])) ∨
      ∃ x t, k.1.subscripts = [] ∧ k.2 = none ∧ acc.1.has x = false ∧ State.madeByTransfer x = false ∧
        placePart ver acc k = (acc.1.addNode x (.val (.read ver k.1)) t, acc.2 ++ [(k, x)]) := by
  generalize hr : placePart ver acc k = r
  unfold placePart at hr
  split at hr
  · rename_i hs
    split at hr
    · rename_i x hx
      exact Or.inr (Or.inl ⟨x, List.isEmpty_iff.1 hs, hx, hr.symm⟩)
    · split at hr
      · rename_i t hk ht
        dsimp only at hr
        split at hr
        · rename_i hg
          rw [Bool.and_eq_true] at hg
          obtain ⟨h1, _, h3, _⟩ := Growing.fresh_parts hg.1
          exact Or.inr (Or.inr ⟨_, t, List.isEmpty_iff.1 hs, hk, h1, h3, hr.symm⟩)
        · exact Or.inl hr.symm
      · exact Or.inl hr.symm
  · exact Or.inl hr.symm

theorem placePart_parts {ver j : String} {ins : List String} {ty : σ.Ty} {acc : State σ × List (PartKey × String)}
    (hw : acc.1.WellFormed = true) (hj : (⟨ver, .ver (.joined j ins), ty⟩ : SNode σ) ∈ acc.1.nodes)
    (h : ∀ p ∈ acc.2, PartNode acc.1 ver p.1 p.2) (k : PartKey) :
    ∀ p ∈ (placePart ver acc k).2, PartNode (placePart ver acc k).1 ver p.1 p.2 := by
  rcases placePart_cases ver acc k with e | ⟨x, hs, hx, e⟩ | ⟨x, t, hs, hk, hx, _, e⟩
  · rw [e]
    exact h
  · rw [e]
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact h p hp
    · rw [List.mem_singleton.1 hp]
      obtain ⟨q, mm⟩ := k
      refine ⟨hs, fun hn => ?_, fun m hm => ?_⟩
      · have hn' : mm = none := hn
        rw [hn'] at hx
        exact readsAt_node hw hj (partAt_reads hx)
      · have hm' : mm = some m := hm
        rw [hm'] at hx
        obtain ⟨y, t, h1, h2⟩ := measureAt_node (by simpa only [State.partAt?] using hx)
        exact ⟨y, t, h1, readsAt_node hw hj h2⟩
  · rw [e]
    have hnodes := addNode_nodes acc.1 x (.val (.read ver k.1)) t hx
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact (h p hp).grow fun n hn => by
        show n ∈ (acc.1.addNode x (.val (.read ver k.1)) t).nodes
        rw [hnodes]
        exact List.mem_cons_of_mem _ hn
    · rw [List.mem_singleton.1 hp]
      refine ⟨hs, fun _ => ⟨t, ?_⟩, fun m hm => ?_⟩
      · show _ ∈ (acc.1.addNode x (.val (.read ver k.1)) t).nodes
        rw [hnodes]
        exact List.mem_cons_self
      · rw [hk] at hm
        cases hm

theorem foldl_placed (hl : StateLaws σ) {ver j : String} {ins : List String} {ty : σ.Ty} :
    ∀ (l : List PartKey) (acc : State σ × List (PartKey × String)), WF acc.1 →
      (⟨ver, .ver (.joined j ins), ty⟩ : SNode σ) ∈ acc.1.nodes →
      (∀ p ∈ acc.2, PartNode acc.1 ver p.1 p.2) →
      ∀ p ∈ (l.foldl (placePart ver) acc).2, PartNode (l.foldl (placePart ver) acc).1 ver p.1 p.2
  | [], _, _, _, h => h
  | k :: l, acc, w, hj, h => by
    rw [List.foldl_cons]
    have hq := placePart_wf (ver := ver) w hl k
    exact foldl_placed hl l _ hq.2 (hq.1.adds.nodes _ hj) (placePart_parts w.wellFormed hj h k)

theorem foldl_placed_facts (ver : String) : ∀ (l : List PartKey) (acc : State σ × List (PartKey × String)),
    (l.foldl (placePart ver) acc).1.facts = acc.1.facts ∧ Growing.Kept acc.1 (l.foldl (placePart ver) acc).1
  | [], acc => ⟨rfl, Growing.Kept.refl _⟩
  | k :: l, acc => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := foldl_placed_facts ver l (placePart ver acc k)
    have h3 : (placePart ver acc k).1.facts = acc.1.facts ∧ Growing.Kept acc.1 (placePart ver acc k).1 := by
      rcases placePart_cases ver acc k with e | ⟨x, _, _, e⟩ | ⟨x, t, _, _, hx, hmade, e⟩
      · rw [e]
        exact ⟨rfl, Growing.Kept.refl _⟩
      · rw [e]
        exact ⟨rfl, Growing.Kept.refl _⟩
      · rw [e]
        have hq := addNode_quiet acc.1 x (.read ver k.1) t
        refine ⟨addNode_facts _ _ _ _, hq.roots, hq.adds.joins, hq.known, hq.names, fun y hy => ?_⟩
        have hne := Growing.ne_entry_of_made hmade y
        have hy' : (acc.1.addNode x (.val (.read ver k.1)) t).has (entryVerName y) = true := hy
        unfold State.has at hy' ⊢
        rw [addNode_node?_ne acc.1 x _ t (Ne.symm hne)] at hy'
        exact hy'
    exact ⟨h1.trans h3.1, h3.2.trans h2⟩

/-- Each value an input passes for a placed part of a joined version has the
type and the content of the part. -/
theorem partEnds_same (laws : StateLaws σ) {st T : State σ} {v : SValuation} (hw : st.WellFormed = true)
    (hT : T.WellFormed = true) (hsub : ∀ n ∈ st.nodes, n ∈ T.nodes) {ver j : String} {ins : List String} {ty : σ.Ty}
    {i : Nat} (hj : (⟨ver, .ver (.joined j ins), ty⟩ : SNode σ) ∈ T.nodes) (htook : v.took j = some i)
    {placed : List (PartKey × String)} (hp : ∀ p ∈ placed, PartNode T ver p.1 p.2) :
    ∀ p ∈ partEnds T st ins ty i placed, Same v st T p.1 p.2 := by
  intro p h
  unfold partEnds at h
  split at h
  · rename_i u hu
    split at h
    · rename_i hty
      obtain ⟨⟨k, x⟩, hkx, h⟩ := List.mem_filterMap.1 h
      dsimp only at h
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨e, he, h⟩ := h
      split at h
      · rename_i a b ha hb
        split at h
        · rename_i hab
          have ep : (e, x) = p := Option.some.inj h
          rw [← ep]
          have eab : a = b := laws.same_ty _ _ hab
          have htu : st.tyOf u = some ty := by
            cases htt : st.tyOf u with
            | none => rw [htt] at hty; simp at hty
            | some t =>
              rw [htt] at hty
              rw [laws.same_ty ty t (by simpa using hty)]
          have htv : T.tyOf ver = some ty := tyOf_of_mem (wf_parts hT).1 hj
          have huh : st.has u = true := by
            unfold State.tyOf at htu
            unfold State.has
            cases hn : st.node? u with
            | none => rw [hn] at htu; cases htu
            | some n => rfl
          have hcont : contentIn (evalAll σ v st) u = contentIn (evalAll σ v T) ver := by
            have h1 : contentIn (evalAll σ v T) ver = evalNode σ v (evalAll σ v T) T.tyOf
                ⟨ver, .ver (.joined j ins), ty⟩ := Growing.node_content hT v hj
            rw [h1, joined_content T v _ _ _ htook hu]
            obtain ⟨n, hn, en⟩ := node_of_has huh
            rw [← en]
            exact (content_sub v hw hT hsub n hn).symm
          have hP := hp _ hkx
          obtain ⟨q, mm⟩ := k
          have hs : ∀ z ∈ q.subscripts, contentIn (evalAll σ v st) z = contentIn (evalAll σ v T) z := by
            intro z hz
            have h0 : q.subscripts = [] := hP.subs
            rw [h0] at hz
            cases hz
          cases mm with
          | none => exact same_read laws v hw hT (partAt_reads he) (Or.inr (hP.value rfl)) htu htv hcont hs
          | some m =>
            obtain ⟨y, t, hey, hr⟩ := measureAt_node (by simpa only [State.partAt?] using he)
            obtain ⟨y', t', hx, hr'⟩ := hP.measure m rfl
            have S := same_read laws v hw hT hr (Or.inr hr') htu htv hcont hs
            have h1 : st.tyOf e = some t := tyOf_of_mem (wf_parts hw).1 hey
            have h2 : T.tyOf x = some t' := tyOf_of_mem (wf_parts hT).1 hx
            rw [ha] at h1
            rw [hb] at h2
            have ett : t' = t := by
              rw [← Option.some.inj h1, ← Option.some.inj h2, eab]
            rw [ett] at hx
            exact same_measure v hw hT S hey hx
        · cases h
      · cases h
    · cases h
  · cases h

/-! ## The bounds -/

theorem partBound_ge {T st : State σ} {inputs : List (State σ × List (String × String))} {f : PartForm} {c : Int}
    (h : partBound σ T inputs f = some c) {ends : List (String × String)} (hin : (st, ends) ∈ inputs)
    (hs : partInput st ends f = true) : ∃ d, partSup σ st ends f = some d ∧ d ≤ c := by
  unfold partBound at h
  split at h
  · rename_i a l hm
    dsimp only at h
    have hc : l.foldl max a = c := by
      split at h
      · split at h
        · exact Option.some.inj h
        · cases h
      · exact Option.some.inj h
    obtain ⟨d, hd, e⟩ := mapM_mem _ _ hm _ (List.mem_map.2 ⟨(st, ends), List.mem_filter.2 ⟨hin, hs⟩, rfl⟩)
    refine ⟨d, e, ?_⟩
    rw [← hc]
    rcases List.mem_cons.1 hd with e' | hd
    · rw [e']
      exact (foldl_max l a).1
    · exact (foldl_max l a).2 d hd
  · cases h

/-- Recover the supremum on the input taken, even if a different input
proposed this form. For an unconditional bound every input qualifies. -/
theorem selectedPartSup {st fork : State σ} {remaining : List (Nat × State σ)}
    {ver : JoinedVer σ} {placed : State σ × List (PartKey × String)} {i : Nat}
    {b : PartForm × Int} (hb : b ∈ verBounds σ fork remaining ver placed)
    (hst : (i, st) ∈ remaining)
    (eligible : partInput st (partEnds placed.1 st ver.2.1 ver.2.2 i placed.2) b.1 = true) :
    ∃ d, partSup σ st (partEnds placed.1 st ver.2.1 ver.2.2 i placed.2) b.1 = some d ∧ d ≤ b.2 := by
  unfold verBounds at hb
  dsimp only at hb
  obtain ⟨f, _, hf⟩ := List.mem_filterMap.1 hb
  rw [Option.map_eq_some_iff] at hf
  obtain ⟨c, hc, e⟩ := hf
  subst e
  have hin : (st, partEnds placed.1 st ver.2.1 ver.2.2 i placed.2) ∈ verInputs remaining ver placed :=
    List.mem_map.2 ⟨(i, st), hst, rfl⟩
  exact partBound_ge hc hin eligible

theorem bounds_true {st fork : State σ} {v : SValuation} {entry now : Store} {history : σ.History}
    {remaining : List (Nat × State σ)} {ver : JoinedVer σ} {placed : State σ × List (PartKey × String)}
    (A : Arrived st placed.1 v entry now history []) (laws : StateLaws σ) {i : Nat} (hst : (i, st) ∈ remaining)
    (hE : ∀ p ∈ partEnds placed.1 st ver.2.1 ver.2.2 i placed.2, Same v st placed.1 p.1 p.2) :
    ∀ b ∈ verBounds σ fork remaining ver placed,
      (∀ x w, b.1.route = some (x, w) →
        Holds σ.toRelSetting (frameOf σ placed.1 (evalAll σ v placed.1) entry now history) (routeTest x w)) →
      evalRel σ.toRelSetting (frameOf σ placed.1 (evalAll σ v placed.1) entry now history)
        (.cmp .le b.1.F.toTerm (.lit 128 true b.2)) = some true := by
  intro b hb hsel
  obtain ⟨d, hd, hle⟩ := selectedPartSup hb hst (input_selected A hE hsel)
  have h := holds_le.1 (part_sup A laws hE hsel hd)
  exact holds_le.2 ⟨h.1, Int.le_trans h.2 hle⟩

/-- Two states with the same nodes give one frame. -/
theorem frame_nodes {S T : State σ} (h : S.nodes = T.nodes) (v : SValuation) (entry now : Store)
    (history : σ.History) :
    frameOf σ S (evalAll σ v S) entry now history = frameOf σ T (evalAll σ v T) entry now history := by
  have e1 : S.tyOf = T.tyOf := by
    funext x
    unfold State.tyOf State.node?
    rw [h]
  have e2 : evalAll σ v S = evalAll σ v T := by
    unfold evalAll
    rw [h, e1]
  unfold frameOf
  rw [h, e2]

theorem addPart_facts (ver : String) (S : State σ) (b : (PartForm × Int) × Nat) {f : Fact}
    (h : f ∈ (addPart ver S b).facts) :
    f ∈ S.facts ∨ (f.cond = [] ∧ f.source = .join ∧ f.route = b.1.1.route ∧
      f.stated = .rel (.cmp .le b.1.1.F.toTerm (.lit 128 true b.1.2))) := by
  unfold addPart State.addRead at h
  split at h
  · unfold State.addFact at h
    split at h
    · exact Or.inl h
    · rcases List.mem_append.1 h with h | h
      · exact Or.inl h
      · rw [List.mem_singleton.1 h]
        exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
  · exact Or.inl h

theorem foldl_addPart_facts (ver : String) : ∀ (l : List ((PartForm × Int) × Nat)) (S : State σ) {f : Fact},
    f ∈ (l.foldl (addPart ver) S).facts →
      f ∈ S.facts ∨ ∃ b ∈ l, f.cond = [] ∧ f.source = .join ∧ f.route = b.1.1.route ∧
        f.stated = .rel (.cmp .le b.1.1.F.toTerm (.lit 128 true b.1.2))
  | [], _, _, h => Or.inl h
  | b :: l, S, f, h => by
    rw [List.foldl_cons] at h
    rcases foldl_addPart_facts ver l _ h with h | ⟨b', hb', h⟩
    · rcases addPart_facts ver S b h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨b, List.mem_cons_self, h⟩
    · exact Or.inr ⟨b', List.mem_cons_of_mem _ hb', h⟩

theorem addPart_kept (ver : String) (S : State σ) (b : (PartForm × Int) × Nat) :
    Growing.Kept S (addPart ver S b) := by
  unfold addPart State.addRead
  split
  · exact Growing.addFact_kept _ _ _ _ _ _
  · exact Growing.Kept.refl S

/-- An arrival that took an input the join keeps, whose state covers it. -/
structure Took (st : State σ) (a : ArrivalAt σ) (v : SValuation) (remaining : List (Nat × State σ)) (j : String)
    (i : Nat) : Prop where
  wf : st.WellFormed = true
  facts : FactsHold σ st v a.entry a.store a.history
  carried : CarriedHold σ st v a.entry a.store a.history
  stores : ConstantsInStore σ.toRelSetting (frameOf σ st (evalAll σ v st) a.entry a.store a.history)
  mem : (i, st) ∈ remaining
  took : v.took j = some i

/-- Each fact the parts of a joined version add is true at the arrival. -/
theorem verParts_facts (laws : StateLaws σ) {st S fork : State σ} {a : ArrivalAt σ} {v : SValuation}
    {remaining : List (Nat × State σ)} {j : String} {i : Nat} (H : Took st a v remaining j i) (w : WF S)
    (hsub : ∀ n ∈ st.nodes, n ∈ S.nodes) {ver : JoinedVer σ}
    (hj : (⟨ver.1, .ver (.joined j ver.2.1), ver.2.2⟩ : SNode σ) ∈ S.nodes) :
    ∀ f ∈ (verParts σ fork remaining S ver).facts,
      f ∈ S.facts ∨ (f.cond = [] ∧ Growing.FactTrue (verParts σ fork remaining S ver) a v f) := by
  unfold verParts
  split
  · exact fun f hf => Or.inl hf
  · have hP : QuietWF S (verPlaced remaining S ver).1 := foldl_placePart_wf laws ver.1 _ (S, []) w
    have hjP := hP.1.adds.nodes _ hj
    have hparts : ∀ p ∈ (verPlaced remaining S ver).2, PartNode (verPlaced remaining S ver).1 ver.1 p.1 p.2 :=
      foldl_placed laws _ (S, []) w hj fun p hp => by cases hp
    have hfacts : (verPlaced remaining S ver).1.facts = S.facts := (foldl_placed_facts ver.1 _ (S, [])).1
    have hnodes : ∀ n ∈ st.nodes, n ∈ (verPlaced remaining S ver).1.nodes :=
      fun n hn => hP.1.adds.nodes n (hsub n hn)
    have hE := partEnds_same laws H.wf hP.2.wellFormed hnodes hjP H.took hparts
    have A : Arrived st (verPlaced remaining S ver).1 v a.entry a.store a.history [] :=
      { wf := H.wf, wfJ := hP.2.wellFormed, sub := hnodes, facts := H.facts, carried := H.carried
        stores := H.stores, apart := List.Pairwise.nil, joined := fun b hb => by cases hb }
    have hB := bounds_true (fork := fork) A laws H.mem hE
    have hF := factsWF_foldl (g := addPart ver.1) hP.2
      (verBounds σ fork remaining ver (verPlaced remaining S ver)).zipIdx fun s _ ws b _ => addPart_wf ws ver.1 b
    have hfr := frame_nodes hF.1.nodes v a.entry a.store a.history
    intro f hf
    rcases foldl_addPart_facts ver.1 _ _ hf with hf | ⟨b, hb, hc, hsrc, hr, hs⟩
    · rw [hfacts] at hf
      exact Or.inl hf
    · refine Or.inr ⟨hc, fun _ => ⟨fun hsel => ?_, fun hty => ?_,
        Fact.exitDefined_of_none (Fact.noExit (by rw [hsrc]; decide))⟩⟩
      · rw [hfr] at hsel ⊢
        have hb' : b.1 ∈ verBounds σ fork remaining ver (verPlaced remaining S ver) :=
          mem_of_mem_zipIdx (x := b.1) (k := b.2) hb
        rw [hs]
        refine hB b.1 hb' fun x tag hxt => ?_
        unfold Fact.Selected at hsel
        rw [hr, hxt] at hsel
        exact hsel
      · rw [hsrc] at hty
        cases hty

theorem verParts_kept (fork : State σ) (remaining : List (Nat × State σ)) (S : State σ) (ver : JoinedVer σ) :
    Growing.Kept S (verParts σ fork remaining S ver) := by
  unfold verParts
  split
  · exact Growing.Kept.refl S
  · exact (foldl_placed_facts ver.1 _ (S, [])).2.trans (Growing.foldl_kept (addPart_kept ver.1) _ _)

/-- The last stage of a join adds facts with no condition that are true at
the arrival. -/
theorem foldl_verParts_facts (laws : StateLaws σ) {st fork : State σ} {a : ArrivalAt σ} {v : SValuation}
    {remaining : List (Nat × State σ)} {j : String} {i : Nat} (H : Took st a v remaining j i) :
    ∀ (l : List (JoinedVer σ)) (S : State σ), WF S → (∀ n ∈ st.nodes, n ∈ S.nodes) →
      (∀ ver ∈ l, (⟨ver.1, .ver (.joined j ver.2.1), ver.2.2⟩ : SNode σ) ∈ S.nodes) →
      FactsHold σ S v a.entry a.store a.history →
      FactsHold σ (l.foldl (verParts σ fork remaining) S) v a.entry a.store a.history ∧
        ∀ f ∈ (l.foldl (verParts σ fork remaining) S).facts, f ∈ S.facts ∨ f.cond = []
  | [], _, _, _, _, h => ⟨h, fun _ hf => Or.inl hf⟩
  | ver :: l, S, w, hsub, hj, h => by
    rw [List.foldl_cons]
    have hq := verParts_wf laws w fork remaining ver
    have hf := verParts_facts (fork := fork) laws H w hsub (hj ver List.mem_cons_self)
    have h' : FactsHold σ (verParts σ fork remaining S ver) v a.entry a.store a.history :=
      Growing.factsHold_grow v w.wellFormed hq.2.wellFormed hq.1.adds.nodes h fun f hm => (hf f hm).imp id (·.2)
    obtain ⟨h1, h2⟩ := foldl_verParts_facts laws H l _ hq.2 (fun n hn => hq.1.adds.nodes n (hsub n hn))
      (fun ver' hv => hq.1.adds.nodes _ (hj ver' (List.mem_cons_of_mem _ hv))) h'
    refine ⟨h1, fun f hm => ?_⟩
    rcases h2 f hm with hm | hm
    · exact (hf f hm).imp id (·.1)
    · exact Or.inr hm

theorem joinedVers_mem {S : State σ} {j : String} {ver : JoinedVer σ} (h : ver ∈ joinedVers j S) :
    (⟨ver.1, .ver (.joined j ver.2.1), ver.2.2⟩ : SNode σ) ∈ S.nodes := by
  unfold joinedVers at h
  obtain ⟨⟨r, x⟩, _, h⟩ := List.mem_filterMap.1 h
  dsimp only at h
  split at h
  · rename_i nm j' ins ty hn
    split at h
    · rename_i hj
      have hj' : j' = j := by simpa using hj
      have e : (x, ins, ty) = ver := Option.some.inj h
      obtain ⟨hm, hnm⟩ := node?_mem hn
      have hx : nm = x := hnm
      rw [← e]
      rw [hj', hx] at hm
      exact hm
    · cases h
  · cases h

open JoinStages (mem_joinRemaining) in
/-- A join keeps covered an arrival its earlier stages cover, and what the
last stage adds has no condition. -/
theorem parts_cover {j : String} {fork : State σ} {inputs : List (State σ)} {i : Nat} {st : State σ}
    {a : ArrivalAt σ} {v : SValuation} (laws : StateLaws σ) (hjf : joinFormed j fork inputs = true)
    (hin : ∀ s ∈ inputs, s.WellFormed = true) (hi : inputs[i]? = some st) (htook : a.took j = some i)
    (hcov : CoversUnder σ st a v) (hff : fork.facts ⊆ st.facts) (hfc : fork.carried ⊆ st.carried)
    (hcar : CarriedHold σ st v a.entry a.store a.history)
    (hstores : ConstantsInStore σ.toRelSetting (frameOf σ st (evalAll σ v st) a.entry a.store a.history)) :
    CoversUnder σ (join σ j fork inputs) a v ∧ CarriedHold σ (join σ j fork inputs) v a.entry a.store a.history ∧
      ∀ f ∈ (join σ j fork inputs).facts, f ∈ (joinWhole σ j fork inputs).facts ∨ f.cond = [] := by
  obtain ⟨hJ, hext⟩ := wholeExtends σ laws j fork inputs hjf hin
  obtain ⟨hcW, hcarW⟩ := wholeKeepsCovered_of (wholeBoundsHold_of (wholeExtends σ)) (wholeExtends σ) j fork inputs i st a
    laws hjf hin hi htook hff hfc v hcov hcar hstores
  have hw := hin st (List.mem_of_getElem? hi)
  have hbasis := JoinCovered.basis_kept laws hw hcov hstores
  have hW := wellFormed_iff.1 hJ
  have hQ := join_parts_wf laws hW
  have H : Took st a v (joinRemaining σ inputs) j i :=
    { wf := hw, facts := hcov.2.2.2.2, carried := hcar, stores := hstores
      mem := mem_joinRemaining.2 ⟨hi, hbasis⟩, took := by rw [hcov.1]; exact htook }
  obtain ⟨h1, h2⟩ := foldl_verParts_facts (fork := fork) laws H (joinedVers j (joinWhole σ j fork inputs))
    (joinWhole σ j fork inputs) hW (hext i st hi (Or.inl hbasis)).1 (fun ver hv => joinedVers_mem hv) hcW.2.2.2.2
  have hK : Growing.Kept (joinWhole σ j fork inputs) (join σ j fork inputs) :=
    Growing.foldl_kept (verParts_kept fork (joinRemaining σ inputs)) _ _
  refine ⟨⟨hcW.1, hcW.2.1, ?_, Growing.roots_grow hJ hQ.2.wellFormed hQ.1.adds.nodes hK.roots hK.known hK.names
    hK.entry hcW, h1⟩, fun c hc => ?_, h2⟩
  · intro e he hh
    rw [hK.joins] at he
    exact hcW.2.2.1 e he hh
  · rw [hQ.1.carried] at hc
    exact (holds_sub v hJ hQ.2.wellFormed hQ.1.adds.nodes a.entry a.store a.history (.rel c.rel)
      (carried_reads hJ hc) rfl).1 (hcarW c hc)

end Parts

open StateProof.Parts in
/-- STATE-4: each bound a join records and each form it carries holds. -/
theorem joinBoundsHold_of (hT : TransfersExtend) : JoinBoundsHold := by
  intro σ j fork inputs i st a v laws hjf hin hi htook hcov hff hfc hcar hstores hkept
  obtain ⟨hc, hcJ, hnew⟩ := parts_cover laws hjf hin hi htook hcov hff hfc hcar hstores
  have hJ := ((hT σ (fun _ _ => false) laws).2.2.2.2.2.2 j fork inputs hjf hin).1
  obtain ⟨hW, _⟩ := Extend.wholeExtends σ laws j fork inputs hjf hin
  have hsub : ∀ n ∈ (joinWhole σ j fork inputs).nodes, n ∈ (join σ j fork inputs).nodes :=
    fun n hn => (JoinStages.join_whole_grows j fork inputs).nodes.subset hn
  refine ⟨fun fact hf hsrc hnone hsel => ?_, hcJ⟩
  rcases hnew fact hf with h | h
  · have ok := (wf_parts hW).2.2.2 fact h
    exact (holds_sub v hW hJ hsub a.entry a.store a.history fact.stated ok.1 ok.2).1
      ((wholeBoundsHold_of (Extend.wholeExtends σ) j fork inputs i st a v laws hjf hin hi htook hcov hff hfc hcar
        hstores hkept).1 fact h hsrc hnone)
  · refine (hc.2.2.2.2 fact hf ?_).1 hsel
    rw [h]
    rfl

open StateProof.Parts in
/-- STATE-4's join keeps an arrival covered that took an input whose state
covers it, and the forms it carries hold. -/
theorem joinKeepsCovered_of (hB : JoinBoundsHold) (_ : TransfersExtend) : JoinKeepsCovered := by
  intro σ j fork inputs i st a laws hjf hin hi htook hff hfc v hcov hcar hstores
  obtain ⟨hc, _, _⟩ := parts_cover laws hjf hin hi htook hcov hff hfc hcar hstores
  have hbasis := JoinCovered.basis_kept laws (hin st (List.mem_of_getElem? hi)) hcov hstores
  exact ⟨hc, (hB σ j fork inputs i st a v laws hjf hin hi htook hcov hff hfc hcar hstores hbasis).2⟩

end StateProof
end Kernel

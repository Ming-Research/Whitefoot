module

public import Whitefoot.StateProof.ReadMap.Read

/-!
# A clause and its rewrite over values

A relation of the form and its rewrite have one truth value, and form reads that are all defined
in both frames or in neither (`RelMeans`). A range clause and its rewrite are walked together,
binder by binder (`walk_map`): each binder's ends have one value in the two frames, so both walks
take the same tuples, and at each tuple the bound variables have the same values, in the second
frame under the names the renaming gives them (`Walk`). A read use agrees only at the tuples its
binders reach, and the walk is at one of them.
-/

@[expose] public section


namespace Kernel
namespace ReadMapProof

open RelSubst

variable {σ : StateSetting}

/-! ## Where the walk over a range clause has got to -/

theorem underBinders_append {τ : RelSetting} (P : RelFrame τ → Prop) (b : Binder) :
    ∀ (pre : List Binder) (f : RelFrame τ), underBinders τ P f (pre ++ [b]) →
      underBinders τ (fun g => ∀ lo hi, evalInt τ g b.lo = some lo → evalInt τ g b.hi = some hi →
        ∀ z, lo ≤ z → z < hi → P (g.bind b.var z)) f pre
  | [], _, h => h
  | _ :: pre, _, h => fun lo hi h1 h2 z h3 h4 => underBinders_append P b pre _ (h lo hi h1 h2 z h3 h4)

/-- The two walks after the binders `pre`: `V` are their variables, read
under the names `V'`, and `fb` and `gb` give both the values of one tuple,
which `pre` reaches from `F`. -/
structure Walk (av U : List String) (F : RelFrame σ.toRelSetting) (pre : List Binder) (V V' : List String)
    (ren : List (String × Term)) (used : List String) (fb gb : List (String × Int)) : Prop where
  renamed : Renamed av U V V' ren used
  vars : ∀ x, x ∈ V ↔ x ∈ pre.map (·.var)
  vals : ∀ x ∈ V, ∃ z v, img ren x = .name v ∧ v ∈ V' ∧ List.lookup x fb = some z ∧ List.lookup v gb = some z
  src : ∀ x, x ∉ V → List.lookup x fb = none
  tgt : ∀ v, v ∉ V' → List.lookup v gb = none
  reach : ∀ P : RelFrame σ.toRelSetting → Prop, underBinders σ.toRelSetting P F pre → P (fr F fb)

theorem fr_self {F : RelFrame σ.toRelSetting} (h : F.bound = []) : fr F [] = F := by
  have h1 : ∀ b, b = F.bound → fr F b = F := by
    intro b hb
    subst hb
    rfl
  exact h1 [] h.symm

theorem Walk.start {av U : List String} {F : RelFrame σ.toRelSetting} (h : F.bound = []) :
    Walk av U F [] [] [] [] U [] [] := by
  refine ⟨Renamed.start av U, fun x => by simp, fun x hx => by simp at hx, fun _ _ => rfl, fun _ _ => rfl,
    fun P hP => ?_⟩
  rw [fr_self h]
  exact hP

theorem Walk.congr {av U V W V' : List String} {F : RelFrame σ.toRelSetting} {pre : List Binder}
    {ren : List (String × Term)} {used : List String} {fb gb : List (String × Int)}
    (h : Walk av U F pre V V' ren used fb gb) (hV : ∀ x, x ∈ W ↔ x ∈ V) :
    Walk av U F pre W V' ren used fb gb :=
  ⟨h.renamed.congr hV (fun _ => Iff.rfl), fun x => (hV x).trans (h.vars x), fun x hx => h.vals x ((hV x).1 hx),
    fun x hx => h.src x (fun h1 => hx ((hV x).2 h1)), h.tgt, h.reach⟩

/-- The walks after one more binder, at one value of its range. -/
theorem Walk.step {av U V V' : List String} {F : RelFrame σ.toRelSetting} {pre : List Binder}
    {ren : List (String × Term)} {used : List String} {fb gb : List (String × Int)}
    (h : Walk av U F pre V V' ren used fb gb) (hav : ∀ w ∈ av, w ∈ U) {b : Binder} (hb : b.var ∈ U)
    {lo hi z : Int} (hlo : evalInt σ.toRelSetting (fr F fb) b.lo = some lo)
    (hhi : evalInt σ.toRelSetting (fr F fb) b.hi = some hi) (h1 : lo ≤ z) (h2 : z < hi) :
    Walk av U F (pre ++ [b]) (b.var :: V) (rv av used b :: V') (rren ren b.var (rv av used b))
      (rv av used b :: used) ((b.var, z) :: fb) ((rv av used b, z) :: gb) := by
  obtain ⟨hr, hne⟩ := h.renamed.step hav hb
  refine ⟨hr, fun x => ?_, fun x hx => ?_, fun x hx => ?_, fun v hv => ?_, fun P hP => ?_⟩
  · rw [List.map_append, List.mem_append, List.mem_cons, h.vars x]
    simp only [List.map_cons, List.map_nil, List.mem_singleton]
    exact Or.comm
  · by_cases hxb : x = b.var
    · rw [hxb]
      exact ⟨z, rv av used b, img_rren_self ren b.var _, List.mem_cons_self, lookup_cons_eq, lookup_cons_eq⟩
    · have hxV := (List.mem_cons.1 hx).resolve_left hxb
      obtain ⟨y, v, h3, h4, h5, h6⟩ := h.vals x hxV
      exact ⟨y, v, by rw [img_rren_ne ren hxb, h3], List.mem_cons_of_mem _ h4,
        by rw [lookup_cons_ne hxb, h5], by rw [lookup_cons_ne (hne x hxV hxb v h3), h6]⟩
  · rw [lookup_cons_ne (fun h3 => hx (by rw [h3]; exact List.mem_cons_self))]
    exact h.src x (fun h3 => hx (List.mem_cons_of_mem _ h3))
  · rw [lookup_cons_ne (fun h3 => hv (by rw [h3]; exact List.mem_cons_self))]
    exact h.tgt v (fun h3 => hv (List.mem_cons_of_mem _ h3))
  · have h3 := h.reach _ (underBinders_append P b pre F hP)
    exact h3 lo hi hlo hhi z h1 h2

/-- A read use whose frames agree, and which is read as a name to avoid. -/
def UseIn (av : List String) (m : ReadMap) (F G : RelFrame σ.toRelSetting) (u : ReadUse) : Prop :=
  u.Agrees σ m F G ∧ ∀ y, u.mapped m = some y → y ∈ av

/-! ## The uses of a term -/

section Uses

variable {V : List String} {pre : List Binder}

mutual
/-- A term's uses begin at names of the term that are no bound variables. -/
theorem uses_free (hV : ∀ x, pre.any (·.var == x) = false → x ∉ V) :
    ∀ (n whole : Term), Good V n → ∀ u ∈ Term.usesIn pre whole n,
      u.scope = pre ∧ u.root ∈ Frames.occ n ∧ u.root ∉ V
  | .lit .., _, _, u, hu => by simp [Term.usesIn] at hu
  | .flt .., _, _, u, hu => by simp [Term.usesIn] at hu
  | .name x, whole, _, u, hu => by
    cases hx : pre.any (·.var == x) with
    | true => simp [Term.usesIn, hx] at hu
    | false =>
      have hu' : u = ⟨pre, x, whole, none⟩ := by simpa [Term.usesIn, hx] using hu
      rw [hu']
      exact ⟨rfl, by simp [Frames.occ], hV x hx⟩
  | .entry t, whole, hg, u, hu => by
    obtain ⟨x, rfl⟩ := hg
    cases hx : pre.any (·.var == x) with
    | true => simp [Term.usesIn, hx] at hu
    | false =>
      have hu' : u = ⟨pre, x, whole, none⟩ := by simpa [Term.usesIn, hx] using hu
      rw [hu']
      exact ⟨rfl, by simp [Frames.occ], hV x hx⟩
  | .field t _, whole, hg, u, hu => uses_free hV t whole hg u hu
  | .payload t _ _, whole, hg, u, hu => uses_free hV t whole hg u hu
  | .measure t _, whole, hg, u, hu => uses_free hV t whole hg u hu
  | .deref t, whole, hg, u, hu => by
    obtain ⟨x, hx, rfl | rfl⟩ := hg
    · have hu' : u = ⟨pre, x, whole, some false⟩ := by simpa [Term.usesIn] using hu
      rw [hu']
      exact ⟨rfl, by simp [Frames.occ], hx⟩
    · have hu' : u = ⟨pre, x, whole, some true⟩ := by simpa [Term.usesIn] using hu
      rw [hu']
      exact ⟨rfl, by simp [Frames.occ], hx⟩
  | .index t i, whole, hg, u, hu => by
    have hu' : u ∈ Term.usesIn pre whole t ++ Term.usesIn pre i i := hu
    rcases List.mem_append.1 hu' with h | h
    · obtain ⟨h1, h2, h3⟩ := uses_free hV t whole hg.1 u h
      exact ⟨h1, List.mem_append.2 (Or.inl h2), h3⟩
    · obtain ⟨h1, h2, h3⟩ := uses_free hV i i hg.2 u h
      exact ⟨h1, List.mem_append.2 (Or.inr h2), h3⟩
  | .row _ _ args, _, hg, u, hu => usesTs_free hV args hg u hu
  | .add a b, _, hg, u, hu => by
    have hu' : u ∈ Term.usesIn pre a a ++ Term.usesIn pre b b := hu
    rcases List.mem_append.1 hu' with h | h
    · obtain ⟨h1, h2, h3⟩ := uses_free hV a a hg.1 u h
      exact ⟨h1, List.mem_append.2 (Or.inl h2), h3⟩
    · obtain ⟨h1, h2, h3⟩ := uses_free hV b b hg.2 u h
      exact ⟨h1, List.mem_append.2 (Or.inr h2), h3⟩
  | .sub a b, _, hg, u, hu => by
    have hu' : u ∈ Term.usesIn pre a a ++ Term.usesIn pre b b := hu
    rcases List.mem_append.1 hu' with h | h
    · obtain ⟨h1, h2, h3⟩ := uses_free hV a a hg.1 u h
      exact ⟨h1, List.mem_append.2 (Or.inl h2), h3⟩
    · obtain ⟨h1, h2, h3⟩ := uses_free hV b b hg.2 u h
      exact ⟨h1, List.mem_append.2 (Or.inr h2), h3⟩
  | .mul a b, _, hg, u, hu => by
    have hu' : u ∈ Term.usesIn pre a a ++ Term.usesIn pre b b := hu
    rcases List.mem_append.1 hu' with h | h
    · obtain ⟨h1, h2, h3⟩ := uses_free hV a a hg.1 u h
      exact ⟨h1, List.mem_append.2 (Or.inl h2), h3⟩
    · obtain ⟨h1, h2, h3⟩ := uses_free hV b b hg.2 u h
      exact ⟨h1, List.mem_append.2 (Or.inr h2), h3⟩

theorem usesTs_free (hV : ∀ x, pre.any (·.var == x) = false → x ∉ V) :
    ∀ ts : Terms, GoodTs V ts → ∀ u ∈ Terms.usesIn pre ts,
      u.scope = pre ∧ u.root ∈ Frames.occs ts ∧ u.root ∉ V
  | .nil, _, u, hu => by simp [Terms.usesIn] at hu
  | .cons t r, hg, u, hu => by
    have hu' : u ∈ Term.usesIn pre t t ++ Terms.usesIn pre r := hu
    rcases List.mem_append.1 hu' with h | h
    · obtain ⟨h1, h2, h3⟩ := uses_free hV t t hg.1 u h
      exact ⟨h1, List.mem_append.2 (Or.inl h2), h3⟩
    · obtain ⟨h1, h2, h3⟩ := usesTs_free hV r hg.2 u h
      exact ⟨h1, List.mem_append.2 (Or.inr h2), h3⟩
end

end Uses

/-! ## A relation at one tuple -/

section Relation

variable {av U V V' used bd : List String} {F G : RelFrame σ.toRelSetting} {pre : List Binder}
  {ren : List (String × Term)} {fb gb : List (String × Int)} {m : ReadMap}

theorem any_var {pre : List Binder} {x : String} : pre.any (·.var == x) = true ↔ x ∈ pre.map (·.var) := by
  simp only [List.any_eq_true, List.mem_map, beq_iff_eq]

theorem Walk.rename (hW : Walk av U F pre V V' ren used fb gb) : Rename V (img ren) :=
  ⟨hW.renamed.name, hW.renamed.keep⟩

theorem Walk.bnd (hW : Walk av U F pre V V' ren used fb gb) (hbd : ∀ v, bd.contains v = true ↔ v ∈ V') :
    Bnd pre fb gb (img ren) bd := by
  intro x hx
  obtain ⟨z, v, h1, h2, h3, h4⟩ := hW.vals x ((hW.vars x).2 (any_var.1 hx))
  exact ⟨z, v, h1, (hbd v).2 h2, h3, h4⟩

theorem Walk.use (hW : Walk av U F pre V V' ren used fb gb) (hbd : ∀ v, bd.contains v = true ↔ v ∈ V')
    {u : ReadUse} (hs : u.scope = pre) (hU : u.root ∈ U) (hV : u.root ∉ V) (h : UseIn av m F G u) :
    UseOk m F G fb gb (img ren) bd u := by
  have hV' : u.root ∉ V' := hW.renamed.free hU hV
  refine ⟨hW.renamed.keep _ hV, ?_, hW.src _ hV, hW.tgt _ hV', fun y hy => ?_, h.1, fun P hP => ?_⟩
  · cases hc : bd.contains u.root with
    | false => rfl
    | true => exact absurd ((hbd _).1 hc) hV'
  · exact hW.tgt y (fun hy' => (hW.renamed.apart y hy').1 (h.2 y hy))
  · rw [hs] at hP
    exact hW.reach P hP

/-- What a term means in the two frames, in formation's form. -/
structure TermMeans (f g : RelFrame σ.toRelSetting) (n n' : Term) : Prop where
  means : Means f g n n'
  normal : n'.normAt false = n'

/-- At each tuple the original checked rewrite still names its extent
node. Renaming keeps that name free. The source reads the retained
count, so neither the value nor the domain proof needs a dereference. -/
theorem count_means {F G : RelFrame σ.toRelSetting} {c : Contract} {m : ReadMap}
    {u : ReadUse} (h : u.CountAgrees σ c m F G)
    (fb gb : List (String × Int)) (bound : List String)
    (apart : ∀ z, u.mapped m = some z → List.lookup z gb = none) :
    TermMeans (fr F fb) (fr G gb)
      (u.term.withCounts (ArgumentCounts.under (contractCount σ c F) u.scope))
      (u.term.toValues m bound) := by
  obtain ⟨available, fresh, n, z, e, retained, len, mapped, found, held, ty⟩ := h
  obtain ⟨early, _, _, _, _, _, _, direct, _⟩ := available
  have outside : u.scope.any (·.var == u.root) = false := by
    simp [List.any_eq_false, fresh]
  have count : ArgumentCounts.under (contractCount σ c F) u.scope u.root = some n := by
    simpa only [ArgumentCounts.under, outside, Bool.false_eq_true, ↓reduceIte] using retained
  rw [Term.withCounts_direct direct count, Term.toValues_directLength direct len]
  have free : List.lookup z (fr G gb).bound = none := apart z mapped
  have look : (fr G gb).lookup z = some e := found
  refine ⟨⟨?_, ?_, fun neg v => ?_, ?_⟩, rfl⟩
  · rw [evalVal, evalVal, free, look, held]
    rfl
  · rw [typeOf, typeOf, RelFrame.tyOf, free, look, ty]
  · rw [readAt, readAt, free, look, held]
    exact (isV_int (σ := σ) neg v e.root 64 false n e.ty false).symm
  · simp [Term.formedReads, Term.definedIn, Term.hasStep]

theorem TermMeans.defined {f g : RelFrame σ.toRelSetting} {n n' : Term} (h : TermMeans f g n n') :
    (∀ r ∈ n.formedReads, r.definedIn σ.toRelSetting f = true) ↔
      ∀ r ∈ n'.reads, r.definedIn σ.toRelSetting g = true := by
  have hn : n'.reads = n'.formedReads := congrArg Term.formedReads h.normal
  rw [hn]
  exact h.means.reads

theorem good_term (hW : Walk av U F pre V V' ren used fb gb) {t : Term} (a : Bool) (hs : Shaped V t)
    (hst : (Term.toValues m bd ((mapT (img ren) t).normAt a)).stable = true) :
    Good V (t.normAt a) ∧ Term.toValues m bd ((mapT (img ren) t).normAt a) = tv m bd (img ren) (t.normAt a) := by
  have he := norm_rename hW.renamed.name t a
  rw [he] at hst ⊢
  exact ⟨good_of hW.rename _ (normal_normAt a t) (shaped_norm t a hs) hst, rfl⟩

theorem use_term (hW : Walk av U F pre V V' ren used fb gb) (hbd : ∀ v, bd.contains v = true ↔ v ∈ V')
    {t : Term} (a : Bool) (hg : Good V (t.normAt a)) (hocc : ∀ y ∈ Frames.occ t, y ∈ U)
    (hu : ∀ u ∈ Term.usesIn pre (t.normAt a) (t.normAt a), UseIn av m F G u) :
    ∀ u ∈ Term.usesIn pre (t.normAt a) (t.normAt a), UseOk m F G fb gb (img ren) bd u := by
  intro u h
  have hV : ∀ x, pre.any (·.var == x) = false → x ∉ V := by
    intro x hx hxV
    rw [any_var.2 ((hW.vars x).1 hxV)] at hx
    cases hx
  obtain ⟨h1, h2, h3⟩ := uses_free hV _ _ hg u h
  rw [occ_norm] at h2
  exact hW.use hbd h1 (hocc _ h2) h3 (hu u h)

theorem means_term (hL : StateLaws σ) (hW : Walk av U F pre V V' ren used fb gb)
    (hbd : ∀ v, bd.contains v = true ↔ v ∈ V') {t : Term} (a : Bool) (hs : Shaped V t)
    (hst : (Term.toValues m bd ((mapT (img ren) t).normAt a)).stable = true)
    (hocc : ∀ y ∈ Frames.occ t, y ∈ U)
    (hu : ∀ u ∈ Term.usesIn pre (t.normAt a) (t.normAt a), UseIn av m F G u) :
    TermMeans (fr F fb) (fr G gb) (t.normAt a) (Term.toValues m bd ((mapT (img ren) t).normAt a)) := by
  obtain ⟨hg, he⟩ := good_term hW a hs hst
  rw [he]
  exact ⟨(core hL hW.rename (hW.bnd hbd) _ hg).2 (use_term hW hbd a hg hocc hu),
    norm_of_normal _ (tv_normal hW.rename _ hg)⟩

/-- A relation and its rewrite have one truth value, and form reads all
defined in both frames or in neither. -/
def RelMeans (f g : RelFrame σ.toRelSetting) (R R' : Rel) : Prop :=
  evalRel σ.toRelSetting f R = evalRel σ.toRelSetting g R' ∧
    ((∀ r ∈ R.reads, r.definedIn σ.toRelSetting f = true) ↔ ∀ r ∈ R'.reads, r.definedIn σ.toRelSetting g = true)

theorem bare_none {τ : RelSetting} (f : RelFrame τ) :
    ∀ t : Term, (∀ q tys args, t ≠ .row q tys args) → evalRel τ f (.bare t) = none
  | .row q tys args, h => absurd rfl (h q tys args)
  | .lit .., _ => by first | rfl | simp [evalRel]
  | .flt .., _ => by first | rfl | simp [evalRel]
  | .name _, _ => by first | rfl | simp [evalRel]
  | .entry _, _ => by first | rfl | simp [evalRel]
  | .field .., _ => by first | rfl | simp [evalRel]
  | .payload .., _ => by first | rfl | simp [evalRel]
  | .deref _, _ => by first | rfl | simp [evalRel]
  | .index .., _ => by first | rfl | simp [evalRel]
  | .measure .., _ => by first | rfl | simp [evalRel]
  | .add .., _ => by first | rfl | simp [evalRel]
  | .sub .., _ => by first | rfl | simp [evalRel]
  | .mul .., _ => by first | rfl | simp [evalRel]

/-- Only a row is rewritten as a row. -/
theorem tv_row {φ : String → Term} (hφ : Rename V φ) :
    ∀ n : Term, Good V n → (∀ q tys args, n ≠ .row q tys args) → ∀ q tys args, tv m bd φ n ≠ .row q tys args
  | .row q tys args, _, h => absurd rfl (h q tys args)
  | .name x, _, _ => by
    obtain ⟨v, hv⟩ := tv_name (m := m) (bd := bd) hφ x
    rw [hv]
    exact fun _ _ _ h => by cases h
  | .entry t, hg, _ => by
    obtain ⟨x, rfl⟩ := hg
    exact fun _ _ _ h => by cases h
  | .deref t, hg, _ => by
    obtain ⟨x, a, hx, he⟩ := sel_cases hg
    rw [he, tv_sel (hφ.keep x hx)]
    cases m.sel x a with
    | some v => exact fun _ _ _ h => by cases h
    | none => cases a <;> exact fun _ _ _ h => by cases h
  | .measure t k, hg, _ => by
    rcases tv_measure (m := m) (bd := bd) hφ (t := t) hg k with ⟨v, hv⟩ | hv
    · rw [hv]
      exact fun _ _ _ h => by cases h
    · rw [hv]
      exact fun _ _ _ h => by cases h
  | .lit .., _, _ => fun _ _ _ h => by cases h
  | .flt .., _, _ => fun _ _ _ h => by cases h
  | .field .., _, _ => fun _ _ _ h => by cases h
  | .payload .., _, _ => fun _ _ _ h => by cases h
  | .index .., _, _ => fun _ _ _ h => by cases h
  | .add .., _, _ => fun _ _ _ h => by cases h
  | .sub .., _, _ => fun _ _ _ h => by cases h
  | .mul .., _, _ => fun _ _ _ h => by cases h

/-- A term is a row where its rewrite is. -/
theorem tv_isRow {φ : String → Term} (hφ : Rename V φ) {n : Term} (hg : Good V n) :
    n.isRow = (tv m bd φ n).isRow := by
  by_cases hr : ∃ q tys args, n = .row q tys args
  · obtain ⟨q, tys, args, rfl⟩ := hr
    rfl
  · have hr' : ∀ q tys args, n ≠ .row q tys args := fun q tys args h => hr ⟨q, tys, args, h⟩
    rw [Term.isRow_of_ne hr', Term.isRow_of_ne (tv_row hφ n hg hr')]

/-- A term as a relation, a domain atom where it is a row, has one truth
value in the two frames. -/
theorem means_bare (hL : StateLaws σ) {φ : String → Term} (hφ : Rename V φ) (hB : Bnd pre fb gb φ bd) {n : Term}
    (hg : Good V n) (hu : ∀ u ∈ Term.usesIn pre n n, UseOk m F G fb gb φ bd u) :
    evalRel σ.toRelSetting (fr F fb) (.bare n) = evalRel σ.toRelSetting (fr G gb) (.bare (tv m bd φ n)) := by
  by_cases hr : ∃ q tys args, n = .row q tys args
  · obtain ⟨q, tys, args, rfl⟩ := hr
    obtain ⟨h1, h2, -⟩ := cores hL hφ hB args hg hu
    show evalRel _ _ (.bare (.row q tys args)) = evalRel _ _ (.bare (.row q tys (tvs m bd φ args)))
    simp only [evalRel, evalQuery, h1, h2]
  · have hr' : ∀ q tys args, n ≠ .row q tys args := fun q tys args h => hr ⟨q, tys, args, h⟩
    rw [bare_none _ n hr', bare_none _ _ (tv_row hφ n hg hr')]

/-- The two terms of a relation of two. -/
theorem means_two (hL : StateLaws σ) (hW : Walk av U F pre V V' ren used fb gb)
    (hbd : ∀ v, bd.contains v = true ↔ v ∈ V') {a b : Term} (ha : Shaped V a) (hb : Shaped V b)
    (hst : ((Term.toValues m bd ((mapT (img ren) a).normAt false)).stable &&
      (Term.toValues m bd ((mapT (img ren) b).normAt false)).stable) = true)
    (hocc : ∀ y ∈ Frames.occ a ++ Frames.occ b, y ∈ U)
    (hu : ∀ u ∈ Term.usesIn pre (a.normAt false) (a.normAt false) ++
      Term.usesIn pre (b.normAt false) (b.normAt false), UseIn av m F G u) :
    TermMeans (fr F fb) (fr G gb) (a.normAt false) (Term.toValues m bd ((mapT (img ren) a).normAt false)) ∧
      TermMeans (fr F fb) (fr G gb) (b.normAt false) (Term.toValues m bd ((mapT (img ren) b).normAt false)) := by
  rw [Bool.and_eq_true] at hst
  exact ⟨means_term hL hW hbd false ha hst.1 (fun y hy => hocc y (List.mem_append.2 (Or.inl hy)))
      (fun u h => hu u (List.mem_append.2 (Or.inl h))),
    means_term hL hW hbd false hb hst.2 (fun y hy => hocc y (List.mem_append.2 (Or.inr hy)))
      (fun u h => hu u (List.mem_append.2 (Or.inr h)))⟩

theorem defined_two {f g : RelFrame σ.toRelSetting} {a b a' b' : List Term}
    (h1 : (∀ r ∈ a, r.definedIn σ.toRelSetting f = true) ↔ ∀ r ∈ a', r.definedIn σ.toRelSetting g = true)
    (h2 : (∀ r ∈ b, r.definedIn σ.toRelSetting f = true) ↔ ∀ r ∈ b', r.definedIn σ.toRelSetting g = true) :
    (∀ r ∈ a ++ b, r.definedIn σ.toRelSetting f = true) ↔
      ∀ r ∈ a' ++ b', r.definedIn σ.toRelSetting g = true :=
  forall_append.trans ((and_congr h1 h2).trans forall_append.symm)

/-- A relation of the form and its rewrite, at one tuple. -/
theorem means_rel (hL : StateLaws σ) (hW : Walk av U F pre V V' ren used fb gb)
    (hbd : ∀ v, bd.contains v = true ↔ v ∈ V') :
    ∀ R : Rel, RelShaped V R → (Rel.toValues m bd (mapR (img ren) R)).stable = true →
      (∀ y ∈ relNames R, y ∈ U) → (∀ u ∈ R.readUses pre, UseIn av m F G u) →
      RelMeans (fr F fb) (fr G gb) R (Rel.toValues m bd (mapR (img ren) R))
  | .truth1 k a, hs, hst, hocc, hu => by
    obtain ⟨h1, h2⟩ := means_rel hL hW hbd a hs hst hocc hu
    refine ⟨?_, h2⟩
    show evalRel _ _ (.truth1 k a) = evalRel _ _ (.truth1 k (Rel.toValues m bd (mapR (img ren) a)))
    cases k <;> first | rfl | simp only [evalRel, h1]
  | .truth2 k a b, hs, hst, hocc, hu => by
    have hst' : ((Rel.toValues m bd (mapR (img ren) a)).stable &&
        (Rel.toValues m bd (mapR (img ren) b)).stable) = true := hst
    rw [Bool.and_eq_true] at hst'
    have hu' : ∀ u ∈ a.readUses pre ++ b.readUses pre, UseIn av m F G u := hu
    obtain ⟨h1, h2⟩ := means_rel hL hW hbd a hs.1 hst'.1 (fun y hy => hocc y (List.mem_append.2 (Or.inl hy)))
      (fun u h => hu' u (List.mem_append.2 (Or.inl h)))
    obtain ⟨h3, h4⟩ := means_rel hL hW hbd b hs.2 hst'.2 (fun y hy => hocc y (List.mem_append.2 (Or.inr hy)))
      (fun u h => hu' u (List.mem_append.2 (Or.inr h)))
    have hd := defined_two h2 h4
    refine ⟨?_, hd⟩
    show evalRel _ _ (.truth2 k a b) = evalRel _ _ (.truth2 k (Rel.toValues m bd (mapR (img ren) a))
      (Rel.toValues m bd (mapR (img ren) b)))
    cases k <;> first | rfl | simp only [evalRel, h1, h3]
  | .cmp op a b, hs, hst, hocc, hu => by
    obtain ⟨ha, hb⟩ := means_two hL hW hbd hs.1 hs.2 hst hocc hu
    have hd := defined_two ha.defined hb.defined
    refine ⟨?_, hd⟩
    rw [← evalRel_nf (fr F fb) (.cmp op a b) hs]
    show evalRel _ _ (.cmp op (a.normAt false) (b.normAt false)) = evalRel _ _ (.cmp op _ _)
    simp only [evalRel, ha.means.value, hb.means.value]
    try rfl
  | .defined q a b, hs, hst, hocc, hu => by
    obtain ⟨ha, hb⟩ := means_two hL hW hbd hs.1 hs.2 hst hocc hu
    have hd := defined_two ha.defined hb.defined
    refine ⟨?_, hd⟩
    rw [← evalRel_nf (fr F fb) (.defined q a b) hs]
    show evalRel _ _ (.defined q (a.normAt false) (b.normAt false)) = evalRel _ _ (.defined q _ _)
    simp only [evalRel, evalQuery, evalVals, typesOf, ha.means.value, hb.means.value, ha.means.type,
      hb.means.type]
    try rfl
  | .paired a b, hs, hst, hocc, hu => by
    obtain ⟨ha, hb⟩ := means_two hL hW hbd hs.1 hs.2 hst hocc hu
    have hd := defined_two ha.defined hb.defined
    refine ⟨?_, hd⟩
    rw [← evalRel_nf (fr F fb) (.paired a b) hs]
    show evalRel _ _ (.paired (a.normAt false) (b.normAt false)) = evalRel _ _ (.paired _ _)
    rw [evalRel_paired, evalRel_paired, ha.means.value, hb.means.value]
    try rfl
  | .isV t neg v, hs, hst, hocc, hu => by
    have ht := means_term hL hW hbd false hs hst hocc hu
    obtain ⟨hg, he⟩ := good_term hW false hs hst
    have hk : (t.normAt false).isRow =
        (Term.toValues m bd ((mapT (img ren) t).normAt false)).isRow := by
      rw [he]
      exact tv_isRow hW.rename hg
    refine ⟨?_, ht.defined⟩
    rw [← evalRel_nf (fr F fb) (.isV t neg v) hs]
    show evalRel _ _ (.isV (t.normAt false) neg v) = evalRel _ _ (.isV _ neg v)
    exact evalRel_isV_sim neg v hk ht.means.type ht.means.value (ht.means.variant neg v)
  | .unchanged t, hs, hst, hocc, hu => by
    have hst' : ((Term.toValues m bd ((mapT (img ren) t).normAt false)).stable &&
        (Term.toValues m bd ((mapT (img ren) t).normAt true)).stable) = true := hst
    rw [Bool.and_eq_true] at hst'
    have hu' : ∀ u ∈ Term.usesIn pre (t.normAt false) (t.normAt false) ++
        Term.usesIn pre (t.normAt true) (t.normAt true), UseIn av m F G u := hu
    have h0 := means_term hL hW hbd false hs.2.2 hst'.1 hocc (fun u h => hu' u (List.mem_append.2 (Or.inl h)))
    have h1 := means_term hL hW hbd true hs.2.2 hst'.2 hocc (fun u h => hu' u (List.mem_append.2 (Or.inr h)))
    have hd := defined_two h0.defined h1.defined
    refine ⟨?_, hd⟩
    rw [← evalRel_nf (fr F fb) (.unchanged t) hs]
    show evalRel _ _ (.paired (t.normAt false) (t.normAt true)) = evalRel _ _ (.paired _ _)
    rw [evalRel_paired, evalRel_paired, h0.means.value, h1.means.value]
    try rfl
  | .bare t, hs, hst, hocc, hu => by
    have ht := means_term hL hW hbd false hs hst hocc hu
    obtain ⟨hg, he⟩ := good_term hW false hs hst
    refine ⟨?_, ht.defined⟩
    rw [← evalRel_nf (fr F fb) (.bare t) hs]
    show evalRel _ _ (.bare (t.normAt false)) =
      evalRel _ _ (.bare (Term.toValues m bd ((mapT (img ren) t).normAt false)))
    rw [he]
    exact means_bare hL hW.rename (hW.bnd hbd) hg (use_term hW hbd false hg hocc hu)

end Relation

/-! ## A range clause -/

theorem concludes_congr {f g : RelFrame σ.toRelSetting} {gs : List Rel} {T : Rel → Rel} {r : Rel}
    (hg : ∀ x ∈ gs, RelMeans f g x (T x)) (hr : RelMeans f g r (T r)) :
    concludes σ.toRelSetting f gs r ↔ concludes σ.toRelSetting g (gs.map T) (T r) := by
  have h1 : (∀ t ∈ gs.flatMap Rel.reads, t.definedIn σ.toRelSetting f = true) ↔
      ∀ t ∈ (gs.map T).flatMap Rel.reads, t.definedIn σ.toRelSetting g = true := by
    constructor
    · intro h t ht
      obtain ⟨x', hx', ht⟩ := List.mem_flatMap.1 ht
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
      exact (hg x hx).2.1 (fun t ht => h t (List.mem_flatMap.2 ⟨x, hx, ht⟩)) t ht
    · intro h t ht
      obtain ⟨x, hx, ht⟩ := List.mem_flatMap.1 ht
      exact (hg x hx).2.2 (fun t ht => h t (List.mem_flatMap.2 ⟨T x, List.mem_map.2 ⟨x, hx, rfl⟩, ht⟩)) t ht
  have h2 : (∀ x ∈ gs, evalRel σ.toRelSetting f x = some true) ↔
      ∀ x ∈ gs.map T, evalRel σ.toRelSetting g x = some true := by
    constructor
    · intro h x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      rw [← (hg y hy).1]
      exact h y hy
    · intro h x hx
      rw [(hg x hx).1]
      exact h _ (List.mem_map.2 ⟨x, hx, rfl⟩)
  unfold concludes
  exact imp_congr (defined_two h1 hr.2)
    (imp_congr h2 (by rw [hr.1]))

section Range

variable {av : List String} {F G : RelFrame σ.toRelSetting} {m : ReadMap}

/-- What holds at each tuple of integers within the ranges of binders, whose
ends have values. -/
def eachTuple (τ : RelSetting) (P : RelFrame τ → Prop) : RelFrame τ → List Binder → Prop
  | f, [] => P f
  | f, b :: bs =>
    ∃ lo hi, evalInt τ f b.lo = some lo ∧ evalInt τ f b.hi = some hi ∧
      ∀ z, lo ≤ z → z < hi → eachTuple τ P (f.bind b.var z) bs

theorem eachTuple_mono {τ : RelSetting} {P Q : RelFrame τ → Prop} (h : ∀ f, P f → Q f) :
    ∀ (bs : List Binder) (f : RelFrame τ), eachTuple τ P f bs → eachTuple τ Q f bs
  | [], f, hp => h f hp
  | _ :: bs, _, ⟨lo, hi, h1, h2, h3⟩ =>
    ⟨lo, hi, h1, h2, fun z h4 h5 => eachTuple_mono h bs _ (h3 z h4 h5)⟩

theorem holdsFrom_each {τ : RelSetting} {c : RangeClause} : ∀ (bs : List Binder) (f : RelFrame τ),
    holdsFrom τ c f bs ↔ eachTuple τ (fun g => ∀ r ∈ c.concl, concludes τ g c.guards r) f bs
  | [], _ => Iff.rfl
  | b :: bs, f => by
    constructor
    · rintro ⟨lo, hi, h1, h2, h3⟩
      exact ⟨lo, hi, h1, h2, fun z h4 h5 => (holdsFrom_each bs (f.bind b.var z)).1 (h3 z h4 h5)⟩
    · rintro ⟨lo, hi, h1, h2, h3⟩
      exact ⟨lo, hi, h1, h2, fun z h4 h5 => (holdsFrom_each bs (f.bind b.var z)).2 (h3 z h4 h5)⟩

/-- What holds at each tuple of a clause's binders and at each of its own
binders renamed and rewritten is alike from each tuple the walk reaches, where
it is at the last binder. -/
theorem walk_map (hL : StateLaws σ) {c : RangeClause} {P Q : RelFrame σ.toRelSetting → Prop} {renF : List (String × Term)} {bdF : List String}
    (hleaf : ∀ (V V' used : List String) (fb gb : List (String × Int)),
      Walk av (usedOf av c) F c.binders V V' renF used fb gb → (∀ v, bdF.contains v = true ↔ v ∈ V') →
      (P (fr F fb) ↔ Q (fr G gb))) :
    ∀ (bs pre : List Binder) (V V' : List String) (ren : List (String × Term)) (used : List String)
      (fb gb : List (String × Int)),
      c.binders = pre ++ bs → Walk av (usedOf av c) F pre V V' ren used fb gb → BindersShaped V bs →
      (∀ u ∈ binderUses pre bs, UseIn av m F G u) →
      ((bindersToValues m V' (renameBinders av ren used bs).1).all fun b => b.lo.stable && b.hi.stable) = true →
      (renameBinders av ren used bs).2 = renF →
      (∀ v, bdF.contains v = true ↔ v ∈ V' ∨ v ∈ (renameBinders av ren used bs).1.map (·.var)) →
      (eachTuple σ.toRelSetting P (fr F fb) bs ↔
        eachTuple σ.toRelSetting Q (fr G gb) (bindersToValues m V' (renameBinders av ren used bs).1))
  | [], pre, V, V', ren, used, fb, gb, hc, hW, _, _, _, hren, hbd => by
    have hren' : ren = renF := hren
    subst hren'
    rw [List.append_nil] at hc
    rw [← hc] at hW
    refine hleaf V V' used fb gb hW (fun v => (hbd v).trans ⟨fun h => ?_, Or.inl⟩)
    rcases h with h | h
    · exact h
    · have h' : v ∈ ([] : List String) := h
      simp at h'
  | b :: bs, pre, V, V', ren, used, fb, gb, hc, hW, hs, hu, hst, hren, hbd => by
    have hbmem : b ∈ c.binders := by
      rw [hc]
      exact List.mem_append.2 (Or.inr List.mem_cons_self)
    rw [renameBinders_cons] at hst hren hbd ⊢
    have hst' : (((Term.toValues m V' ((b.lo.substMany ren).normAt false)).stable &&
        (Term.toValues m V' ((b.hi.substMany ren).normAt false)).stable) &&
        (bindersToValues m (rv av used b :: V')
          (renameBinders av (rren ren b.var (rv av used b)) (rv av used b :: used) bs).1).all
          fun b => b.lo.stable && b.hi.stable) = true := hst
    rw [Bool.and_eq_true, Bool.and_eq_true, subst_eq_map, subst_eq_map] at hst'
    have hu' : ∀ u ∈ (Term.usesIn pre (b.lo.normAt false) (b.lo.normAt false) ++
        Term.usesIn pre (b.hi.normAt false) (b.hi.normAt false)) ++ binderUses (pre ++ [b]) bs,
        UseIn av m F G u := hu
    have hV' : ∀ v, V'.contains v = true ↔ v ∈ V' := fun v => by simp
    have ends : ∀ t : Term, Shaped V t → (Term.toValues m V' ((mapT (img ren) t).normAt false)).stable = true →
        (∀ y ∈ Frames.occ t, y ∈ usedOf av c) →
        (∀ u ∈ Term.usesIn pre (t.normAt false) (t.normAt false), UseIn av m F G u) →
        evalInt σ.toRelSetting (fr F fb) t =
          evalInt σ.toRelSetting (fr G gb) (Term.toValues m V' ((t.substMany ren).normAt false)) := by
      intro t h1 h2 h3 h4
      rw [subst_eq_map]
      exact evalInt_of_val
        ((evalVal_norm (fr F fb) t h1).1.symm.trans (means_term hL hW hV' false h1 h2 h3 h4).means.value)
    have hlo := ends b.lo hs.1.1 hst'.1.1 (fun y hy => used_lo hbmem hy)
      (fun u h => hu' u (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl h)))))
    have hhi := ends b.hi hs.1.2 hst'.1.2 (fun y hy => used_hi hbmem hy)
      (fun u h => hu' u (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr h)))))
    have next : ∀ lo hi, evalInt σ.toRelSetting (fr F fb) b.lo = some lo →
        evalInt σ.toRelSetting (fr F fb) b.hi = some hi → ∀ z, lo ≤ z → z < hi →
        (eachTuple σ.toRelSetting P (fr F ((b.var, z) :: fb)) bs ↔
          eachTuple σ.toRelSetting Q (fr G ((rv av used b, z) :: gb))
            (bindersToValues m (rv av used b :: V')
              (renameBinders av (rren ren b.var (rv av used b)) (rv av used b :: used) bs).1)) := by
      intro lo hi h1 h2 z h3 h4
      refine walk_map hL hleaf bs (pre ++ [b]) (b.var :: V) _ _ _ _ _ (by rw [hc]; simp)
        (hW.step (fun w hw => used_avoid hw) (used_var hbmem) h1 h2 h3 h4) hs.2
        (fun u h => hu' u (List.mem_append.2 (Or.inr h))) hst'.2 hren (fun v => (hbd v).trans ?_)
      simp only [List.map_cons, List.mem_cons]
      constructor
      · rintro (h | h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      · rintro ((h | h) | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    show (∃ lo hi, evalInt σ.toRelSetting (fr F fb) b.lo = some lo ∧
        evalInt σ.toRelSetting (fr F fb) b.hi = some hi ∧
        ∀ z, lo ≤ z → z < hi → eachTuple σ.toRelSetting P (fr F ((b.var, z) :: fb)) bs) ↔
      ∃ lo hi, evalInt σ.toRelSetting (fr G gb) (Term.toValues m V' ((b.lo.substMany ren).normAt false)) = some lo ∧
        evalInt σ.toRelSetting (fr G gb) (Term.toValues m V' ((b.hi.substMany ren).normAt false)) = some hi ∧
        ∀ z, lo ≤ z → z < hi → eachTuple σ.toRelSetting Q (fr G ((rv av used b, z) :: gb))
          (bindersToValues m (rv av used b :: V')
            (renameBinders av (rren ren b.var (rv av used b)) (rv av used b :: used) bs).1)
    rw [← hlo, ← hhi]
    constructor
    · rintro ⟨lo, hi, h1, h2, h⟩
      exact ⟨lo, hi, h1, h2, fun z h3 h4 => (next lo hi h1 h2 z h3 h4).1 (h z h3 h4)⟩
    · rintro ⟨lo, hi, h1, h2, h⟩
      exact ⟨lo, hi, h1, h2, fun z h3 h4 => (next lo hi h1 h2 z h3 h4).2 (h z h3 h4)⟩

end Range

/-! ## The two clauses -/

/-- The rewrite of a guard or a conclusion of a range clause whose renaming
avoids `av`. -/
def rangeRel (m : ReadMap) (av : List String) (c : RangeClause) (g : Rel) : Rel :=
  Rel.toValues m ((renameBinders av [] (usedOf av c) c.binders).1.map (·.var))
    (mapR (img (renameBinders av [] (usedOf av c) c.binders).2) g)

/-- The rewrite of a range clause whose renaming avoids `av`. -/
def rangeValues (m : ReadMap) (av : List String) (c : RangeClause) : RangeClause :=
  let r := renameBinders av [] (usedOf av c) c.binders
  { c with
    binders := bindersToValues m [] r.1,
    guards := c.guards.map fun g => Rel.toValues m (r.1.map (·.var)) (mapR (img r.2) g),
    concl := c.concl.map fun g => Rel.toValues m (r.1.map (·.var)) (mapR (img r.2) g) }

theorem toValues_range (m : ReadMap) (avoid : List String) (c : RangeClause) :
    (Stated.range c).toValues m avoid =
      .range (rangeValues m (avoid ++ (Stated.range c).readUses.filterMap (ReadUse.mapped m)) c) := by
  have h : ∀ (ren : List (String × Term)) (bd : List String) (l : List Rel),
      (l.map (·.substMany ren)).map (·.toValues m bd) = l.map fun g => Rel.toValues m bd (mapR (img ren) g) := by
    intro ren bd l
    rw [List.map_map]
    refine List.map_congr_left (fun g _ => ?_)
    show Rel.toValues m bd (g.substMany ren) = _
    rw [substR_eq_map]
  simp only [Stated.toValues, renameApart_eq, rangeValues, h]

/-- What holds at each tuple of a range clause of the form and of its rewrite
is alike where it is at frames in which the clause's relations are. -/
theorem means_tuples (hL : StateLaws σ) {m : ReadMap} {av : List String} {F G : RelFrame σ.toRelSetting}
    {c : RangeClause} {P Q : RelFrame σ.toRelSetting → Prop} (hF : F.bound = []) (hG : G.bound = [])
    (hs : StatedShaped (.range c)) (hst : (Stated.range (rangeValues m av c)).stable = true)
    (hu : ∀ u ∈ (Stated.range c).readUses, UseIn av m F G u)
    (hleaf : ∀ f g : RelFrame σ.toRelSetting, (∀ r ∈ c.guards ++ c.concl, RelMeans f g r (rangeRel m av c r)) →
      (P f ↔ Q g)) :
    eachTuple σ.toRelSetting P F c.binders ↔ eachTuple σ.toRelSetting Q G (rangeValues m av c).binders := by
  obtain ⟨hsb, hsr⟩ := hs
  have hst' : ((rangeValues m av c).binders.all (fun b => b.lo.stable && b.hi.stable) &&
      (rangeValues m av c).guards.all Rel.stable && (rangeValues m av c).concl.all Rel.stable) = true := hst
  rw [Bool.and_eq_true, Bool.and_eq_true] at hst'
  obtain ⟨⟨hstb, hstg⟩, hstc⟩ := hst'
  have hu' : ∀ u ∈ binderUses [] c.binders ++ (c.guards ++ c.concl).flatMap (Rel.readUses c.binders),
      UseIn av m F G u := hu
  have key := walk_map (av := av) (F := F) (G := G) (m := m) hL (c := c) (P := P) (Q := Q)
    (renF := (renameBinders av [] (usedOf av c) c.binders).2)
    (bdF := (renameBinders av [] (usedOf av c) c.binders).1.map (·.var))
    (fun V V' used fb gb hW hbd => by
      have hW' := hW.congr (W := c.binders.map (·.var)) (fun x => (hW.vars x).symm)
      refine hleaf _ _ fun g hg => ?_
      have hT : (rangeRel m av c g).stable = true := by
        rcases List.mem_append.1 hg with h | h
        · have hm : rangeRel m av c g ∈ (rangeValues m av c).guards := List.mem_map.2 ⟨g, h, rfl⟩
          exact List.all_eq_true.1 hstg _ hm
        · have hm : rangeRel m av c g ∈ (rangeValues m av c).concl := List.mem_map.2 ⟨g, h, rfl⟩
          exact List.all_eq_true.1 hstc _ hm
      exact means_rel hL hW' hbd g (hsr g hg) hT (fun y hy => used_guard hg hy)
        (fun u h => hu' u (List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨g, hg, h⟩)))))
    c.binders [] [] [] [] (usedOf av c) [] [] rfl (Walk.start hF) hsb
    (fun u h => hu' u (List.mem_append.2 (Or.inl h))) hstb rfl (fun v => by simp)
  rw [fr_self hF, fr_self hG] at key
  exact key

/-- A range clause of the form and its rewrite hold alike. -/
theorem means_range (hL : StateLaws σ) {m : ReadMap} {av : List String} {F G : RelFrame σ.toRelSetting}
    {c : RangeClause} (hF : F.bound = []) (hG : G.bound = []) (hs : StatedShaped (.range c))
    (hst : (Stated.range (rangeValues m av c)).stable = true)
    (hu : ∀ u ∈ (Stated.range c).readUses, UseIn av m F G u) :
    Holds σ.toRelSetting F (.range c) ↔ Holds σ.toRelSetting G (.range (rangeValues m av c)) := by
  refine (holdsFrom_each c.binders F).trans (Iff.trans ?_ (holdsFrom_each (rangeValues m av c).binders G).symm)
  refine means_tuples hL hF hG hs hst hu fun f g hr => ?_
  have hcon : ∀ r ∈ c.concl, (concludes σ.toRelSetting f c.guards r ↔
      concludes σ.toRelSetting g (rangeValues m av c).guards (rangeRel m av c r)) := fun r h =>
    concludes_congr (T := rangeRel m av c) (fun x hx => hr x (List.mem_append.2 (Or.inl hx)))
      (hr r (List.mem_append.2 (Or.inr h)))
  constructor
  · intro h r' hr'
    obtain ⟨r, hrm, rfl⟩ := List.mem_map.1 hr'
    exact (hcon r hrm).1 (h r hrm)
  · intro h r hrm
    exact (hcon r hrm).2 (h _ (List.mem_map.2 ⟨r, hrm, rfl⟩))

/-- That a range clause's conclusions hold at each tuple its guards do,
whether or not its reads are defined there. -/
def Owed (τ : RelSetting) (f : RelFrame τ) (c : RangeClause) : Prop :=
  eachTuple τ (fun g => ∀ r ∈ c.concl, (∀ x ∈ c.guards, evalRel τ g x = some true) → evalRel τ g r = some true) f
    c.binders

theorem Owed.holds {τ : RelSetting} {f : RelFrame τ} {c : RangeClause} (h : Owed τ f c) : Holds τ f (.range c) :=
  (holdsFrom_each c.binders f).2 (eachTuple_mono (fun _ h r hr _ hg => h r hr hg) _ _ h)

/-- What a range clause of the form owes and what its rewrite does hold alike. -/
theorem means_owed (hL : StateLaws σ) {m : ReadMap} {av : List String} {F G : RelFrame σ.toRelSetting}
    {c : RangeClause} (hF : F.bound = []) (hG : G.bound = []) (hs : StatedShaped (.range c))
    (hst : (Stated.range (rangeValues m av c)).stable = true)
    (hu : ∀ u ∈ (Stated.range c).readUses, UseIn av m F G u) :
    Owed σ.toRelSetting F c ↔ Owed σ.toRelSetting G (rangeValues m av c) := by
  refine means_tuples hL hF hG hs hst hu fun f g hr => ?_
  have hg : (∀ x ∈ c.guards, evalRel σ.toRelSetting f x = some true) ↔
      ∀ x ∈ (rangeValues m av c).guards, evalRel σ.toRelSetting g x = some true := by
    constructor
    · intro h x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact (hr y (List.mem_append.2 (Or.inl hy))).1.symm.trans (h y hy)
    · intro h x hx
      exact (hr x (List.mem_append.2 (Or.inl hx))).1.trans (h _ (List.mem_map.2 ⟨x, hx, rfl⟩))
  constructor
  · intro h r' hr' hx
    obtain ⟨r, hrm, rfl⟩ := List.mem_map.1 hr'
    exact (hr r (List.mem_append.2 (Or.inr hrm))).1.symm.trans (h r hrm (hg.2 hx))
  · intro h r hrm hx
    exact (hr r (List.mem_append.2 (Or.inr hrm))).1.trans (h _ (List.mem_map.2 ⟨r, hrm, rfl⟩) (hg.1 hx))

theorem mapR_name : ∀ R : Rel, mapR (img []) R = R := by
  have h : img [] = Term.name := funext fun y => img_none rfl
  rw [h]
  intro R
  induction R with
  | truth1 k a ih => simp only [mapR, ih]
  | truth2 k a b iha ihb => simp only [mapR, iha, ihb]
  | paired a b => simp only [mapR, mapT_name]
  | cmp op a b => simp only [mapR, mapT_name]
  | defined q a b => simp only [mapR, mapT_name]
  | isV t neg v => simp only [mapR, mapT_name]
  | unchanged t => simp only [mapR, mapT_name]
  | bare t => simp only [mapR, mapT_name]

/-- A single relation of the form and its rewrite hold alike. -/
theorem means_single (hL : StateLaws σ) {m : ReadMap} {F G : RelFrame σ.toRelSetting} {r : Rel}
    (hF : F.bound = []) (hG : G.bound = []) (hs : RelShaped [] r) (hst : (r.toValues m []).stable = true)
    (hu : ∀ u ∈ r.readUses [], u.Agrees σ m F G) :
    Holds σ.toRelSetting F (.rel r) ↔ Holds σ.toRelSetting G (.rel (r.toValues m [])) := by
  have hW : Walk ((r.readUses []).filterMap (ReadUse.mapped m)) (relNames r) F [] [] [] [] (relNames r) [] [] :=
    Walk.start hF
  have h := means_rel (G := G) (m := m) (bd := []) hL hW (fun v => by simp) r hs (by rw [mapR_name]; exact hst)
    (fun _ hy => hy) (fun u h => ⟨hu u h, fun y hy => List.mem_filterMap.2 ⟨u, h, hy⟩⟩)
  rw [mapR_name, fr_self hF, fr_self hG] at h
  show evalRel _ _ _ = some true ↔ evalRel _ _ _ = some true
  rw [h.1]

end ReadMapProof
end Kernel

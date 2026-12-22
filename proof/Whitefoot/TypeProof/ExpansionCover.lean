import Whitefoot.TypeProof.Arguments
import Whitefoot.TypeProof.Calls
import Whitefoot.TypeProof.ExpansionLimit
import Whitefoot.TypeProof.GraphEdges
import Whitefoot.TypeProof.ScopeTypes
import Whitefoot.TypeProof.WrittenUses

/-! # The limit bounds the instances of a program

Every generated application starts at a declaration's own parameters or at a
closed application, and open applications carry it on. A trace from closed
arguments is the image of a trace from the parameters, so the vectors the
search found for the parameters bound those of every closed start. -/

namespace Kernel.L3.ExpansionLimit

open Modules (DeclRef Params Program Site)
open WrittenGraph (Template templates edgesOf distinct mem_distinct)
open GeneratedProof (Head Names)

/-! ## Two substitutions are one -/

section Composition

variable {start zs xs ys : List Argument} {a b : Argument}

theorem substitute_kind (h : substitute xs a = some b) : b.kind = a.kind :=
  (argumentSubstitution xs a b h).1

theorem substituteList_kinds (h : substituteList xs ys = some zs) :
    zs.map Argument.kind = ys.map Argument.kind := by
  induction ys generalizing zs with
  | nil =>
    rw [substituteList] at h
    cases h
    rfl
  | cons a ys ih =>
    obtain ⟨b, bs, hb, hbs, rfl⟩ := subst_cons h
    rw [List.map_cons, List.map_cons, substitute_kind hb, ih hbs]

theorem substituteList_cons (ha : substitute xs a = some b) (h : substituteList xs ys = some zs) :
    substituteList xs (a :: ys) = some (b :: zs) := by
  rw [substituteList, ha, h]
  rfl

theorem actual_image {k : Kind} {j : Nat} (h : substituteList start zs = some xs)
    (hit : actual xs k j = some b) : ∃ a, actual zs k j = some a ∧ substitute start a = some b := by
  induction zs generalizing xs j with
  | nil =>
    rw [substituteList] at h
    cases h
    simp [actual] at hit
  | cons a zs ih =>
    obtain ⟨c, cs, hc, hcs, rfl⟩ := subst_cons h
    have same := substitute_kind hc
    unfold actual at hit ih ⊢
    by_cases hk : a.kind = k
    · have hk' : c.kind = k := same.trans hk
      rw [List.filter_cons_of_pos (by simp [hk'])] at hit
      rw [List.filter_cons_of_pos (by simp [hk])]
      cases j with
      | zero =>
        have eq : c = b := by simpa using hit
        exact ⟨a, by simp, eq ▸ hc⟩
      | succ j =>
        obtain ⟨d, hd, hs⟩ := ih (j := j) hcs (by simpa using hit)
        exact ⟨d, by simpa using hd, hs⟩
    · have hk' : ¬ c.kind = k := fun e => hk (same.symm.trans e)
      rw [List.filter_cons_of_neg (by simp [hk'])] at hit
      rw [List.filter_cons_of_neg (by simp [hk])]
      exact ih hcs hit

private theorem constants_skip (h : a.kind ≠ .const) : constants (a :: xs) = constants xs := by
  unfold constants
  cases a <;> first | rfl | exact absurd rfl h

theorem constants_image (h : substituteList start zs = some xs) :
    constants xs = (constants zs).map (CArg.subst (constants start)) := by
  induction zs generalizing xs with
  | nil =>
    rw [substituteList] at h
    cases h
    rfl
  | cons a zs ih =>
    obtain ⟨b, bs, hb, hbs, rfl⟩ := subst_cons h
    have rest := ih hbs
    by_cases hk : a.kind = .const
    · cases a with
      | constant c =>
        rw [substitute] at hb
        cases hb
        show c.subst (constants start) :: constants bs = _
        rw [rest]
        rfl
      | _ => cases hk
    · have hk' : b.kind ≠ .const := fun e => hk ((substitute_kind hb).symm.trans e)
      rw [constants_skip hk, constants_skip hk', rest]

mutual
/-- Substituting into the image of `zs` is the image of substituting into
`zs`. A const parameter outside `zs` would stay, and the second step could
then read it, so the argument's const parameters lie within `zs`. -/
theorem substitute_image (h : substituteList start zs = some xs) (a : Argument)
    (within : constsWithin (constants zs).length a = true) {b : Argument}
    (hit : substitute xs a = some b) :
    ∃ c, substitute zs a = some c ∧ substitute start c = some b := by
  cases a with
  | typeParam j => exact actual_image (k := .ty) h hit
  | fnParam j => exact actual_image (k := .fn) h hit
  | constant c =>
    rw [substitute] at hit
    refine ⟨.constant (c.subst (constants zs)), by rw [substitute], ?_⟩
    rw [constsWithin] at within
    rw [substitute, constSubst_comp _ (Scope.constScope within), ← constants_image h]
    exact hit
  | nominal d ys =>
    rw [substitute] at hit
    obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp hit
    rw [constsWithin] at within
    obtain ⟨cs, hc, hb⟩ := substituteList_image h ys within hbs
    exact ⟨.nominal d cs, by rw [substitute, hc]; rfl, by rw [substitute, hb]; rfl⟩
  | function r ys =>
    rw [substitute] at hit
    obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp hit
    rw [constsWithin] at within
    obtain ⟨cs, hc, hb⟩ := substituteList_image h ys within hbs
    exact ⟨.function r cs, by rw [substitute, hc]; rfl, by rw [substitute, hb]; rfl⟩
  | int n s =>
    rw [substitute] at hit
    · exact ⟨.int n s, by simp [substitute], by simpa [substitute] using hit⟩
    all_goals simp
  | float n =>
    rw [substitute] at hit
    · exact ⟨.float n, by simp [substitute], by simpa [substitute] using hit⟩
    all_goals simp
  | unit =>
    rw [substitute] at hit
    · exact ⟨.unit, by simp [substitute], by simpa [substitute] using hit⟩
    all_goals simp

theorem substituteList_image (h : substituteList start zs = some xs) (ys : List Argument)
    (within : constsWithinList (constants zs).length ys = true) {bs : List Argument}
    (hit : substituteList xs ys = some bs) :
    ∃ cs, substituteList zs ys = some cs ∧ substituteList start cs = some bs := by
  cases ys with
  | nil =>
    rw [substituteList] at hit
    cases hit
    exact ⟨[], by rw [substituteList], by rw [substituteList]⟩
  | cons a ys =>
    rw [constsWithinList, Bool.and_eq_true] at within
    obtain ⟨b, bs, hb, hbs, rfl⟩ := subst_cons hit
    obtain ⟨c, hc, hcb⟩ := substitute_image h a within.1 hb
    obtain ⟨cs, hcs, hcbs⟩ := substituteList_image h ys within.2 hbs
    exact ⟨c :: cs, substituteList_cons hc hcs, substituteList_cons hcb hcbs⟩
end

private theorem substituteList_get (h : ∀ (i : Nat) a, ys[i]? = some a → substitute xs a = zs[i]?)
    (len : ys.length = zs.length) : substituteList xs ys = some zs := by
  induction ys generalizing zs with
  | nil =>
    cases zs with
    | nil => rw [substituteList]
    | cons => cases len
  | cons a ys ih =>
    cases zs with
    | nil => cases len
    | cons b zs =>
      exact substituteList_cons (h 0 a rfl)
        (ih (fun i c hc => h (i + 1) c hc) (Nat.succ.inj len))

/-- The parameters of a header select the arguments that have its kinds. -/
theorem parameters_image {sc : NameScope} (kinds : xs.map Argument.kind = header sc) :
    substituteList xs (parameters sc) = some xs := by
  have num := numbering (header sc)
  refine substituteList_get (fun i a hi => ?_) ?_
  · unfold parameters at hi
    rw [List.getElem?_map] at hi
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hi
    have lt := (List.getElem?_eq_some_iff.mp hq).1
    rw [num.1] at lt
    have at_i := num.2.1 i (header sc)[i] (List.getElem?_eq_getElem lt)
    rw [hq] at at_i
    have ord : q.ordinal = i := by rw [Option.some.inj at_i]
    have hit := num.2.2.2 xs kinds q (List.mem_of_getElem? hq)
    rw [ord] at hit
    exact hit
  · unfold parameters
    rw [List.length_map, num.1, ← kinds, List.length_map]

end Composition

/-! ## Traces from closed arguments -/

variable {ts : List Template} {cs : List (DeclRef × List Argument)}

structure Fit (ts : List Template) (cs : List (DeclRef × List Argument)) : Prop where
  own : ∀ t ∈ ts, ∀ u ∈ ts, u.1 = t.1 → (parameters t.2).map Argument.kind = header u.2
  edge : ∀ t ∈ ts, ∀ e ∈ edgesOf t.2, constsWithinList ((header t.2).count .const) e.args = true ∧
    ∀ u ∈ ts, u.1 = e.dst → e.args.map Argument.kind = header u.2
  constant : ∀ c ∈ cs, ∀ u ∈ ts, u.1 = c.1 → c.2.map Argument.kind = header u.2

private theorem fitsHeaders_iff {d : DeclRef} {xs : List Argument} :
    fitsHeaders ts d xs = true ↔ ∀ u ∈ ts, u.1 = d → xs.map Argument.kind = header u.2 := by
  simp only [fitsHeaders, List.all_eq_true, decide_eq_true_eq]

theorem fit_of (h : argumentsFit ts cs = true) : Fit ts cs := by
  unfold argumentsFit at h
  obtain ⟨records, constants⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨fun t ht => ?_, fun t ht e he => ?_, fun c hc => ?_⟩
  · exact fitsHeaders_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp records t ht)).1
  · have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp records t ht)).2 e he
    obtain ⟨scope, kinds⟩ := Bool.and_eq_true_iff.mp one
    exact ⟨scope, fitsHeaders_iff.mp kinds⟩
  · exact fitsHeaders_iff.mp (List.all_eq_true.mp constants c hc)

theorem mem_applications {e : Application} (h : e ∈ applications ts) :
    ∃ t ∈ ts, ∃ w ∈ edgesOf t.2, e = ⟨t.1, w.dst, w.args⟩ := by
  obtain ⟨⟨a, s⟩, ha, rfl⟩ := List.mem_map.mp h
  obtain ⟨⟨r, sc⟩, ht, he⟩ := List.mem_flatMap.mp ha
  obtain ⟨w, hw, eq⟩ := List.mem_filterMap.mp he
  refine ⟨(r, sc), ht, w, hw, ?_⟩
  dsimp only at eq ⊢
  split at eq
  · split at eq
    · cases eq
    · exact (Prod.mk.inj (Option.some.inj eq)).1.symm
  · cases eq

theorem mem_openApplication {t : Template} {w : WrittenGraph.Edge} {m : Modules.ModId} {n : String}
    (ht : t ∈ ts) (hw : w ∈ edgesOf t.2) (source : w.dst = .decl m n)
    (opened : closedArgs w.args = false) : ⟨t.1, w.dst, w.args⟩ ∈ applications ts := by
  refine List.mem_map.mpr ⟨(⟨t.1, w.dst, w.args⟩, w.origin), List.mem_flatMap.mpr ⟨t, ht, ?_⟩, rfl⟩
  refine List.mem_filterMap.mpr ⟨w, hw, ?_⟩
  simp [source, opened]

theorem mem_closedApplication {t : Template} {w : WrittenGraph.Edge} {m : Modules.ModId} {n : String}
    (ht : t ∈ ts) (hw : w ∈ edgesOf t.2) (source : w.dst = .decl m n)
    (closed : closedArgs w.args = true) : (w.dst, w.args) ∈ closedApplications ts := by
  refine List.mem_flatMap.mpr ⟨t, ht, List.mem_filterMap.mpr ⟨w, hw, ?_⟩⟩
  simp [source, closed]

theorem closedApplication_edge {c : DeclRef × List Argument} (h : c ∈ closedApplications ts) :
    ∃ t ∈ ts, ∃ w ∈ edgesOf t.2, c = (w.dst, w.args) := by
  obtain ⟨⟨r, sc⟩, ht, he⟩ := List.mem_flatMap.mp h
  obtain ⟨w, hw, eq⟩ := List.mem_filterMap.mp he
  refine ⟨(r, sc), ht, w, hw, ?_⟩
  split at eq
  · split at eq
    · exact (Option.some.inj eq).symm
    · cases eq
  · cases eq

/-- A trace from arguments of the header's kinds is the image of the trace
of the same applications from the parameters. -/
theorem lift (fit : Fit ts cs) {t : Template} (ht : t ∈ ts) {start : List Argument}
    (kinds : start.map Argument.kind = header t.2) {q : List Application} {d : DeclRef}
    {ys : List Argument} (h : Trace (applications ts) t.1 start q d ys) :
    ∃ zs, Trace (applications ts) t.1 (parameters t.2) q d zs ∧ substituteList start zs = some ys ∧
      ∀ u ∈ ts, u.1 = d → zs.map Argument.kind = header u.2 := by
  induction h with
  | start => exact ⟨parameters t.2, .start, parameters_image kinds, fit.own t ht⟩
  | step p e xs ys _ he sub ih =>
    obtain ⟨zs, tr, image, own⟩ := ih
    obtain ⟨u, hu, w, hw, rfl⟩ := mem_applications he
    obtain ⟨scope, target⟩ := fit.edge u hu w hw
    have len : (constants zs).length = (header u.2).count .const := by
      rw [(argument_counts zs).2, own u hu rfl]
    obtain ⟨vs, hv, hs⟩ := substituteList_image image w.args (by rw [len]; exact scope) sub
    exact ⟨vs, .step p _ zs vs tr he hv, hs,
      fun v hv' eq => (substituteList_kinds hv).trans (target v hv' eq)⟩

/-- The most vectors one start leads to beside itself. -/
def spread (ts : List Template) : Nat :=
  factor * (distinct (applications ts)).length * (targets (applications ts)).length

theorem found_length {es : List Application} {g : DeclRef} {start : List Argument} {s : State}
    (h : search es g start = .ok s) :
    s.found.length ≤ factor * (distinct es).length * (targets es).length := by
  have good := ((search_spec es g start).1 s h).1
  have len := good_length allowance_le good
  have fewer : (searched es g).length ≤ (distinct es).length :=
    searched_nodup.length_le_of_subset fun e he => mem_distinct.mpr (mem_searched.mp he).1
  have near : (targets (searched es g)).length ≤ (targets es).length := by
    refine (distinct_nodup _).length_le_of_subset fun d hd => ?_
    obtain ⟨e, he, eq⟩ := mem_targets.mp hd
    exact mem_targets.mpr ⟨e, (mem_searched.mp he).1, eq⟩
  unfold capacity at len
  refine Nat.le_trans len ?_
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ fewer) near

/-- One start and the vectors it leads to fit a list of the search's length. -/
theorem from_start (within : Within ts ts) (fit : Fit ts cs) {r : DeclRef} {start : List Argument}
    (kinds : ∀ u ∈ ts, u.1 = r → start.map Argument.kind = header u.2) :
    ∃ l : List (DeclRef × List Argument), l.length ≤ 1 + spread ts ∧
      ∀ x : DeclRef × List Argument, (∃ q, Trace (applications ts) r start q x.1 x.2) → x ∈ l := by
  by_cases known : ∃ t ∈ ts, t.1 = r
  · obtain ⟨t, ht, rfl⟩ := known
    obtain ⟨s, hs⟩ := ok_of_within (within t ht)
    have all := ((search_spec (applications ts) t.1 (parameters t.2)).1 s hs).2
    refine ⟨(t.1, start) :: (s.found.map Found.key).filterMap fun k =>
      (substituteList start k.2).map fun ys => (k.1, ys), ?_, ?_⟩
    · have short := List.length_filterMap_le (fun k : DeclRef × List Argument =>
        (substituteList start k.2).map fun ys => (k.1, ys)) (s.found.map Found.key)
      rw [List.length_map] at short
      have most := found_length hs
      rw [List.length_cons]
      unfold spread
      omega
    · rintro ⟨d, ys⟩ ⟨q, tr⟩
      cases q with
      | nil =>
        obtain ⟨hd, hy⟩ := trace_nil tr rfl
        dsimp only at hd hy
        rw [hd, hy]
        exact List.mem_cons_self
      | cons e q =>
        obtain ⟨zs, tz, image, _⟩ := lift fit ht (kinds t ht rfl) tr
        have mem := all (e :: q) d zs (trace_searched.mpr tz) (by simp)
        refine List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨(d, zs), mem, ?_⟩)
        dsimp only at image ⊢
        rw [image]
        rfl
  · refine ⟨[(r, start)], by simp, ?_⟩
    rintro ⟨d, ys⟩ ⟨q, tr⟩
    cases q with
    | nil =>
      obtain ⟨hd, hy⟩ := trace_nil tr rfl
      dsimp only at hd hy
      rw [hd, hy]
      exact List.mem_cons_self
    | cons e q =>
      -- No record writes an application of an unknown declaration.
      exfalso
      have first : ∀ {q : List Application} {d : DeclRef} {ys : List Argument},
          Trace (applications ts) r start q d ys → d = r := by
        intro q d ys h
        induction h with
        | start => rfl
        | step p e xs ys _ he _ ih =>
          obtain ⟨u, hu, w, _, rfl⟩ := mem_applications he
          exact absurd ⟨u, hu, ih⟩ known
      cases tr with
      | step _ _ xs _ prior he _ =>
        obtain ⟨u, hu, w, _, rfl⟩ := mem_applications he
        exact known ⟨u, hu, first prior⟩

private theorem gather {α β : Type} {P : α → β → Prop} {n : Nat} : ∀ os : List α,
    (∀ o ∈ os, ∃ l : List β, l.length ≤ n ∧ ∀ b, P o b → b ∈ l) →
    ∃ l : List β, l.length ≤ os.length * n ∧ ∀ o ∈ os, ∀ b, P o b → b ∈ l
  | [], _ => ⟨[], by simp, by simp⟩
  | o :: os, each => by
    obtain ⟨l, hl, cover⟩ := each o List.mem_cons_self
    obtain ⟨ls, hls, covers⟩ := gather os fun o h => each o (List.mem_cons_of_mem _ h)
    refine ⟨l ++ ls, ?_, fun a ha b hb => ?_⟩
    · rw [List.length_append, List.length_cons, Nat.succ_mul]
      omega
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact List.mem_append_left _ (cover b hb)
      · exact List.mem_append_right _ (covers a ha b hb)

theorem starts_length : (starts ts cs).length ≤
    ts.length + (distinct (closedApplications ts ++ cs)).length := by
  unfold starts
  rw [List.length_append, List.length_map]
  exact Nat.add_le_add_left (List.length_filterMap_le _ _) _

theorem starts_fit (fit : Fit ts cs) : ∀ o ∈ starts ts cs, ∀ u ∈ ts, u.1 = o.1 →
    o.2.map Argument.kind = header u.2 := by
  intro o ho u hu eq
  rcases List.mem_append.mp ho with own | closed
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp own
    exact fit.own t ht u hu eq
  · obtain ⟨c, hc, image⟩ := List.mem_filterMap.mp closed
    obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.mp image
    refine (substituteList_kinds hx).trans ?_
    rcases List.mem_append.mp (mem_distinct.mp hc) with written | constant
    · obtain ⟨t, ht, w, hw, rfl⟩ := closedApplication_edge written
      exact (fit.edge t ht w hw).2 u hu eq
    · exact fit.constant c constant u hu eq

/-- One list holds every vector that any start leads to. -/
theorem from_starts (within : Within ts ts) (fit : Fit ts cs) :
    ∃ l : List (DeclRef × List Argument),
      l.length ≤ (ts.length + (distinct (closedApplications ts ++ cs)).length) * (1 + spread ts) ∧
      ∀ o ∈ starts ts cs, ∀ x : DeclRef × List Argument,
        (∃ q, Trace (applications ts) o.1 o.2 q x.1 x.2) → x ∈ l := by
  obtain ⟨l, hl, all⟩ := gather (P := fun (o : DeclRef × List Argument) (x : DeclRef × List Argument) =>
    ∃ q, Trace (applications ts) o.1 o.2 q x.1 x.2) (starts ts cs)
    fun o ho => from_start within fit (starts_fit fit o ho)
  exact ⟨l, Nat.le_trans hl (Nat.mul_le_mul_right _ starts_length), all⟩

/-! ## How a generated application is built -/

variable {pr : Params} {l3 : L3Params} {p : Program}

/-- Each application in a generated term is a declaration at its own
parameters, or a written application at an instance of its writer, or one in
a constant's type. -/
inductive Built (pr : Params) (l3 : L3Params) (p : Program) : Head → List Argument → Prop where
  | own (d : Head) (r : DeclRef) (sc : NameScope) : ScopeOf pr l3 p r sc → Names d r →
      Built pr l3 p d (parameters sc)
  | written (c d : Head) (r : DeclRef) (sc : NameScope) (s : Site) (a : Argument)
      (xs zs ys : List Argument) : Built pr l3 p c xs → Generated pr l3 p (c.term xs) →
      ScopeOf pr l3 p r sc → Names c r → Use sc s a → Subterm a (d.term zs) →
      substituteList xs zs = some ys → Built pr l3 p d ys
  | constant (d : Head) (r : DeclRef) (sc : NameScope) (a : Argument) (zs ys : List Argument) :
      ScopeOf pr l3 p r sc → ConstantItem sc a → Subterm a (d.term zs) →
      substituteList [] zs = some ys → Built pr l3 p d ys

private theorem parameter_plain {sc : NameScope} {x : Argument} {d : Head} {ys : List Argument}
    (hx : x ∈ parameters sc) (hp : Subterm x (d.term ys)) : False := by
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
  cases hk : q.kind <;> rw [hk, Argument.formal] at hp <;> cases d <;> cases hp

private theorem names_own {c d : Head} {r : DeclRef} {sc : NameScope} {ys : List Argument}
    (hr : ScopeOf pr l3 p r sc) (hn : Names c r) (hp : Subterm (c.term (parameters sc)) (d.term ys)) :
    Built pr l3 p d ys := by
  generalize ht : d.term ys = t at hp
  cases c with
  | function f =>
    cases hp with
    | self =>
      cases d <;> simp only [Head.term] at ht <;> cases ht
      exact .own _ r sc hr hn
    | function _ _ x _ hx hq =>
      subst ht
      exact (parameter_plain hx hq).elim
  | nominal f =>
    cases hp with
    | self =>
      cases d <;> simp only [Head.term] at ht <;> cases ht
      exact .own _ r sc hr hn
    | nominal _ _ x _ hx hq =>
      subst ht
      exact (parameter_plain hx hq).elim

theorem Built.selected {d : Head} {ys : List Argument} (h : Built pr l3 p d ys) :
    GeneratedProof.SelectedHead p d := by
  cases h with
  | own _ r sc hr hn =>
    rintro m n rfl
    cases hn
    obtain ⟨hm, eq⟩ := GeneratedProof.scope_name hr
    rw [(Modules.DeclRef.decl.inj eq).1]
    exact hm
  | written c _ r sc s a xs zs _ _ _ hr _ hu hw _ =>
    exact GeneratedProof.selected_source hr (.inl ⟨s, hu⟩) hw
  | constant _ r sc a zs _ hr hc hw _ =>
    exact GeneratedProof.selected_source hr (.inr hc) hw

private theorem built_image {c : Head} {r : DeclRef} {sc : NameScope} {s : Site} {a b : Argument}
    {xs : List Argument} (gen : Generated pr l3 p (c.term xs))
    (ih : ∀ d ys, Subterm (c.term xs) (Head.term d ys) → Built pr l3 p d ys)
    (hr : ScopeOf pr l3 p r sc) (hn : Names c r) (hu : Use sc s a) (hs : substitute xs a = some b) :
    ∀ d ys, Subterm b (Head.term d ys) → Built pr l3 p d ys := by
  intro d ys hp
  rcases GeneratedProof.origin (d := d) (ys := ys) hp rfl hs with ⟨v, hv, inside⟩ | ⟨zs, hw, hz⟩
  · exact ih d ys (GeneratedProof.trans (GeneratedProof.child c hv) inside)
  · exact .written c d r sc s a xs zs ys (ih c xs (.self _)) gen hr hn hu hw hz

theorem built (formed : Formed pr l3 p) {t : Argument} (h : Generated pr l3 p t) :
    ∀ d ys, Subterm t (Head.term d ys) → Built pr l3 p d ys := by
  induction h with
  | seed r sc hr _ => exact fun d ys hp => names_own (c := .function r) hr (.function r) hp
  | nominal m n sc hr _ =>
    exact fun d ys hp => names_own (c := .nominal (.program m n)) hr (.nominal m n) hp
  | use r sc xs s a b hr gen hu hs ih =>
    exact built_image (c := .function r) gen ih hr (.function r) hu hs
  | field m n sc xs s a b hr gen hu hs ih =>
    exact built_image (c := .nominal (.program m n)) gen ih hr (.nominal m n) hu hs
  | part a b _ hp ih => exact fun d ys hq => ih d ys (GeneratedProof.trans hp hq)
  | inferred i s a gen hi ih =>
    have selected := (ih (.function i.fn) i.args (.self _)).selected
    cases hi with
    | constant sc _ source c _ hd hm item hs =>
      have hr := GeneratedProof.definition_scope selected hd
      intro d ys hp
      rcases GeneratedProof.origin (d := d) (ys := ys) hp rfl hs with ⟨v, hv, _⟩ | ⟨zs, hw, hz⟩
      · cases hv
      · exact .constant d i.fn sc c zs ys hr ⟨s, source, hm, item⟩ hw hz
    | signature sc c _ hb item hs =>
      have hr := GeneratedProof.boundary_scope selected hb
      obtain ⟨o, hu⟩ := ((writtenUsesFinite pr l3 p formed).2 i.fn sc hr).2.2 c item
      exact built_image (c := .function i.fn) gen ih hr (.function i.fn) hu hs

/-! ## Source instances -/

private theorem names_eq {d : Head} {r y : DeclRef} (h : Names d r) (g : Names d y) : r = y := by
  cases h <;> cases g <;> rfl

private theorem template_of {r : DeclRef} {sc : NameScope} (h : ScopeOf pr l3 p r sc) :
    (r, sc) ∈ templates pr l3 p p.unitModules :=
  WrittenGraph.mem_templates_of h (GeneratedProof.scope_name h).1

theorem covered (constants : ConstantApplications pr l3 p cs) {d : Head} {ys : List Argument}
    (h : Built pr l3 p d ys) : ∀ m n, Names d (.decl m n) →
    ∃ o ∈ starts (templates pr l3 p p.unitModules) cs,
      ∃ q, Trace (applications (templates pr l3 p p.unitModules)) o.1 o.2 q (.decl m n) ys := by
  induction h with
  | own d r sc hr hn =>
    intro m n hy
    cases names_eq hn hy
    exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨_, template_of hr, rfl⟩), [], .start⟩
  | written c d r sc s a xs zs ys _ _ hr hn hu hw hz ih =>
    intro m n hy
    have hr' := hr
    obtain ⟨_, name⟩ := GeneratedProof.scope_name hr'
    subst name
    obtain ⟨o, ho, q, tr⟩ := ih _ _ hn
    obtain ⟨u, located⟩ := written_iff_located.mp (GeneratedProof.written_of_part hu hw hy)
    have edge := WrittenGraph.mem_edgesOf.mpr located
    cases closed : closedArgs zs with
    | true =>
      rw [GeneratedProof.substList_closed xs zs closed] at hz
      have mem := mem_closedApplication (template_of hr) edge rfl closed
      refine ⟨(.decl m n, ys), List.mem_append_right _ (List.mem_filterMap.mpr
        ⟨(.decl m n, zs), mem_distinct.mpr (List.mem_append_left _ mem), ?_⟩), [], .start⟩
      dsimp only
      rw [hz]
      rfl
    | false =>
      exact ⟨o, ho, _, .step q _ xs ys tr (mem_openApplication (template_of hr) edge rfl closed) hz⟩
  | constant d r sc a zs ys hr hc hw hz =>
    intro m n hy
    have mem : (Modules.DeclRef.decl m n, zs) ∈ cs := by
      apply constants r sc a m n zs hr hc
      cases hy with
      | function => exact .inl hw
      | nominal => exact .inr hw
    refine ⟨(.decl m n, ys), List.mem_append_right _ (List.mem_filterMap.mpr
      ⟨(.decl m n, zs), mem_distinct.mpr (List.mem_append_right _ mem), ?_⟩), [], .start⟩
    dsimp only
    rw [hz]
    rfl

theorem source_covered (formed : Formed pr l3 p) (constants : ConstantApplications pr l3 p cs)
    {x : DeclRef × List Argument} (h : SourceInstance pr l3 p x) :
    ∃ o ∈ starts (templates pr l3 p p.unitModules) cs,
      ∃ q, Trace (applications (templates pr l3 p p.unitModules)) o.1 o.2 q x.1 x.2 := by
  obtain ⟨m, n, eq, gen | gen⟩ := h
  · rw [eq]
    exact covered constants (built formed gen (.function (.decl m n)) x.2 (.self _)) m n (.function _)
  · rw [eq]
    exact covered constants (built formed gen (.nominal (.program m n)) x.2 (.self _)) m n (.nominal m n)

/-! ## Prelude instances -/

private theorem mem_preludeApplications {r : DeclRef} {sc : NameScope} {s : Site} {a : Argument}
    {d : Head} {zs : List Argument} {ts : List Template} (ht : (r, sc) ∈ ts) (hu : Use sc s a)
    (hw : Subterm a (d.term zs)) (hd : isPrelude (d.term zs) = true) :
    (r, d.term zs) ∈ preludeApplications ts := by
  refine mem_distinct.mpr (List.mem_flatMap.mpr ⟨(r, sc), ht, List.mem_map.mpr ⟨d.term zs, ?_, rfl⟩⟩)
  refine List.mem_filter.mpr ⟨(WrittenGraph.mem_order d zs).mpr ⟨a, ?_, hw⟩, hd⟩
  exact List.mem_map.mpr ⟨(s, a), (Discovery.mem_uses FullArguments.reads).mpr hu, rfl⟩

private theorem prelude_head {d : Head} {xs ys : List Argument} (h : isPrelude (d.term xs) = true) :
    isPrelude (d.term ys) = true := by
  cases d with
  | function r => cases r <;> first | rfl | cases h
  | nominal i => cases i <;> first | rfl | cases h

private theorem term_image {d : Head} {xs zs ys : List Argument} (h : substituteList xs zs = some ys) :
    substitute xs (d.term zs) = some (d.term ys) := by
  cases d <;> simp only [Head.term] <;> rw [substitute, h] <;> rfl

private theorem source_of {c : Head} {r : DeclRef} {sc : NameScope} {xs : List Argument}
    (hr : ScopeOf pr l3 p r sc) (hn : Names c r) (gen : Generated pr l3 p (c.term xs)) :
    SourceInstance pr l3 p (r, xs) := by
  obtain ⟨_, name⟩ := GeneratedProof.scope_name hr
  subst name
  refine ⟨_, _, rfl, ?_⟩
  cases hn with
  | function => exact .inl gen
  | nominal => exact .inr gen

theorem prelude_covered {sources : List (DeclRef × List Argument)} {ds : List Argument}
    (constants : ConstantPreludes pr l3 p ds) (all : ∀ x, SourceInstance pr l3 p x → x ∈ sources)
    {d : Head} {ys : List Argument} (hd : isPrelude (d.term ys) = true) (h : Built pr l3 p d ys) :
    (∃ x ∈ sources, ∃ w ∈ preludeApplications (templates pr l3 p p.unitModules),
      substitute x.2 w.2 = some (d.term ys)) ∨
    ∃ a ∈ ds, substitute [] a = some (d.term ys) := by
  cases h with
  | own _ r sc hr hn =>
    obtain ⟨_, name⟩ := GeneratedProof.scope_name hr
    subst name
    cases hn <;> cases hd
  | written c _ r sc s a xs zs _ _ gen hr hn hu hw hz =>
    exact .inl ⟨(r, xs), all _ (source_of hr hn gen), (r, d.term zs),
      mem_preludeApplications (template_of hr) hu hw (prelude_head hd), term_image hz⟩
  | constant _ r sc a zs _ hr hc hw hz =>
    exact .inr ⟨d.term zs, constants r sc a _ hr hc hw (prelude_head hd), term_image hz⟩

end L3.ExpansionLimit

open L3 L3.ExpansionLimit L3.GeneratedProof

theorem expansionCoversInstances : ExpansionCoversInstances := by
  intro pr l3 p cs formed accepted constants fits
  dsimp only
  have within := refusal_none.mp accepted
  have cover := fun x (h : SourceInstance pr l3 p x) => source_covered formed constants h
  obtain ⟨found, len, all⟩ := from_starts within (fit_of fits)
  have source : ∀ x, SourceInstance pr l3 p x → x ∈ found := by
    intro x h
    obtain ⟨o, ho, tr⟩ := cover x h
    exact all o ho x tr
  refine ⟨cover, found, len, source, ?_⟩
  intro u hu r entry i reach m n eq
  have gen := (Kernel.callsCovered pr l3 p u formed hu r entry).1 i reach
  exact source _ ⟨m, n, eq, .inl (by rw [← eq]; exact gen)⟩

theorem expansionBoundsPrelude : ExpansionBoundsPrelude := by
  intro pr l3 p ds formed constants sources all
  let written := preludeApplications (L3.WrittenGraph.templates pr l3 p p.unitModules)
  have cover : ∀ a, Generated pr l3 p a → isPrelude a = true →
      a ∈ sources.flatMap (fun x => written.filterMap fun w => substitute x.2 w.2) ++
        ds.filterMap (substitute []) := by
    intro a gen prelude
    have found : ∃ (d : Head) (ys : List Argument), a = d.term ys := by
      cases a with
      | function r ys => exact ⟨.function r, ys, rfl⟩
      | nominal i ys => exact ⟨.nominal i, ys, rfl⟩
      | _ => cases prelude
    obtain ⟨d, ys, rfl⟩ := found
    rcases prelude_covered constants all prelude (built formed gen d ys (.self _)) with
      ⟨x, hx, w, hw, eq⟩ | ⟨b, hb, eq⟩
    · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨x, hx, List.mem_filterMap.mpr ⟨w, hw, eq⟩⟩)
    · exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨b, hb, eq⟩)
  refine ⟨_, ?_, cover, ?_⟩
  · have each : ∀ xs : List (Modules.DeclRef × List Argument),
        (xs.flatMap fun x => written.filterMap fun w => substitute x.2 w.2).length ≤
          xs.length * written.length := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        have one := List.length_filterMap_le (fun w => substitute x.2 w.2) written
        rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        omega
    rw [List.length_append]
    exact Nat.add_le_add (each sources) (List.length_filterMap_le _ _)
  · intro u hu r entry i reach n eq
    refine cover _ ((Kernel.callsCovered pr l3 p u formed hu r entry).1 i reach) ?_
    rw [eq]
    rfl

end Kernel

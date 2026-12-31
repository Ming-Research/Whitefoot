module

public import Whitefoot.TypeProof.InputNominals
public import Whitefoot.TypeProof.RootCycles
public import Whitefoot.TypeProof.CycleReports
public import Whitefoot.TypeProof.EntryViews

/-! # TYPE-2's site order on a module's input (#1619)

A cycle the search finds from one of the module's starts passes only
`key` identities, whose candidate sites both programs read alike. Every
candidate's record belongs to a unit module. A module program's input forms
the program's bound unit. A bundle's input orders the bundle's records,
then every library module's records in the library's row order; the
program's bound unit keeps the selected library modules of those, in the
same order, and distinct library modules have distinct records. So the
two orders compare any two candidates' records alike. -/

@[expose] public section


namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclView)
open ModuleTables (Known known_named)
open Modules.Selection (registered scan Rows)

/-! ## Lists -/

theorem flatMap_congr' {α β : Type} {F G : α → List β} :
    ∀ {l : List α}, (∀ x ∈ l, F x = G x) → l.flatMap F = l.flatMap G
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h x List.mem_cons_self,
      flatMap_congr' fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem nodup_map_inj {α β : Type} {f : α → β} (inj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_inj inj h.2⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.mp hm
    exact h.1 (inj _ _ e ▸ hb)

/-! ## Positions of first occurrences -/

theorem lt_filter {l : List FileId} {Q : FileId → Bool} {f g : FileId} (hf : Q f = true) (hg : Q g = true) :
    (Modules.indexOf f l < Modules.indexOf g l ↔
      Modules.indexOf f (l.filter Q) < Modules.indexOf g (l.filter Q)) := by
  induction l with
  | nil => simp [Modules.indexOf]
  | cons x xs ih =>
    by_cases hq : Q x = true
    · rw [List.filter_cons_of_pos hq]
      by_cases hxf : (x == f) = true <;> by_cases hxg : (x == g) = true <;>
        simp [Modules.indexOf, hxf, hxg, ih]
    · have hxf : (x == f) = false := by
        cases e : (x == f)
        · rfl
        · rw [eq_of_beq e] at hq
          exact absurd hf hq
      have hxg : (x == g) = false := by
        cases e : (x == g)
        · rfl
        · rw [eq_of_beq e] at hq
          exact absurd hg hq
      rw [List.filter_cons_of_neg hq]
      simp [Modules.indexOf, hxf, hxg, ih]

theorem lt_prefix {X1 X2 : List FileId} {f g : FileId} :
    ∀ P : List FileId, (f ∉ P → g ∉ P →
      (Modules.indexOf f X1 < Modules.indexOf g X1 ↔ Modules.indexOf f X2 < Modules.indexOf g X2)) →
    (Modules.indexOf f (P ++ X1) < Modules.indexOf g (P ++ X1) ↔
      Modules.indexOf f (P ++ X2) < Modules.indexOf g (P ++ X2))
  | [], h => h (fun h => nomatch h) (fun h => nomatch h)
  | x :: P, h => by
    by_cases hxf : (x == f) = true
    · by_cases hxg : (x == g) = true <;> simp [Modules.indexOf, hxf, hxg]
    · by_cases hxg : (x == g) = true
      · simp [Modules.indexOf, hxf, hxg]
      · have ih := lt_prefix P fun nf ng => h (fun hm => by
            rcases List.mem_cons.mp hm with e | e
            · exact hxf (by rw [← e]; exact beq_self_eq_true f)
            · exact nf e) (fun hm => by
            rcases List.mem_cons.mp hm with e | e
            · exact hxg (by rw [← e]; exact beq_self_eq_true g)
            · exact ng e)
        simp only [List.cons_append, Modules.indexOf, hxf, hxg, Bool.false_eq_true, ↓reduceIte,
          Nat.add_lt_add_iff_right]
        exact ih

/-- The selected blocks of a duplicate-free list of blocks are the filter
of its blocks by membership in a selected block. -/
theorem flatMap_sublist_filter (R : ModId → List FileId) (Q : FileId → Bool) {S F : List ModId}
    (sub : S.Sublist F) (nd : F.Nodup) (hin : ∀ n ∈ S, ∀ f ∈ R n, Q f = true)
    (hout : ∀ n ∈ F, n ∉ S → ∀ f ∈ R n, Q f = false) : (F.flatMap R).filter Q = S.flatMap R := by
  induction sub with
  | slnil => rfl
  | @cons l1 l2 a h ih =>
    obtain ⟨na, nd'⟩ := List.nodup_cons.mp nd
    have notin : a ∉ l1 := fun ha => na (h.subset ha)
    rw [List.flatMap_cons, List.filter_append,
      List.filter_eq_nil_iff.mpr fun f hf => by rw [hout a List.mem_cons_self notin f hf]; exact Bool.false_ne_true,
      List.nil_append]
    exact ih nd' hin fun n hn hn1 => hout n (List.mem_cons_of_mem _ hn) hn1
  | @cons_cons l1 l2 a h ih =>
    obtain ⟨na, nd'⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons, List.flatMap_cons, List.filter_append,
      List.filter_eq_self.mpr fun f hf => hin a List.mem_cons_self f hf]
    congr 1
    refine ih nd' (fun n hn => hin n (List.mem_cons_of_mem _ hn)) fun n hn hn1 => ?_
    refine hout n (List.mem_cons_of_mem _ hn) fun hm => ?_
    rcases List.mem_cons.mp hm with e | e
    · rw [e] at hn
      exact na hn
    · exact hn1 e

/-! ## The library's rows -/

theorem scan_all (seeds : List (List String)) :
    ∀ rs : List Modules.Row, (∀ c ∈ registered rs, c ∈ seeds) → (scan rs seeds).2 = registered rs
  | [], _ => rfl
  | r :: rs, h => by
    change (Modules.selectRow r (scan rs seeds)).2 = _
    cases e : r.path.root == .pkg
    · have hreg : registered (r :: rs) = registered rs := by simp [registered, e]
      rw [hreg] at h ⊢
      have ih := scan_all seeds rs h
      simpa [Modules.selectRow, e] using ih
    · have hreg : registered (r :: rs) = r.path.comps :: registered rs := by simp [registered, e]
      rw [hreg] at h ⊢
      have ih := scan_all seeds rs fun c hc => h c (List.mem_cons_of_mem _ hc)
      have hx : r.path.comps ∈ (scan rs seeds).1 := Modules.Selection.retained (h _ List.mem_cons_self) rs
      simp [Modules.selectRow, e, hx, ih]

theorem rows_nodup {p : Modules.Program} {w : Modules.Walk} {d : Modules.DirId} {prev : List (List String)}
    {rs : List Modules.Row} (h : Rows p w d prev rs) : (registered rs).Nodup ∧ ∀ c ∈ registered rs, c ∉ prev := by
  induction h with
  | nil => exact ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | @cons prev r rs hroot hn _ _ ih =>
    have hreg : registered (r :: rs) = r.path.comps :: registered rs := by
      simp only [registered, List.filterMap_cons, hroot,
        show (Modules.Root.pkg == Modules.Root.pkg) = true from rfl, ↓reduceIte]
    rw [hreg]
    refine ⟨List.nodup_cons.mpr ⟨fun hm => ih.2 _ hm (List.mem_append_right _ List.mem_cons_self), ih.1⟩, ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with e | hc
    · rw [e]
      exact hn
    · exact fun hp => ih.2 c hc (List.mem_append_left _ hp)

/-! ## Records of library modules -/

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId} {u0 : Modules.BoundUnit}

theorem recordsOf_dir {q : Modules.Program} {n : ModId} (hb : q.isBundleModule n = false) {f : FileId}
    (hf : f ∈ q.recordsOf n) : f.1 = n.dir := by
  unfold Modules.Program.recordsOf at hf
  simp only [hb, Bool.false_eq_true, ↓reduceIte] at hf
  rcases List.mem_append.mp hf with hf | hf
  · split at hf
    · rw [List.mem_singleton.mp hf]
      rfl
    · cases hf
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf
    rfl

theorem dir_inj {a b : ModId} (ha : a.pkg = b.pkg) (h : a.dir = b.dir) : a = b := by
  have hp : a.path = b.path := by
    have h' : a.pkg ++ a.path = b.pkg ++ b.path := h
    rw [ha] at h'
    exact List.append_cancel_left h'
  obtain ⟨pa, xa⟩ := a
  obtain ⟨pb, xb⟩ := b
  have ha' : pa = pb := ha
  have hp' : xa = xb := hp
  rw [ha', hp']

theorem moduleRecords_ok {q : Modules.Program} {n : ModId} {rs : List FileId}
    (h : Modules.moduleRecords q n = .ok rs) : rs = q.recordsOf n := by
  cases hb : q.isBundleModule n
  · simp only [Modules.moduleRecords, hb, Bool.false_eq_true, ↓reduceIte] at h
    repeat' split at h
    all_goals first | contradiction | (cases h; rfl)
  · simp only [Modules.moduleRecords, hb, ↓reduceIte] at h
    cases hx : q.recordsOf n with
    | nil => simp [hx] at h
    | cons a r =>
      have e : a :: r = rs := by simpa only [hx, Modules.Formed.ok.injEq] using h
      exact e.symm

theorem mapM_records {q : Modules.Program} :
    ∀ {xs : List ModId} {ys : List (ModId × List FileId)}, xs.mapM (fun n => do
      let r ← Modules.moduleRecords q n
      pure (n, r)) = .ok ys → ys = xs.map fun n => (n, q.recordsOf n) := by
  letI : LawfulMonad Modules.Formed := LawfulMonad.mk' _
    (id_map := by intro α x; cases x <;> rfl)
    (pure_bind := by intros; rfl)
    (bind_assoc := by intro α β γ x f k; cases x <;> rfl)
  intro xs
  induction xs with
  | nil =>
    intro ys h
    simp only [List.mapM_nil] at h
    change Modules.Formed.ok _ = Modules.Formed.ok _ at h
    cases h
    rfl
  | cons a xs ih =>
    intro ys h
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := Modules.Selection.bind_ok h
    obtain ⟨bs, hbs, h⟩ := Modules.Selection.bind_ok h
    obtain ⟨r, hr, e⟩ := Modules.Selection.bind_ok hb
    change Modules.Formed.ok _ = Modules.Formed.ok _ at e
    change Modules.Formed.ok _ = Modules.Formed.ok _ at h
    cases e
    cases h
    rw [moduleRecords_ok hr, ih hbs]
    rfl

theorem lookup_map (R : ModId → List FileId) {n : ModId} :
    ∀ {xs : List ModId}, n ∈ xs → (xs.map fun x => (x, R x)).lookup n = some (R n)
  | [], hn => nomatch hn
  | a :: xs, hn => by
    simp only [List.map_cons, List.lookup]
    cases e : (n == a)
    · exact lookup_map R ((List.mem_cons.mp hn).resolve_left fun h => by
        rw [h] at e
        simp at e)
    · rw [eq_of_beq e]

theorem ordinal_of {u : Modules.BoundUnit} {R : ModId → List FileId}
    (hr : u.records = u.modules.map fun n => (n, R n)) (f : FileId) :
    u.ordinal f = Modules.indexOf f (u.modules.flatMap R) := by
  unfold Modules.BoundUnit.ordinal Modules.BoundUnit.recordOrder
  rw [hr]
  congr 1
  apply flatMap_congr'
  intro n hn
  rw [lookup_map R hn]
  rfl

/-- A bundle program orders its records, then its selected library
modules' records. -/
theorem bundle_order (hm : m ∈ p.unitModules) {files : List FileId} (hmain : p.main = .bundle files) (f : FileId) :
    p.unitOrdinal f = Modules.indexOf f
      (files ++ (Modules.Selection.stdList p (Modules.bundleSeeds p files)).flatMap p.recordsOf) := by
  obtain ⟨v, hu, _⟩ := unit_ok hm
  have bm : p.isBundleModule ⟨p.ownRoot, []⟩ = true := by simp [Modules.Program.isBundleModule, hmain]
  have rf : p.recordsOf ⟨p.ownRoot, []⟩ = files := by
    simp only [Modules.Program.recordsOf, bm, ↓reduceIte, hmain]
  unfold Modules.Program.unitOrdinal
  rw [hu]
  unfold Modules.boundUnit at hu
  simp only [hmain] at hu
  obtain ⟨rs, hrs, hu⟩ := Modules.Selection.bind_ok hu
  obtain ⟨z, _, hu⟩ := Modules.Selection.bind_ok hu
  obtain ⟨recs, hrecs, hu⟩ := Modules.Selection.bind_ok hu
  change Modules.Formed.ok _ = Modules.Formed.ok v at hu
  cases hu
  have ers : rs = files := (moduleRecords_ok hrs).trans rf
  show Modules.BoundUnit.ordinal _ f = _
  rw [ordinal_of (R := p.recordsOf) (by rw [mapM_records hrecs, moduleRecords_ok hrs]; rfl) f]
  dsimp only
  rw [List.flatMap_cons, rf, ers]
  rfl

/-- A module program's input forms the program's bound unit. -/
theorem unit_read (hm : m ∈ p.unitModules) {r : Modules.DirId} (hmain : p.main = .graph r) :
    Modules.boundUnit (read p m).program = Modules.boundUnit p := by
  obtain ⟨v, hu, _⟩ := unit_ok hm
  have hw : (Modules.withEntries p []).main = .graph r := (EntryChange.sameData p []).main.trans hmain
  exact (EntryChange.graphsUnit (q := (read p m).program) hw (sameGraphOf rfl rfl rfl rfl) rfl).trans
    (EntryChange.clearedUnit p hu)

/-- A record of a unit module. -/
def UnitFile (p : Modules.Program) (f : FileId) : Prop := ∃ n ∈ p.unitModules, f ∈ p.recordsOf n

/-- The input's order compares two unit modules' records as the program's does. -/
theorem order_agree (hm : m ∈ p.unitModules) {f g : FileId} (hf : UnitFile p f) (hg : UnitFile p g) :
    ((read p m).order f < (read p m).order g ↔ p.unitOrdinal f < p.unitOrdinal g) := by
  have gd := readData p m
  cases hmain : p.main with
  | graph r =>
    have hq : (read p m).program.main = .graph r := gd.main.trans hmain
    have ord : (read p m).order = (read p m).program.unitOrdinal := by
      unfold ModuleInput.order
      simp only [hq]
    have uo : (read p m).program.unitOrdinal = p.unitOrdinal := by
      unfold Modules.Program.unitOrdinal
      rw [unit_read hm hmain]
    rw [ord, uo]
  | bundle files =>
    have hq : (read p m).program.main = .bundle files := gd.main.trans hmain
    have rows : ((read p m).program.graphAt (read p m).program.stdRoot).rows = (p.graphAt p.stdRoot).rows := by
      rw [gd.std]
      exact gd.rows p.stdRoot
    obtain ⟨F, hF⟩ : ∃ F : List ModId,
        F = (registered (p.graphAt p.stdRoot).rows).map fun c => (⟨p.stdRoot, c⟩ : ModId) := ⟨_, rfl⟩
    have ord : ∀ x, (read p m).order x = Modules.indexOf x (files ++ F.flatMap p.recordsOf) := by
      intro x
      have recs : (read p m).program.recordsOf = p.recordsOf := funext gd.recordsOfEq
      have close : Modules.stdClose (read p m).program
          (Modules.registeredIn ((read p m).program.graphAt (read p m).program.stdRoot)) =
          registered (p.graphAt p.stdRoot).rows := by
        rw [gd.closeEq]
        show (scan (p.graphAt p.stdRoot).rows _).2 = _
        apply scan_all
        intro c hc
        show c ∈ registered ((read p m).program.graphAt (read p m).program.stdRoot).rows
        rw [rows]
        exact hc
      unfold ModuleInput.order
      simp only [hq]
      rw [close, recs, gd.std, hF]
    rw [ord, ord, bundle_order hm hmain, bundle_order hm hmain]
    obtain ⟨v, hu, hv⟩ := unit_ok hm
    have m0 : p.isBundleModule ⟨p.ownRoot, []⟩ = true := by simp [Modules.Program.isBundleModule, hmain]
    have rf : p.recordsOf ⟨p.ownRoot, []⟩ = files := by
      simp only [Modules.Program.recordsOf, m0, ↓reduceIte, hmain]
    obtain ⟨hz, hmods⟩ := bundleUnit hu hmain
    rw [rf] at hz hmods
    generalize hS : Modules.Selection.stdList p (Modules.bundleSeeds p files) = S at hz hmods ⊢
    have units : p.unitModules = ⟨p.ownRoot, []⟩ :: S := hv.trans hmods
    -- a unit record outside the bundle's records is a selected library module's
    have place : ∀ x, UnitFile p x → x ∉ files → ∃ n ∈ S, x ∈ p.recordsOf n := by
      rintro x ⟨n, hn, hx⟩ nx
      rw [units] at hn
      rcases List.mem_cons.mp hn with e | hn
      · rw [e, rf] at hx
        exact absurd hx nx
      · exact ⟨n, hn, hx⟩
    apply lt_prefix files
    intro nf ng
    obtain ⟨nf', hnf, hfx⟩ := place f hf nf
    obtain ⟨ng', hng, hgx⟩ := place g hg ng
    -- the library graph forms, so its registered paths are distinct
    obtain ⟨z, hz⟩ := hz
    have ne : S.isEmpty = false := by
      cases S with
      | nil => cases hnf
      | cons _ _ => rfl
    unfold Modules.stdFormation at hz
    simp only [ne, Bool.false_eq_true, ↓reduceIte] at hz
    obtain ⟨w, hw, _⟩ := Modules.Selection.bind_ok hz
    obtain ⟨hmem, _, hrows, _⟩ := Modules.Selection.graph_ok hw
    have nd := (rows_nodup (Modules.Selection.rows_ok (hrows _ hmem))).1
    have lib : ∀ n ∈ F, n.pkg = p.stdRoot := by
      intro n hn
      rw [hF] at hn
      obtain ⟨c, _, e⟩ := List.mem_map.mp hn
      rw [← e]
    have libS : ∀ n ∈ S, n.pkg = p.stdRoot := by
      intro n hn
      rw [← hS] at hn
      exact (std_listed hn).1
    have plainOf : ∀ n : ModId, n.pkg = p.stdRoot → p.isBundleModule n = false := fun n h => std_plain hmain h
    have sub : S.Sublist F := by
      rw [← hS, hF]
      exact (Modules.Selection.scan_order (p.graphAt p.stdRoot).rows (Modules.bundleSeeds p files)).map
        (fun c => (⟨p.stdRoot, c⟩ : ModId))
    have ndF : F.Nodup := by
      rw [hF]
      exact nodup_map_inj (fun a b e => congrArg Modules.ModId.path e) nd
    let Q : FileId → Bool := fun x => S.any fun n => (p.recordsOf n).contains x
    have Qof : ∀ n ∈ S, ∀ x ∈ p.recordsOf n, Q x = true := fun n hn x hx =>
      List.any_eq_true.mpr ⟨n, hn, List.contains_iff_mem.mpr hx⟩
    have hout : ∀ n ∈ F, n ∉ S → ∀ x ∈ p.recordsOf n, Q x = false := by
      intro n hn nS x hx
      cases hQ : Q x
      · rfl
      · exfalso
        obtain ⟨n', hn', hc⟩ := List.any_eq_true.mp hQ
        have hx' := List.contains_iff_mem.mp hc
        have same : n = n' := dir_inj ((lib n hn).trans (libS n' hn').symm)
          ((recordsOf_dir (plainOf n (lib n hn)) hx).symm.trans
            (recordsOf_dir (plainOf n' (libS n' hn')) hx'))
        apply nS
        rw [same]
        exact hn'
    rw [← flatMap_sublist_filter p.recordsOf Q sub ndF Qof hout]
    exact lt_filter (Qof nf' hnf f hfx) (Qof ng' hng g hgx)

/-! ## The cycle's identities -/

theorem trace_reach {inv : Inventory} {steps : List LayoutStep} :
    ∀ {u w : Ty}, LayoutTrace inv u steps w →
      (∀ s ∈ steps, Reach (layoutStepTys inv) u s.owner) ∧ Reach (layoutStepTys inv) u w := by
  induction steps with
  | nil =>
    intro u w h
    have e : u = w := h
    rw [e]
    exact ⟨(fun _ hs => nomatch hs), .refl _⟩
  | cons s ss ih =>
    intro u w h
    obtain ⟨hown, ⟨name, hidx⟩, rest⟩ := h
    have hchild : s.child ∈ layoutStepTys inv u := by
      rw [← RootCycles.fieldSteps_fst]
      exact List.mem_map.mpr ⟨(s.child, name), List.mem_of_getElem? hidx, rfl⟩
    obtain ⟨own, reach⟩ := ih rest
    refine ⟨fun x hx => ?_, .step _ _ _ hchild reach⟩
    rcases List.mem_cons.mp hx with e | hx
    · rw [e, hown]
      exact .refl _
    · exact .step _ _ _ hchild (own x hx)

/-- Every key of a cycle found from one of the module's starts names a
`key` identity. -/
theorem cycle_keys (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    (hm : m ∈ p.unitModules) (walks : LayoutSearchExact) {t : Ty}
    (ht : t ∈ LayoutReports.starts ((read p m).inventory pr l3) (read p m).nominals m) {r : LayoutSearch.Return}
    (hr : LayoutSearch.search ((read p m).inventory pr l3) .belowRoot t = .found r) :
    ∀ k ∈ LayoutReports.keys r.cycle, ∃ n name, k.1 = .program n name ∧ key p m (.program n name) := by
  have laws : LayoutSearch.Laws := walks
  obtain ⟨_, u, stem, _, cyc⟩ := (laws.replay _ _ _ _ hr).1
  have tu := (trace_reach stem).2
  have owners := (trace_reach cyc).1
  have start : Known (key p m) t :=
    ModuleTables.starts_known (rel := key p m) (m := m) (fun k => (Or.inl rfl : key p m (.program m k))) t ht
  intro k hk
  obtain ⟨s, hs, n, name, ts, cs, fs, hown, e⟩ := LayoutReports.mem_keys.mp hk
  have reach := RootCycles.reach_trans tu (owners s hs)
  rw [hown] at reach
  have kn := (tableAgree C L E hm).reachKnown start reach
  rw [e]
  exact ⟨n, name, rfl, (known_named.mp kn).1⟩

/-! ## Candidate sites -/

theorem writtenFields_mem {d : DeclView} {fv : Modules.FieldView} (h : fv ∈ LayoutReports.writtenFields d) :
    fv ∈ d.fields := by
  unfold LayoutReports.writtenFields at h
  rcases List.mem_append.mp h with h | h
  · exact (List.mem_filter.mp h).1
  · obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h
    exact (List.mem_filter.mp h).1

theorem resolved_eq (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) {n : ModId} {f : FileId} {d : DeclView}
    (h : retained p m n f d) {fv : Modules.FieldView} (hfv : fv ∈ d.fields) :
    LayoutReports.resolved (NameScope.of pr l3 (read p m).program n f d) fv =
      LayoutReports.resolved (NameScope.of pr l3 p n f d) fv := by
  unfold LayoutReports.resolved
  apply filterMap_congr'
  intro tok htok
  cases tok with
  | name q k =>
    have cov := raw_covered (pr := pr) (l3 := l3) (n := n) C.source (decls_file (retained_decls h)).2
      (InputTyping.fieldMem hfv) _ htok
    have cov' : SourceRecord.roleCovered f (p.view f) (typeNameUse q none fv.site) = true := cov
    have e := (L.names n f d h).2.2.2.2 (typeNameUse q none fv.site) cov'
    dsimp only
    rw [e]
    simp only [NameScope.of, stdRoot_read]
  | _ => rfl

theorem fields_filter (q : Modules.Program) (n : ModId) (k : String) (i : Nat) :
    ∀ ds : List (ModId × FileId × DeclView),
      LayoutReports.fields pr l3 q ds (.program n k, i) =
        LayoutReports.fields pr l3 q (ds.filter (KeyAt n k)) (.program n k, i)
  | [] => rfl
  | ⟨n', f, d⟩ :: xs => by
    have ih := fields_filter q n k i xs
    unfold LayoutReports.fields at ih ⊢
    by_cases e : KeyAt n k (n', f, d) = true
    · rw [List.filter_cons_of_pos e, List.filterMap_cons, List.filterMap_cons, ih]
    · have e2 : ¬ ((DeclId.program n k == DeclId.program n' d.name) = true) := by
        intro h
        apply e
        simp only [beq_iff_eq, DeclId.program.injEq] at h
        simp [KeyAt, h.1, h.2]
      rw [List.filter_cons_of_neg e, List.filterMap_cons, ih]
      simp only [e2, Bool.false_eq_true, ↓reduceIte]

/-- A `key` identity's candidate sites are read alike. -/
theorem records_eq (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (hm : m ∈ p.unitModules)
    {n : ModId} {k : String} (hk : key p m (.program n k)) (i : Nat) :
    LayoutReports.fields pr l3 (read p m).program (read p m).nominals (.program n k, i) =
      LayoutReports.fields pr l3 p p.nominals (.program n k, i) := by
  rw [fields_filter (read p m).program n k i, fields_filter p n k i, triples_agree C L hm hk]
  unfold LayoutReports.fields
  apply filterMap_congr'
  intro x hx
  obtain ⟨e1, _, hret⟩ := key_retained L hk hx
  obtain ⟨n', f, d⟩ := x
  dsimp only at e1 hret ⊢
  subst e1
  split
  · cases ho : (LayoutReports.writtenFields d)[i]? with
    | none => rfl
    | some fv =>
      simp only [Option.map_some]
      rw [resolved_eq C L hret (writtenFields_mem (List.mem_of_getElem? ho))]
  · rfl

/-- Every candidate the whole program reads is a unit module's record. -/
theorem cand_file {key : LayoutReports.Key} {x : LayoutReports.Candidate}
    (hx : x ∈ LayoutReports.fields pr l3 p p.nominals key) : UnitFile p x.file := by
  unfold LayoutReports.fields at hx
  obtain ⟨⟨n, f, d⟩, ht, e⟩ := List.mem_filterMap.mp hx
  dsimp only at e
  split at e
  · obtain ⟨fv, _, e⟩ := Option.map_eq_some_iff.mp e
    rw [← e]
    obtain ⟨hn, mem, _⟩ := PartTypes.nominal_source.mp ht
    exact ⟨n, hn, (mem_moduleDecls mem).1⟩
  · cases e

/-- TYPE-2 orders each cycle's candidate sites alike in both programs. -/
theorem sites_of (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    (hm : m ∈ p.unitModules) (walks : LayoutSearchExact) :
    LayoutReports.CorrespondOn
      (LayoutReports.source pr l3 (read p m).program (read p m).nominals (read p m).order)
      (LayoutReports.source pr l3 p p.nominals p.unitOrdinal) ((read p m).inventory pr l3)
      (LayoutReports.starts ((read p m).inventory pr l3) (read p m).nominals m) := by
  intro t ht r hr
  have keys := cycle_keys C L E hm walks ht hr
  have recs : ∀ k ∈ LayoutReports.keys r.cycle,
      (LayoutReports.source pr l3 (read p m).program (read p m).nominals (read p m).order).records k =
        (LayoutReports.source pr l3 p p.nominals p.unitOrdinal).records k := by
    intro k hk
    obtain ⟨n, name, e, hkey⟩ := keys k hk
    obtain ⟨id, i⟩ := k
    dsimp only at e
    rw [e]
    exact records_eq C L hm hkey i
  refine ⟨recs, fun x hx y hy => ?_⟩
  have file : ∀ z ∈ LayoutReports.eligible
      (LayoutReports.source pr l3 (read p m).program (read p m).nominals (read p m).order) r.cycle,
      UnitFile p z.file := by
    intro z hz
    unfold LayoutReports.eligible at hz
    obtain ⟨k, hk, hzk⟩ := List.mem_flatMap.mp (List.mem_filter.mp hz).1
    rw [recs k hk] at hzk
    exact cand_file hzk
  have h1 := order_agree hm (file x hx) (file y hy)
  have h2 := order_agree hm (file y hy) (file x hx)
  unfold LayoutReports.earlier
  simp only [LayoutReports.source]
  apply decide_eq_decide.mpr
  constructor
  · rintro (h | ⟨h, hs⟩)
    · exact .inl (h1.mp h)
    · refine .inr ⟨?_, hs⟩
      have a : ¬ p.unitOrdinal x.file < p.unitOrdinal y.file := fun h' => by have := h1.mpr h'; omega
      have b : ¬ p.unitOrdinal y.file < p.unitOrdinal x.file := fun h' => by have := h2.mpr h'; omega
      omega
  · rintro (h | ⟨h, hs⟩)
    · exact .inl (h1.mpr h)
    · refine .inr ⟨?_, hs⟩
      have a : ¬ (read p m).order x.file < (read p m).order y.file := fun h' => by have := h1.mp h'; omega
      have b : ¬ (read p m).order y.file < (read p m).order x.file := fun h' => by have := h2.mp h'; omega
      omega

end Kernel.L3.ModuleInput

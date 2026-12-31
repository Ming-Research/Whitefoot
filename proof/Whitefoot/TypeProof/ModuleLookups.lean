module

public import Whitefoot.Modules.ClosedWorld
public import Whitefoot.TypeProof.ModuleInputView
public import Whitefoot.TypeProof.ModuleResolution
public import Whitefoot.TypeProof.Names
public import Whitefoot.TypeProof.WrittenCycles

/-!
# The lookups of a module's restricted input (#1556)

The restricted program stores the module's own records and the interface
record of each request, each as the source program stores it. A retained
declaration's lookups read its record, the records its module sees and the
interface declarations of the modules it may name. Every such module is the
module itself or a request: in a module program a request is any other
module of the closure scope, which is closed under naming once the unit
forms; a bundle requests the selected library modules, and its records
name only those along the aliases and paths they write. A qualified use
whose role admits no module domain fails in every program, so it needs no
written path.
-/

@[expose] public section


namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DirId RecordView DeclView BoundUnit ScopeView closureScope
  withEntries stdClose bundleSeeds recordModules registeredIn isInterface boundUnit reachLoop dedup)
open Modules.Selection (stdList ownList libraries bind_ok)
open EntryChange (SameGraphData RecordReads PathReads)

/-! ## Lists -/

private theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β}
    (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons e l ih =>
    obtain ⟨k, c⟩ := e
    cases hk : a == k
    · simp only [List.lookup, hk] at h
      exact List.mem_cons_of_mem _ (ih h)
    · simp only [List.lookup, hk, Option.some.injEq] at h
      subst h
      rw [beq_iff_eq.mp hk]
      exact List.mem_cons_self

private theorem lookup_isSome {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β}
    (h : (a, b) ∈ l) : ∃ c, l.lookup a = some c := by
  induction l with
  | nil => cases h
  | cons e l ih =>
    obtain ⟨k, c⟩ := e
    cases hk : a == k
    · rcases List.mem_cons.mp h with h | h
      · cases h
        simp at hk
      · obtain ⟨d, hd⟩ := ih h
        exact ⟨d, by simp only [List.lookup, hk]; exact hd⟩
    · exact ⟨c, by simp only [List.lookup, hk]⟩

/-- A store of first hits answers each key it lists with the first hit. -/
private theorem lookup_hits {L : List (FileId × RecordView)} {a : FileId → Option RecordView}
    (hall : ∀ e ∈ L, a e.1 = some e.2) {x : FileId}
    (listed : ∀ r, a x = some r → (x, r) ∈ L) : L.lookup x = a x := by
  cases h : L.lookup x with
  | some r => exact (hall _ (lookup_mem h)).symm
  | none =>
    cases hx : a x with
    | none => rfl
    | some r =>
      obtain ⟨c, hc⟩ := lookup_isSome (listed r hx)
      rw [h] at hc
      cases hc

private theorem keyed {k : FileId} {o : Option RecordView} {e : FileId × RecordView}
    (h : o.map (k, ·) = some e) : o = some e.2 ∧ k = e.1 := by
  cases o with
  | none => cases h
  | some r =>
    cases h
    exact ⟨rfl, rfl⟩

private theorem mem_insertBy {α : Type} {lt : α → α → Bool} {x y : α} :
    ∀ {ys : List α}, x ∈ Modules.insertBy lt y ys → x = y ∨ x ∈ ys
  | [], h => by simpa [Modules.insertBy] using h
  | z :: zs, h => by
    simp only [Modules.insertBy] at h
    split at h
    · rcases List.mem_cons.mp h with h | h
      · exact .inr (h ▸ List.mem_cons_self)
      · rcases mem_insertBy h with h | h
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.mp h with h | h
      · exact .inl h
      · exact .inr h

private theorem mem_sortBy {α : Type} {lt : α → α → Bool} {x : α} :
    ∀ {l : List α}, x ∈ Modules.sortBy lt l → x ∈ l
  | [], h => by simp [Modules.sortBy] at h
  | y :: ys, h => by
    simp only [Modules.sortBy, List.foldr_cons] at h
    rcases mem_insertBy h with h | h
    · exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_sortBy (l := ys) h)

private theorem flatMap_nil {α β : Type} {l : List α} {f : α → List β} (h : ∀ a ∈ l, f a = []) :
    l.flatMap f = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, h a List.mem_cons_self, List.nil_append]
    exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)

private theorem filter_nil_mem {α : Type} {P : α → Bool} {l : List α} {x : α}
    (h : l.filter P = []) (hx : x ∈ l) : P x = false := by
  cases hp : P x
  · rfl
  · have mem : x ∈ l.filter P := List.mem_filter.mpr ⟨hx, hp⟩
    rw [h] at mem
    cases mem

private theorem filter_flatMap {α β : Type} (l : List α) (g : α → List β) (P : β → Bool) :
    (l.flatMap g).filter P = l.flatMap fun a => (g a).filter P := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.filter_append, ih]

private theorem filter_length {α : Type} (P : α → Bool) : ∀ l : List α, (l.filter P).length ≤ l.length
  | [] => by simp
  | a :: l => by
    have := filter_length P l
    cases h : P a <;> simp [h] <;> omega

private theorem filterMap_length {α β : Type} (f : α → Option β) :
    ∀ l : List α, (l.filterMap f).length ≤ l.length
  | [] => by simp
  | a :: l => by
    have := filterMap_length f l
    cases h : f a <;> simp [h] <;> omega

/-- The first element satisfying `Q` lies in a prefix that holds one. -/
private theorem find_prefix {α : Type} {Q : α → Bool} :
    ∀ {A : List α} (C : List α), (∃ x ∈ A, Q x = true) → (A ++ C).find? Q = A.find? Q
  | [], _, ⟨_, h, _⟩ => by cases h
  | a :: A, C, ⟨x, hx, hq⟩ => by
    simp only [List.cons_append, List.find?_cons]
    cases ha : Q a
    · rcases List.mem_cons.mp hx with rfl | hx
      · rw [ha] at hq
        cases hq
      · exact find_prefix C ⟨x, hx, hq⟩
    · rfl

/-! ## The records of the restricted program -/

/-- The program selection reads: the own records erased, no interfaces. -/
def ownProgram (p : Modules.Program) (m : ModId) : Modules.Program := (ofView m (ownView (withEntries p []) m)).program

theorem ownGraph (p : Modules.Program) (m : ModId) : SameGraphData (ownProgram p m) p := ownProgramData p m

theorem ownScope (p : Modules.Program) (m : ModId) : closureScope (ownProgram p m) m = closureScope p m :=
  ownClosure p m

theorem readData (p : Modules.Program) (m : ModId) : SameGraphData (read p m).program p :=
  sameGraphTrans (y := withEntries p []) (sameGraphOf rfl rfl rfl rfl) (EntryChange.sameData p [])

theorem hit_eq {p : Modules.Program} (hs : SourceFormat p) (f : FileId) : hit p f = p.records.lookup f := by
  have h : hit p f = p.untyped.records.lookup f := (ReportModules.lookupRecord p.records f).symm
  rw [h, hs.unfilled]

theorem own_records (p : Modules.Program) (m : ModId) :
    (ownProgram p m).records = (p.recordsOf m).filterMap fun f => (hit p f).map (f, ·) := by
  simp only [ownProgram, ofView, ownView_of, ownOf, ScopeView.of, List.filterMap_map, List.map_map,
    Function.comp_def, erased_projection, hit, List.filterMap_nil, List.append_nil]

/-- The restricted program stores the own records, then the interface
record of each request, each the first hit of the source program erased. -/
theorem records_read (p : Modules.Program) (m : ModId) :
    (read p m).program.records =
      (p.recordsOf m).filterMap (fun f => (hit p f).map (f, ·)) ++
      (read p m).interfaces.filterMap (fun n => (hit p n.interfaceFile).map (n.interfaceFile, ·)) := by
  rw [requested]
  unfold read
  simp only [ofView, readView, ownView_of, ownOf, ScopeView.of, List.filterMap_map, List.map_map,
    Function.comp_def, erased_projection, hit]

theorem entries_hit (p : Modules.Program) (m : ModId) :
    ∀ e ∈ (read p m).program.records, hit p e.1 = some e.2 := by
  intro e he
  rw [records_read] at he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨f, _, hf⟩ := List.mem_filterMap.mp he
    obtain ⟨h1, h2⟩ := keyed hf
    rw [← h2]
    exact h1
  · obtain ⟨n, _, hf⟩ := List.mem_filterMap.mp he
    obtain ⟨h1, h2⟩ := keyed hf
    rw [← h2]
    exact h1

theorem lookup_read {p : Modules.Program} {m : ModId} {x : FileId}
    (hk : x ∈ p.recordsOf m ∨ ∃ n ∈ (read p m).interfaces, x = n.interfaceFile) :
    (read p m).program.records.lookup x = hit p x :=
  lookup_hits (a := hit p) (entries_hit p m) fun r hx => by
    rw [records_read]
    rcases hk with hk | ⟨n, hn, rfl⟩
    · exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨x, hk, by simp only [hx, Option.map_some]⟩)
    · exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨n, hn, by simp only [hx, Option.map_some]⟩)

theorem view_read {p : Modules.Program} (hs : SourceFormat p) {m : ModId} {x : FileId}
    (hk : x ∈ p.recordsOf m ∨ ∃ n ∈ (read p m).interfaces, x = n.interfaceFile) :
    (read p m).program.view x = p.view x := by
  simp only [Modules.Program.view, lookup_read hk, hit_eq hs]

/-- A record the restricted program does not list reads as empty. -/
theorem decls_read {p : Modules.Program} (hs : SourceFormat p) {m : ModId} {x : FileId}
    (he : (p.view x).decls = []) : ((read p m).program.view x).decls = [] := by
  unfold Modules.Program.view
  cases h : (read p m).program.records.lookup x with
  | none => rfl
  | some r =>
    have e : hit p x = some r := entries_hit p m (x, r) (lookup_mem h)
    rw [hit_eq hs] at e
    unfold Modules.Program.view at he
    rw [e] at he
    exact he

theorem own_view {p : Modules.Program} (hs : SourceFormat p) {m : ModId} {g : FileId} (hg : g ∈ p.recordsOf m) :
    (ownProgram p m).view g = p.view g := by
  have hall : ∀ e ∈ (ownProgram p m).records, hit p e.1 = some e.2 := by
    intro e he
    rw [own_records] at he
    obtain ⟨f, _, hf⟩ := List.mem_filterMap.mp he
    obtain ⟨h1, h2⟩ := keyed hf
    rw [← h2]
    exact h1
  have look : (ownProgram p m).records.lookup g = hit p g :=
    lookup_hits (a := hit p) hall fun r hx => by
      rw [own_records]
      exact List.mem_filterMap.mpr ⟨g, hg, by simp only [hx, Option.map_some]⟩
  simp only [Modules.Program.view, look, hit_eq hs]

theorem ownSeeds {p : Modules.Program} (hs : SourceFormat p) (m : ModId) :
    bundleSeeds (ownProgram p m) ((ownProgram p m).recordsOf m) = bundleSeeds p (p.recordsOf m) := by
  rw [(ownGraph p m).recordsOfEq m]
  exact (ownGraph p m).bundleSeedsEq fun g hg => own_view hs hg

/-! ## Requests -/

theorem requests_sub (i : ModuleInput) {n : ModId} (hn : n ∈ i.requests) :
    n ≠ i.target ∧ (i.program.isBundleModule i.target = true →
      n ∈ (stdClose i.program (bundleSeeds i.program (i.program.recordsOf i.target))).map
        fun c => (⟨i.program.stdRoot, c⟩ : ModId)) := by
  simp only [requests] at hn
  split at hn
  next =>
    obtain ⟨hsel, hf⟩ := List.mem_filter.mp hn
    simp only [Bool.and_eq_true, bne_iff_ne] at hf
    exact ⟨hf.1, fun _ => hsel⟩
  next hb =>
    obtain ⟨_, hf⟩ := List.mem_filter.mp hn
    exact ⟨bne_iff_ne.mp hf, fun h => absurd h hb⟩

theorem requests_plain (i : ModuleInput) (hb : i.program.isBundleModule i.target = false) {n : ModId}
    (hc : n ∈ closureScope i.program i.target) (hne : n ≠ i.target) : n ∈ i.requests := by
  simp only [requests, hb, Bool.false_eq_true, ↓reduceIte]
  exact List.mem_filter.mpr ⟨hc, bne_iff_ne.mpr hne⟩

theorem requests_bundle (i : ModuleInput) (hb : i.program.isBundleModule i.target = true) {n : ModId}
    (hs : n ∈ (stdClose i.program (bundleSeeds i.program (i.program.recordsOf i.target))).map
        fun c => (⟨i.program.stdRoot, c⟩ : ModId))
    (hc : n ∈ closureScope i.program i.target) (hne : n ≠ i.target) : n ∈ i.requests := by
  simp only [requests, hb, ↓reduceIte]
  refine List.mem_filter.mpr ⟨hs, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne]
  exact ⟨hne, List.contains_iff_mem.mpr hc⟩

theorem req_out {p : Modules.Program} (hs : SourceFormat p) {m n : ModId} (hn : n ∈ (read p m).interfaces) :
    n ≠ m ∧ n ∈ closureScope p m ∧
      (p.isBundleModule m = true → n ∈ stdList p (bundleSeeds p (p.recordsOf m))) := by
  rw [requested] at hn
  obtain ⟨hne, hsel⟩ := requests_sub _ hn
  have r : n ∈ closureScope (ownProgram p m) m := requests_reach _ hn
  rw [ownScope] at r
  refine ⟨hne, r, fun hb => ?_⟩
  have s : n ∈ (stdClose (ownProgram p m) (bundleSeeds (ownProgram p m)
      ((ownProgram p m).recordsOf m))).map fun c => (⟨(ownProgram p m).stdRoot, c⟩ : ModId) :=
    hsel (((ownGraph p m).bundleModuleEq m).trans hb)
  rw [(ownGraph p m).closeEq, (ownGraph p m).std, ownSeeds hs] at s
  exact s

theorem req_plain {p : Modules.Program} {m n : ModId} (hb : p.isBundleModule m = false)
    (hc : n ∈ closureScope p m) (hne : n ≠ m) : n ∈ (read p m).interfaces := by
  rw [requested]
  have hc' : n ∈ closureScope (ownProgram p m) m := by
    rw [ownScope]
    exact hc
  exact requests_plain (ofView m (ownView (withEntries p []) m))
    (((ownGraph p m).bundleModuleEq m).trans hb) hc' hne

theorem req_bundle {p : Modules.Program} (hs : SourceFormat p) {m n : ModId} (hb : p.isBundleModule m = true)
    (hsel : n ∈ stdList p (bundleSeeds p (p.recordsOf m))) (hc : n ∈ closureScope p m) (hne : n ≠ m) :
    n ∈ (read p m).interfaces := by
  rw [requested]
  have hc' : n ∈ closureScope (ownProgram p m) m := by
    rw [ownScope]
    exact hc
  have hs' : n ∈ (stdClose (ownProgram p m) (bundleSeeds (ownProgram p m)
      ((ownProgram p m).recordsOf m))).map fun c => (⟨(ownProgram p m).stdRoot, c⟩ : ModId) := by
    rw [(ownGraph p m).closeEq, (ownGraph p m).std, ownSeeds hs]
    exact hsel
  exact requests_bundle (ofView m (ownView (withEntries p []) m))
    (((ownGraph p m).bundleModuleEq m).trans hb) hs' hc' hne

/-! ## The closure scope

The walk only adds dependencies of reached modules, so it stays in any
list closed under dependencies. Each step either empties the queue or
reaches a new module, and every reached module of a closed list of
registered modules is one of the graphs' rows, so the fuel suffices. -/

section closure
variable (p : Modules.Program)

theorem reach_step (k : Nat) (x : ModId) (xs seen : List ModId) :
    reachLoop p (k + 1) (x :: xs) seen =
      reachLoop p k (xs ++ dedup ((p.deps x).filter (!seen.contains ·)))
        (seen ++ dedup ((p.deps x).filter (!seen.contains ·))) := by
  simp only [reachLoop]

private theorem new_mem {x y : ModId} {seen : List ModId}
    (h : y ∈ dedup ((p.deps x).filter (!seen.contains ·))) : y ∈ p.deps x ∧ y ∉ seen := by
  obtain ⟨hy, hn⟩ := List.mem_filter.mp ((L3.mem_dedup y _).mp h)
  refine ⟨hy, fun hs => ?_⟩
  have hn' : (!seen.contains y) = true := hn
  rw [List.contains_iff_mem.mpr hs] at hn'
  simp at hn'

private theorem new_of {x y : ModId} {seen : List ModId} (hy : y ∈ p.deps x) (hn : y ∉ seen) :
    y ∈ dedup ((p.deps x).filter (!seen.contains ·)) := by
  refine (L3.mem_dedup y _).mpr (List.mem_filter.mpr ⟨hy, ?_⟩)
  show (!seen.contains y) = true
  cases h : seen.contains y
  · rfl
  · exact absurd (List.contains_iff_mem.mp h) hn

theorem reach_seen : ∀ (k : Nat) (xs seen : List ModId), ∀ y ∈ seen, y ∈ reachLoop p k xs seen := by
  intro k
  induction k with
  | zero =>
    intro xs seen y hy
    cases xs <;> exact hy
  | succ k ih =>
    intro xs seen y hy
    cases xs with
    | nil => exact hy
    | cons x xs =>
      rw [reach_step]
      exact ih _ _ y (List.mem_append_left _ hy)

theorem reach_sound (T : List ModId) (closed : ∀ x ∈ T, ∀ y ∈ p.deps x, y ∈ T) :
    ∀ (k : Nat) (xs seen : List ModId), (∀ x ∈ xs, x ∈ T) → (∀ x ∈ seen, x ∈ T) →
      ∀ y ∈ reachLoop p k xs seen, y ∈ T := by
  intro k
  induction k with
  | zero =>
    intro xs seen _ hs y hy
    cases xs <;> exact hs y hy
  | succ k ih =>
    intro xs seen hx hs y hy
    cases xs with
    | nil => exact hs y hy
    | cons x xs =>
      rw [reach_step] at hy
      have hnew : ∀ z ∈ dedup ((p.deps x).filter (!seen.contains ·)), z ∈ T :=
        fun z hz => closed x (hx x List.mem_cons_self) z (new_mem p hz).1
      refine ih _ _ (fun z hz => ?_) (fun z hz => ?_) y hy
      · rcases List.mem_append.mp hz with hz | hz
        · exact hx z (List.mem_cons_of_mem _ hz)
        · exact hnew z hz
      · rcases List.mem_append.mp hz with hz | hz
        · exact hs z hz
        · exact hnew z hz

theorem reach_closed (S : List ModId) (closed : ∀ x ∈ S, ∀ y ∈ p.deps x, y ∈ S) :
    ∀ (k : Nat) (xs seen : List ModId), xs.Nodup → seen.Nodup → (∀ x ∈ xs, x ∈ seen) →
      (∀ x ∈ seen, x ∈ S) → (∀ x ∈ seen, x ∉ xs → ∀ y ∈ p.deps x, y ∈ seen) →
      S.length + xs.length ≤ k + seen.length →
      ∀ x ∈ reachLoop p k xs seen, ∀ y ∈ p.deps x, y ∈ reachLoop p k xs seen := by
  intro k
  induction k with
  | zero =>
    intro xs seen _ ns _ hs done len
    cases xs with
    | nil => exact fun x hx => done x hx (by simp)
    | cons x xs =>
      have := ns.length_le_of_subset hs
      simp only [List.length_cons] at len
      omega
  | succ k ih =>
    intro xs seen nx ns sub hs done len
    cases xs with
    | nil => exact fun x hx => done x hx (by simp)
    | cons x xs =>
      rw [reach_step]
      obtain ⟨_, nx⟩ := List.nodup_cons.mp nx
      have hx : x ∈ seen := sub x List.mem_cons_self
      have fresh : ∀ z ∈ dedup ((p.deps x).filter (!seen.contains ·)), z ∉ seen :=
        fun z hz => (new_mem p hz).2
      apply ih
      · exact List.nodup_append.mpr ⟨nx, dedup_nodup _, fun a ha b hb e =>
          fresh b hb (e ▸ sub a (List.mem_cons_of_mem _ ha))⟩
      · exact List.nodup_append.mpr ⟨ns, dedup_nodup _, fun a ha b hb e => fresh b hb (e ▸ ha)⟩
      · intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact List.mem_append_left _ (sub z (List.mem_cons_of_mem _ hz))
        · exact List.mem_append_right _ hz
      · intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hs z hz
        · exact closed x (hs x hx) z (new_mem p hz).1
      · intro z hz hout y hy
        have zseen : z ∈ seen := by
          rcases List.mem_append.mp hz with hz | hz
          · exact hz
          · exact absurd (List.mem_append_right _ hz) hout
        by_cases e : z = x
        · subst e
          by_cases ys : y ∈ seen
          · exact List.mem_append_left _ ys
          · exact List.mem_append_right _ (new_of p hy ys)
        · have out : z ∉ x :: xs := by
            intro hm
            rcases List.mem_cons.mp hm with hm | hm
            · exact e hm
            · exact hout (List.mem_append_left _ hm)
          exact List.mem_append_left _ (done z zseen out y hy)
      · simp only [List.length_append, List.length_cons] at len ⊢
        omega

/-- The modules every graph registers. -/
def listedModules : List ModId :=
  p.graphs.flatMap fun g => (registeredIn g.2).map fun c => (⟨g.1, c⟩ : ModId)

private theorem listed_length : ∀ (gs : List (DirId × Modules.GraphRecord)) (acc : Nat),
    (gs.flatMap fun g => (registeredIn g.2).map fun c => (⟨g.1, c⟩ : ModId)).length + acc ≤
      (gs.map fun g => g.2.rows.length).foldl (· + ·) acc
  | [], acc => by simp
  | g :: gs, acc => by
    have h := listed_length gs (acc + g.2.rows.length)
    have r : (registeredIn g.2).length ≤ g.2.rows.length := filterMap_length _ _
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.map_cons,
      List.foldl_cons]
    omega

theorem listed_of {x : ModId} (hx : x.path ∈ registeredIn (p.graphAt x.pkg)) : x ∈ listedModules p := by
  unfold Modules.Program.graphAt at hx
  cases h : p.graphs.lookup x.pkg with
  | none =>
    rw [h] at hx
    simp [registeredIn] at hx
  | some g =>
    rw [h] at hx
    exact List.mem_flatMap.mpr ⟨(x.pkg, g), lookup_mem h, List.mem_map.mpr ⟨x.path, hx, rfl⟩⟩

theorem closure_step (m : ModId) : closureScope p m =
    reachLoop p ((p.graphs.map fun g => g.2.rows.length).foldl (· + ·) 0 + 1)
      ([] ++ dedup ((p.deps m).filter (![m].contains ·)))
      ([m] ++ dedup ((p.deps m).filter (![m].contains ·))) :=
  reach_step p ((p.graphs.map fun g => g.2.rows.length).foldl (· + ·) 0 + 1) m [] [m]

theorem deps_reach {m y : ModId} (hy : y ∈ p.deps m) : y ∈ closureScope p m := by
  rw [closure_step]
  apply reach_seen
  by_cases e : y = m
  · exact List.mem_append_left _ (List.mem_singleton.mpr e)
  · exact List.mem_append_right _ (new_of p hy (by simpa using e))

theorem closure_sound (T : List ModId) (closed : ∀ x ∈ T, ∀ y ∈ p.deps x, y ∈ T) {m : ModId}
    (hm : m ∈ T) : ∀ y ∈ closureScope p m, y ∈ T :=
  reach_sound p T closed _ [m] [m]
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact hm)
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact hm)

private theorem closure_of (S : List ModId) (closed : ∀ x ∈ S, ∀ y ∈ p.deps x, y ∈ S) {m : ModId}
    (hm : m ∈ S) (len : S.length ≤ (p.graphs.map fun g => g.2.rows.length).foldl (· + ·) 0) :
    ∀ x ∈ closureScope p m, ∀ y ∈ p.deps x, y ∈ closureScope p m := by
  unfold Modules.closureScope
  apply reach_closed p S closed
  · exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  · exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  · exact fun x hx => hx
  · intro x hx
    rw [List.mem_singleton.mp hx]
    exact hm
  · intro x hx hout
    exact absurd hx hout
  · simp only [List.length_singleton]
    omega

/-- The closure scope of a module of a closed list of registered modules
holds the dependencies of each of its modules. -/
theorem closure_closed (T : List ModId) (closed : ∀ x ∈ T, ∀ y ∈ p.deps x, y ∈ T)
    (listed : ∀ x ∈ T, x ∈ listedModules p) {m : ModId} (hm : m ∈ T) :
    ∀ x ∈ closureScope p m, ∀ y ∈ p.deps x, y ∈ closureScope p m := by
  have inS : ∀ x ∈ T, x ∈ (listedModules p).filter fun x => T.contains x := fun x hx =>
    List.mem_filter.mpr ⟨listed x hx, List.contains_iff_mem.mpr hx⟩
  have ofS : ∀ x ∈ (listedModules p).filter (fun x => T.contains x), x ∈ T := fun x hx =>
    List.contains_iff_mem.mp (List.mem_filter.mp hx).2
  have total := listed_length p.graphs 0
  rw [Nat.add_zero] at total
  exact closure_of p ((listedModules p).filter fun x => T.contains x)
    (fun x hx y hy => inS y (closed x (ofS x hx) y hy)) (inS m hm)
    (Nat.le_trans (filter_length _ _) total)

end closure

/-! ## The bound unit -/

theorem unit_ok {p : Modules.Program} {m : ModId} (hm : m ∈ p.unitModules) :
    ∃ v, boundUnit p = .ok v ∧ p.unitModules = v.modules := by
  unfold Modules.Program.unitModules at hm ⊢
  cases hv : boundUnit p with
  | ok v => exact ⟨v, rfl, rfl⟩
  | reject _ => simp [hv] at hm
  | input _ => simp [hv] at hm

theorem graphUnit {p : Modules.Program} {v : BoundUnit} (hu : boundUnit p = .ok v) {root : DirId}
    (hmain : p.main = .graph root) :
    ∃ w, Modules.graphFormation p root = .ok w ∧ v.modules = ownList p w ++ libraries p root w := by
  unfold Modules.boundUnit at hu
  simp only [hmain] at hu
  obtain ⟨w, hg, hu⟩ := bind_ok hu
  obtain ⟨z, hs, hu⟩ := bind_ok hu
  obtain ⟨recs, _, hu⟩ := bind_ok hu
  change Modules.Formed.ok _ = Modules.Formed.ok v at hu
  cases hu
  exact ⟨w, hg, rfl⟩

theorem bundleUnit {p : Modules.Program} {v : BoundUnit} (hu : boundUnit p = .ok v) {files : List FileId}
    (hmain : p.main = .bundle files) :
    (∃ z, Modules.stdFormation p (stdList p (bundleSeeds p (p.recordsOf ⟨p.ownRoot, []⟩))) = .ok z) ∧
      v.modules = ⟨p.ownRoot, []⟩ :: stdList p (bundleSeeds p (p.recordsOf ⟨p.ownRoot, []⟩)) := by
  unfold Modules.boundUnit at hu
  simp only [hmain] at hu
  obtain ⟨rs, hrs, hu⟩ := bind_ok hu
  obtain ⟨z, hs, hu⟩ := bind_ok hu
  obtain ⟨recs, _, hu⟩ := bind_ok hu
  change Modules.Formed.ok _ = Modules.Formed.ok v at hu
  cases hu
  have bm : p.isBundleModule ⟨p.ownRoot, []⟩ = true := by simp [Modules.Program.isBundleModule, hmain]
  have e : p.recordsOf ⟨p.ownRoot, []⟩ = rs := by
    simp only [Modules.moduleRecords, bm, ↓reduceIte] at hrs
    cases hx : p.recordsOf ⟨p.ownRoot, []⟩ with
    | nil => simp [hx] at hrs
    | cons first rest => simpa only [hx, Modules.Formed.ok.injEq] using hrs
  rw [e]
  exact ⟨⟨z, hs⟩, rfl⟩

theorem std_listed {p : Modules.Program} {seeds : List (List String)} {x : ModId} (hx : x ∈ stdList p seeds) :
    x.pkg = p.stdRoot ∧ x.path ∈ registeredIn (p.graphAt p.stdRoot) := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  exact ⟨rfl, (Modules.Selection.scan_order (p.graphAt p.stdRoot).rows seeds).subset hc⟩

theorem std_plain {p : Modules.Program} {files : List FileId} (hmain : p.main = .bundle files) {x : ModId}
    (hx : x.pkg = p.stdRoot) : p.isBundleModule x = false := by
  simp only [Modules.Program.isBundleModule, hmain]
  apply beq_eq_false_iff_ne.mpr
  intro e
  exact Modules.Selection.bundle_ne_std hmain (hx.symm.trans (congrArg Modules.ModId.pkg e))

theorem std_registered {p : Modules.Program} {files : List FileId} (hmain : p.main = .bundle files) {x : ModId}
    (hx : x.pkg = p.stdRoot) (hl : x.path ∈ registeredIn (p.graphAt p.stdRoot)) :
    p.isRegistered x = true := by
  have ne : (p.stdRoot == p.ownRoot) = false :=
    beq_eq_false_iff_ne.mpr (Modules.Selection.bundle_ne_std hmain)
  simp only [Modules.Program.isRegistered, Modules.Program.registered, hmain, hx, ne, Bool.false_eq_true, ↓reduceIte]
  exact List.contains_iff_mem.mpr hl

theorem graph_registered {p : Modules.Program} {root : DirId} (hmain : p.main = .graph root) {x : ModId}
    (hl : x.path ∈ registeredIn (p.graphAt x.pkg)) : p.isRegistered x = true := by
  simp only [Modules.Program.isRegistered, Modules.Program.registered, hmain]
  exact List.contains_iff_mem.mpr hl

/-- A list of unit modules closed under naming that holds `m`, each
registered by its package's graph and none the bundle's module. -/
structure ClosedScope (p : Modules.Program) (m : ModId) (T : List ModId) : Prop where
  self : m ∈ T
  closed : ∀ x ∈ T, ∀ y ∈ p.deps x, y ∈ T
  unit : ∀ x ∈ T, x ∈ p.unitModules
  listed : ∀ x ∈ T, x.path ∈ registeredIn (p.graphAt x.pkg)
  registered : ∀ x ∈ T, p.isRegistered x = true
  plain : ∀ x ∈ T, p.isBundleModule x = false

theorem scope_of {p : Modules.Program} {m : ModId} (hm : m ∈ p.unitModules) (hb : p.isBundleModule m = false) :
    ∃ T, ClosedScope p m T := by
  obtain ⟨v, hu, hv⟩ := unit_ok hm
  rw [hv] at hm
  cases hmain : p.main with
  | graph root =>
    obtain ⟨w, _, hmods⟩ := graphUnit hu hmain
    have plain : ∀ x : ModId, p.isBundleModule x = false := fun x => by
      simp [Modules.Program.isBundleModule, hmain]
    have listed : ∀ x ∈ v.modules, x.path ∈ registeredIn (p.graphAt x.pkg) := by
      intro x hx
      rw [hmods] at hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨d, _, hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        exact hc
      · unfold libraries at hx
        split at hx
        · cases hx
        · obtain ⟨hp, hl⟩ := std_listed hx
          rw [hp]
          exact hl
    refine ⟨v.modules, hm, fun x hx y hy => ?_, fun x hx => by rw [hv]; exact hx, listed,
      fun x hx => graph_registered hmain (listed x hx), fun x _ => plain x⟩
    exact Modules.Selection.selected hu hx
      (Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr hy)))
      (fun h => by rw [plain x] at h; cases h)
  | bundle files =>
    obtain ⟨⟨z, hs⟩, hmods⟩ := bundleUnit hu hmain
    have hmT : m ∈ stdList p (bundleSeeds p (p.recordsOf ⟨p.ownRoot, []⟩)) := by
      rw [hmods] at hm
      rcases List.mem_cons.mp hm with e | h
      · subst e
        simp [Modules.Program.isBundleModule, hmain] at hb
      · exact h
    refine ⟨_, hmT, fun x hx y hy => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
      fun x hx => ?_⟩
    · exact Modules.Selection.std_dep ⟨z, hs⟩ hx (std_plain hmain (std_listed hx).1) hy
    · rw [hv, hmods]
      exact List.mem_cons_of_mem _ hx
    · obtain ⟨hp, hl⟩ := std_listed hx
      rw [hp]
      exact hl
    · obtain ⟨hp, hl⟩ := std_listed hx
      exact std_registered hmain hp hl
    · exact std_plain hmain (std_listed hx).1

theorem bundle_of {p : Modules.Program} {m : ModId} (hm : m ∈ p.unitModules) (hb : p.isBundleModule m = true) :
    m = ⟨p.ownRoot, []⟩ ∧ (∃ files, p.main = .bundle files) ∧
      (∃ z, Modules.stdFormation p (stdList p (bundleSeeds p (p.recordsOf m))) = .ok z) ∧
      p.unitModules = m :: stdList p (bundleSeeds p (p.recordsOf m)) := by
  obtain ⟨v, hu, hv⟩ := unit_ok hm
  cases hmain : p.main with
  | graph root => simp [Modules.Program.isBundleModule, hmain] at hb
  | bundle files =>
    have e : m = ⟨p.ownRoot, []⟩ := by
      simp only [Modules.Program.isBundleModule, hmain] at hb
      exact beq_iff_eq.mp hb
    subst e
    obtain ⟨hz, hmods⟩ := bundleUnit hu hmain
    exact ⟨rfl, ⟨files, rfl⟩, hz, hv.trans hmods⟩

/-! ## Naming -/

theorem dep_of {p : Modules.Program} {m n : ModId} (h : p.mayName m n = true) (hne : (n == m) = false) :
    n ∈ p.deps m := by
  simp only [Modules.Program.mayName, hne, Bool.false_or, List.contains_iff_mem] at h
  exact h

theorem alias_module {p : Modules.Program} {m n : ModId} {f : FileId} {a : Modules.AliasView}
    {slot : Modules.AliasSlot} (ha : a ∈ (p.view f).aliases)
    (hh : Modules.aliasHome p m a = some (n, slot)) : n ∈ recordModules p m f := by
  unfold Modules.recordModules
  exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨a, ha, by simp only [hh, Option.map_some]⟩)

theorem ref_module {p : Modules.Program} {m n : ModId} {f : FileId} {q : Modules.Path}
    (hq : q ∈ (p.view f).references m)
    (hx : Modules.prefixModule p m f q.root q.comps.dropLast = .module n) : n ∈ recordModules p m f := by
  unfold Modules.recordModules
  exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨q, hq, by simp only [hx]⟩)

private theorem single_none {q : Modules.Path} (hr : q.root ≠ .here) : q.single? = none := by
  unfold Modules.Path.single?
  cases h : q.root with
  | here => exact absurd h hr
  | _ => rfl

/-- A covered qualified use with a module domain writes its path. -/
theorem covered_ref {m : ModId} {f : FileId} {r : RecordView} {u : NameUse}
    (hu : SourceRecord.roleCovered f r u = true) (hr : u.path.root ≠ .here)
    (hq : u.domain.qualifiedDomains u.admits ≠ []) : u.path ∈ r.references m := by
  obtain ⟨dom, rest, he⟩ : ∃ dom rest, u.domain.qualifiedDomains u.admits = dom :: rest := by
    cases h : u.domain.qualifiedDomains u.admits with
    | nil => exact absurd h hq
    | cons dom rest => exact ⟨dom, rest, rfl⟩
  have hc : SourceRecord.covered f r dom u.path = true :=
    List.all_eq_true.mp hu dom (by rw [he]; exact List.mem_cons_self)
  simp only [SourceRecord.covered, single_none hr, Option.isSome_none, Bool.false_or,
    List.any_eq_true] at hc
  obtain ⟨v, hv, test⟩ := hc
  have hk := Resolution.path_eq (Bool.and_eq_true_iff.mp test).2
  unfold Modules.RecordView.references
  exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨v, hv, by simp [hk, Modules.UseKind.path?]⟩)

/-- A module that a bundle record names and may name is a selected
library module. -/
theorem bundle_named {p : Modules.Program} {m n : ModId} {f : FileId} {files : List FileId}
    (hmain : p.main = .bundle files) (he : m = ⟨p.ownRoot, []⟩)
    (hf : f ∈ p.recordsOf m) (hn : n ∈ recordModules p m f)
    (hmay : p.mayName m n = true) (hne : (n == m) = false) :
    n ∈ stdList p (bundleSeeds p (p.recordsOf m)) := by
  have hbm : p.isBundleModule m = true := by
    subst he
    simp [Modules.Program.isBundleModule, hmain]
  have hd := dep_of hmay hne
  simp only [Modules.Program.deps, hbm, ↓reduceIte] at hd
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
  have ne : (p.stdRoot == p.ownRoot) = false :=
    beq_eq_false_iff_ne.mpr (Modules.Selection.bundle_ne_std hmain)
  simp only [Modules.Program.registered, hmain, ne, Bool.false_eq_true, ↓reduceIte] at hc
  have seed : c ∈ bundleSeeds p (p.recordsOf m) := by
    subst he
    exact List.mem_filterMap.mpr ⟨_, List.mem_flatMap.mpr ⟨f, hf, hn⟩, by simp⟩
  exact List.mem_map.mpr
    ⟨c, Modules.Selection.seed_selected (rs := (p.graphAt p.stdRoot).rows) seed hc, rfl⟩

/-! ## Interface records -/

theorem mem_moduleDecls {q : Modules.Program} {n : ModId} {f : FileId} {d : DeclView}
    (h : (f, d) ∈ moduleDecls q n) : f ∈ q.recordsOf n ∧ d ∈ (q.view f).decls := by
  obtain ⟨g, hg, hm⟩ := List.mem_flatMap.mp h
  obtain ⟨d', hd', e⟩ := List.mem_map.mp hm
  cases e
  exact ⟨hg, hd'⟩

/-- The one interface record of a module other than the bundle's. -/
theorem iface_of {q : Modules.Program} {n : ModId} {f : FileId} (hb : q.isBundleModule n = false)
    (hf : f ∈ q.recordsOf n) (hi : isInterface f = true) : f = n.interfaceFile := by
  unfold Modules.Program.recordsOf at hf
  simp only [hb, Bool.false_eq_true, ↓reduceIte] at hf
  rcases List.mem_append.mp hf with hf | hf
  · split at hf
    · exact List.mem_singleton.mp hf
    · cases hf
  · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hf
    have e : s = "module.wfm" := by simpa [Modules.isInterface] using hi
    subst e
    rfl

/-- A listed interface record comes first. -/
theorem recordsOf_head {q : Modules.Program} {n : ModId} (hb : q.isBundleModule n = false)
    (hf : n.interfaceFile ∈ q.recordsOf n) : ∃ rest, q.recordsOf n = n.interfaceFile :: rest := by
  unfold Modules.Program.recordsOf at hf ⊢
  simp only [hb, Bool.false_eq_true, ↓reduceIte] at hf ⊢
  split
  next => exact ⟨_, rfl⟩
  next hc =>
    exfalso
    simp only [hc, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hf
    obtain ⟨s, hs, he⟩ := List.mem_map.mp hf
    have e : s = "module.wfm" := by simpa [Modules.ModId.interfaceFile] using he
    subst e
    exact hc (List.contains_iff_mem.mpr (List.mem_filter.mp (mem_sortBy hs)).1)

theorem iface_decls {q : Modules.Program} {n : ModId} (hb : q.isBundleModule n = false) :
    interfaceDecls q n = (moduleDecls q n).filter fun x => isInterface x.1 := by
  simp only [interfaceDecls, Modules.inventory, List.filter_filter, hb]
  apply List.filter_congr
  intro x _
  obtain ⟨f, d⟩ := x
  cases isInterface f <;> simp

private theorem block {g : FileId} (ds : List DeclView) :
    (ds.map (g, ·)).filter (fun x => isInterface x.1) = if isInterface g then ds.map (g, ·) else [] := by
  induction ds with
  | nil => split <;> rfl
  | cons d ds ih =>
    simp only [List.map_cons, List.filter_cons, ih]
    cases isInterface g <;> simp

theorem iface_declsEq {q p : Modules.Program} (g : SameGraphData q p) {n : ModId} (hb : p.isBundleModule n = false)
    (hv : q.view n.interfaceFile = p.view n.interfaceFile) : interfaceDecls q n = interfaceDecls p n := by
  rw [iface_decls ((g.bundleModuleEq n).trans hb), iface_decls hb]
  unfold moduleDecls
  rw [g.recordsOfEq, filter_flatMap, filter_flatMap]
  apply EntryChange.flatMap_agree
  intro f hf
  simp only [block]
  cases hi : isInterface f
  · rfl
  · simp only [↓reduceIte]
    rw [iface_of hb hf hi, hv]

theorem iface_source {q p : Modules.Program} (g : SameGraphData q p) {n : ModId} (hb : p.isBundleModule n = false)
    (hv : q.view n.interfaceFile = p.view n.interfaceFile) {d : DeclView}
    (hd : (n.interfaceFile, d) ∈ moduleDecls p n) :
    declSource q (.decl n d.name) d = declSource p (.decl n d.name) d := by
  obtain ⟨hf, hin⟩ := mem_moduleDecls hd
  obtain ⟨rest, hr⟩ := recordsOf_head hb hf
  have hany : ((p.view n.interfaceFile).decls.any fun d' => d'.name == d.name && decide (d' = d)) = true :=
    List.any_eq_true.mpr ⟨d, hin, by simp⟩
  simp only [declSource, g.recordsOfEq, hr, List.find?_cons, hv, hany]

theorem scope_sites (pr : Modules.Params) (l3 : L3Params) (q : Modules.Program) (n : ModId) (name : String)
    (accept : Modules.DeclKind → Bool) :
    (L3.inventoryScope pr l3 q n name accept).map (fun s => (s.m, s.f, s.d)) =
      ((Modules.inventory q n).find? fun x => x.2.name == name && accept x.2.kind).map
        fun x => (n, x.1, x.2) := by
  simp only [L3.inventoryScope]
  cases (Modules.inventory q n).find? (fun x => x.2.name == name && accept x.2.kind) with
  | none => rfl
  | some x =>
    cases x
    rfl

/-- An interface function is found in its interface record first. -/
theorem iface_find {q : Modules.Program} {n : ModId} {rest : List FileId}
    (hr : q.recordsOf n = n.interfaceFile :: rest) {d : DeclView}
    (hd : d ∈ (q.view n.interfaceFile).decls) (hk : d.kind = .func) :
    (Modules.inventory q n).find? (fun x => x.2.name == d.name && x.2.kind == .func) =
      ((q.view n.interfaceFile).decls.map (n.interfaceFile, ·)).find?
        (fun x => x.2.name == d.name && x.2.kind == .func) := by
  have hiface : isInterface n.interfaceFile = true := by
    simp [Modules.isInterface, Modules.ModId.interfaceFile]
  have hQ : (d.name == d.name && d.kind == .func) = true := by
    simp only [hk, beq_self_eq_true, Bool.true_and]
    all_goals rfl
  unfold Modules.inventory moduleDecls
  simp only [hr, List.flatMap_cons]
  rw [List.filter_append, List.filter_eq_self.mpr]
  · exact find_prefix _ ⟨(n.interfaceFile, d), List.mem_map.mpr ⟨d, hd, rfl⟩, hQ⟩
  · intro x hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    simp [hiface]

theorem iface_scope (pr : Modules.Params) (l3 : L3Params) {q p : Modules.Program} (g : SameGraphData q p)
    {n : ModId} (hb : p.isBundleModule n = false) (hv : q.view n.interfaceFile = p.view n.interfaceFile)
    {d : DeclView} (hd : (n.interfaceFile, d) ∈ moduleDecls p n) (hk : d.kind = .func) :
    (L3.inventoryScope pr l3 q n d.name (· == .func)).map (fun s => (s.m, s.f, s.d)) =
      (L3.inventoryScope pr l3 p n d.name (· == .func)).map (fun s => (s.m, s.f, s.d)) := by
  obtain ⟨hf, hin⟩ := mem_moduleDecls hd
  obtain ⟨rest, hr⟩ := recordsOf_head hb hf
  have hrq : q.recordsOf n = n.interfaceFile :: rest := (g.recordsOfEq n).trans hr
  have hinq : d ∈ (q.view n.interfaceFile).decls := by
    rw [hv]
    exact hin
  rw [scope_sites, scope_sites, iface_find hrq hinq hk, iface_find hr hin hk, hv]

/-- The decls the restricted program holds for the module's own interface. -/
theorem self_decls {p : Modules.Program} (hs : SourceFormat p) {m : ModId} (hreg : p.isRegistered m = true) :
    ((read p m).program.view m.interfaceFile).decls = (p.view m.interfaceFile).decls := by
  by_cases hin : m.interfaceFile ∈ p.recordsOf m
  · rw [view_read hs (.inl hin)]
  · have h := hs.interfaces m
    have hnot : (p.recordsOf m).contains m.interfaceFile = false := by
      cases hc : (p.recordsOf m).contains m.interfaceFile
      · rfl
      · exact absurd (List.contains_iff_mem.mp hc) hin
    simp only [SourceRecord.interfaceRecorded, hreg, hnot, Bool.not_true, Bool.false_or,
      Bool.or_false, List.isEmpty_iff] at h
    rw [decls_read hs h, h]

/-! ## A qualified use that admits no module domain -/

private theorem domain_eq {a b : Modules.Domain} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

theorem resolved_decl {pr : Modules.Params} {p : Modules.Program} {m : ModId} {f : FileId}
    {md : Modules.Domain} {q : Modules.Path} {t : Modules.Target} (hr : q.root ≠ .here)
    (h : Modules.resolvePath pr p m f md q = some t) : ∃ r d, t = .decl r d ∧ d.kind.domain = md := by
  have a : (q.root == .here) = false := by
    cases he : q.root <;> first | rfl | exact (hr he).elim
  simp only [Modules.resolvePath, a, Bool.false_eq_true, ↓reduceIte] at h
  split at h <;> try contradiction
  rename_i n _
  split at h <;> try contradiction
  cases hl : Modules.lookupIn p m f n (q.comps.getLast?.getD "") md with
  | none => simp [hl] at h
  | some d =>
    simp only [hl, Option.map_some, Option.some.injEq] at h
    subst h
    refine ⟨_, d, rfl, ?_⟩
    unfold Modules.lookupIn at hl
    have hp := List.find?_some hl
    simp only [Bool.and_eq_true] at hp
    exact domain_eq hp.2

private theorem not_admitted {admits : List DeclClass} {c : DeclClass} {uc : UseClass}
    (h : (admits.any fun c => c.useClass == uc) = false) (hc : c.useClass = uc) :
    admits.contains c = false := by
  cases hm : admits.contains c
  · rfl
  · have : (admits.any fun c => c.useClass == uc) = true :=
      List.any_eq_true.mpr ⟨c, List.contains_iff_mem.mp hm, by simp only [hc, beq_self_eq_true]⟩
    rw [h] at this
    cases this

private theorem callable_classes {k : Modules.DeclKind} :
    k.domain = .callable → kindClasses k = [.function] := by
  cases k <;> simp [Modules.DeclKind.domain, kindClasses]

private theorem value_classes {k : Modules.DeclKind} :
    k.domain = .value → kindClasses k = [.namedConst] := by
  cases k <;> simp [Modules.DeclKind.domain, kindClasses]

private theorem filtered {dom : NameDomain} {admits : List DeclClass} {md : Modules.Domain}
    {k : Modules.DeclKind} (hq : dom.qualifiedDomains admits = []) (hmd : md ∈ dom.moduleDomains)
    (hdom : k.domain = md) : (kindClasses k).filter admits.contains = [] := by
  have kept := filter_nil_mem hq hmd
  cases dom with
  | lexical =>
    simp only [NameDomain.moduleDomains, List.mem_cons, List.not_mem_nil, or_false] at hmd
    rcases hmd with rfl | rfl
    · have h : (admits.any fun c => c.useClass == .callable) = false := kept
      rw [callable_classes hdom]
      simp only [List.filter_cons, List.filter_nil, not_admitted h (c := .function) rfl,
        Bool.false_eq_true, ↓reduceIte]
    · have h : (admits.any fun c => c.useClass == .value) = false := kept
      rw [value_classes hdom]
      simp only [List.filter_cons, List.filter_nil, not_admitted h (c := .namedConst) rfl,
        Bool.false_eq_true, ↓reduceIte]
  | nominal =>
    simp only [NameDomain.moduleDomains, List.mem_cons, List.not_mem_nil, or_false] at hmd
    subst hmd
    simp at kept
  | constructor =>
    simp only [NameDomain.moduleDomains, List.mem_cons, List.not_mem_nil, or_false] at hmd
    subst hmd
    simp at kept
  | _ => simp [NameDomain.moduleDomains] at hmd

/-- A qualified use whose role admits no class of a module domain is a
qualified miss in every scope. -/
theorem vacuous (sc : NameScope) (u : NameUse) (hr : u.path.root ≠ .here)
    (hq : u.domain.qualifiedDomains u.admits = []) : lookup sc u = .error .qualified := by
  simp only [lookup, single_none hr]
  rw [flatMap_nil]
  · simp [qualifiedMiss, hq]
  · intro t ht
    obtain ⟨md, hmd, hres⟩ := List.mem_filterMap.mp ht
    obtain ⟨r, d, rfl, hdom⟩ := resolved_decl hr hres
    simp only [targetClasses, filtered hq hmd hdom, List.map_nil]

theorem lookupAgree (pr : Modules.Params) (l3 : L3Params) {q p : Modules.Program} {n : ModId} {f : FileId}
    (d : DeclView) (r : RecordReads q p n f)
    (paths : ∀ u : NameUse, SourceRecord.roleCovered f (p.view f) u = true → u.path.root ≠ .here →
      u.domain.qualifiedDomains u.admits ≠ [] → PathReads q p n f u.path) :
    ∀ u, SourceRecord.roleCovered f (p.view f) u = true →
      lookup (NameScope.of pr l3 q n f d) u = lookup (NameScope.of pr l3 p n f d) u := by
  intro u hu
  by_cases hr : u.path.root = .here
  · exact EntryChange.RecordReads.lookupEq (NameScope.of pr l3 p n f d) r (EntryChange.pathReadsHere hr)
  · by_cases hq : u.domain.qualifiedDomains u.admits = []
    · exact (vacuous _ u hr hq).trans (vacuous _ u hr hq).symm
    · exact EntryChange.RecordReads.lookupEq (NameScope.of pr l3 p n f d) r (paths u hu hr hq)

/-! ## What the restricted program supplies -/

/-- The modules whose interface declarations a retained declaration's
lookups read are requests or the module itself, whose interface the
restricted program reads as the source program does. -/
structure Supply (p : Modules.Program) (m : ModId) : Prop where
  unit : ∀ n ∈ (read p m).interfaces, n ∈ p.unitModules
  plain : ∀ n ∈ (read p m).interfaces, p.isBundleModule n = false
  near : ∀ n ∈ (read p m).interfaces, ∀ x ∈ p.deps n, x = m ∨ x ∈ (read p m).interfaces
  deps : ∀ n ∈ (read p m).interfaces, ∀ x ∈ p.deps n,
    ((read p m).program.view x.interfaceFile).decls = (p.view x.interfaceFile).decls
  aliases : ∀ f ∈ p.recordsOf m, ∀ a ∈ (p.view f).aliases, ∀ n slot,
    Modules.aliasHome p m a = some (n, slot) → p.mayName m n = true → (n == m) = false →
    n ∈ (read p m).interfaces
  paths : ∀ f ∈ p.recordsOf m, ∀ u : NameUse, SourceRecord.roleCovered f (p.view f) u = true →
    u.path.root ≠ .here → u.domain.qualifiedDomains u.admits ≠ [] →
    ∀ n, Modules.prefixModule p m f u.path.root u.path.comps.dropLast = .module n →
    p.mayName m n = true → (n == m) = false → n ∈ (read p m).interfaces

/-- A dependency of a request of a module program is the module itself or
a request. -/
theorem plain_near {p : Modules.Program} (hs : SourceFormat p) {m : ModId} {T : List ModId}
    (sc : ClosedScope p m T) (hb : p.isBundleModule m = false) {n x : ModId}
    (hn : n ∈ (read p m).interfaces) (hx : x ∈ p.deps n) : x = m ∨ x ∈ (read p m).interfaces := by
  have hxc : x ∈ closureScope p m :=
    closure_closed p T sc.closed (fun y hy => listed_of p (sc.listed y hy)) sc.self n (req_out hs hn).2.1 x hx
  by_cases e : x = m
  · exact .inl e
  · exact .inr (req_plain hb hxc e)

theorem plain_reads {p : Modules.Program} (hs : SourceFormat p) {m : ModId} {T : List ModId}
    (sc : ClosedScope p m T) (hb : p.isBundleModule m = false) {n x : ModId}
    (hn : n ∈ (read p m).interfaces) (hx : x ∈ p.deps n) :
    ((read p m).program.view x.interfaceFile).decls = (p.view x.interfaceFile).decls := by
  rcases plain_near hs sc hb hn hx with e | h
  · subst e
    exact self_decls hs (sc.registered _ sc.self)
  · rw [view_read hs (.inr ⟨x, h, rfl⟩)]

/-- A dependency of a request of a bundle is a request. -/
theorem bundle_req {p : Modules.Program} (hs : SourceFormat p) {m : ModId} {files : List FileId}
    (hmain : p.main = .bundle files) (he : m = ⟨p.ownRoot, []⟩)
    (hz : ∃ z, Modules.stdFormation p (stdList p (bundleSeeds p (p.recordsOf m))) = .ok z)
    {n x : ModId} (hn : n ∈ (read p m).interfaces) (hx : x ∈ p.deps n) : x ∈ (read p m).interfaces := by
  have hbm : p.isBundleModule m = true := by
    subst he
    simp [Modules.Program.isBundleModule, hmain]
  have hnS := (req_out hs hn).2.2 hbm
  have hxS := Modules.Selection.std_dep hz hnS (std_plain hmain (std_listed hnS).1) hx
  obtain ⟨hpx, hlx⟩ := std_listed hxS
  have hne : x ≠ m := fun e => Modules.Selection.bundle_ne_std hmain
    (hpx.symm.trans ((congrArg Modules.ModId.pkg e).trans (congrArg Modules.ModId.pkg he)))
  have hdm : x ∈ p.deps m := by
    have ne : (p.stdRoot == p.ownRoot) = false :=
      beq_eq_false_iff_ne.mpr (Modules.Selection.bundle_ne_std hmain)
    simp only [Modules.Program.deps, hbm, ↓reduceIte, Modules.Program.registered, hmain, ne, Bool.false_eq_true]
    exact List.mem_map.mpr ⟨x.path, hlx,
      (congrArg (fun d => (⟨d, x.path⟩ : ModId)) hpx).symm⟩
  exact req_bundle hs hbm hxS (deps_reach p hdm) hne

theorem supply {p : Modules.Program} (hs : SourceFormat p) {m : ModId} (hm : m ∈ p.unitModules) : Supply p m := by
  cases hb : p.isBundleModule m
  · obtain ⟨T, sc⟩ := scope_of hm hb
    have sound : ∀ n ∈ (read p m).interfaces, n ∈ T := fun n hn =>
      closure_sound p T sc.closed sc.self n (req_out hs hn).2.1
    have named : ∀ n, p.mayName m n = true → (n == m) = false → n ∈ (read p m).interfaces :=
      fun n hmay hne => req_plain hb (deps_reach p (dep_of hmay hne)) (beq_eq_false_iff_ne.mp hne)
    exact ⟨fun n hn => sc.unit n (sound n hn), fun n hn => sc.plain n (sound n hn),
      fun n hn x hx => plain_near hs sc hb hn hx,
      fun n hn x hx => plain_reads hs sc hb hn hx,
      fun _ _ _ _ n _ _ hmay hne => named n hmay hne,
      fun _ _ _ _ _ _ n _ hmay hne => named n hmay hne⟩
  · obtain ⟨he, ⟨files, hmain⟩, hz, hunit⟩ := bundle_of hm hb
    refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn x hx => .inr (bundle_req hs hmain he hz hn hx),
      fun n hn x hx => by rw [view_read hs (.inr ⟨x, bundle_req hs hmain he hz hn hx, rfl⟩)], ?_, ?_⟩
    · rw [hunit]
      exact List.mem_cons_of_mem _ ((req_out hs hn).2.2 hb)
    · exact std_plain hmain (std_listed ((req_out hs hn).2.2 hb)).1
    · intro f hf a ha n slot hh hmay hne
      exact req_bundle hs hb (bundle_named hmain he hf (alias_module ha hh) hmay hne)
        (deps_reach p (dep_of hmay hne)) (beq_eq_false_iff_ne.mp hne)
    · intro f hf u hu hr hq n hx hmay hne
      exact req_bundle hs hb (bundle_named hmain he hf (ref_module (covered_ref hu hr hq) hx) hmay hne)
        (deps_reach p (dep_of hmay hne)) (beq_eq_false_iff_ne.mp hne)

/-! ## Where a lookup of a listed path finds a declaration -/

/-- A covered lookup that succeeds is of a path written alone or of one the
record lists. -/
theorem covered_listed {m : ModId} {sc : NameScope} {f : FileId} {r : RecordView} {u : NameUse} {b : Found}
    (hcov : SourceRecord.roleCovered f r u = true) (hl : lookup sc u = .ok b) :
    u.path.root = .here ∨ u.path ∈ r.references m := by
  by_cases hroot : u.path.root = .here
  · exact .inl hroot
  · refine .inr (covered_ref hcov hroot fun hnil => ?_)
    rw [vacuous _ u hroot hnil] at hl
    cases hl

/-- In a record of the bundle's own module, a lookup of a path that is written
alone or that the record lists finds a declaration of the bound unit: the
record's alias or written path names its module. -/
theorem bundle_found_ref {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}
    {v : BoundUnit} (hu : boundUnit p = .ok v) (hm : m ∈ v.modules) {f : FileId}
    (hf : f ∈ p.recordsOf m) {d : DeclView} {u : NameUse}
    (hq : u.path.root = .here ∨ u.path ∈ (p.view f).references m) {k : ModId} {name : String}
    {d' : DeclView} {c : DeclClass}
    (hl : lookup (NameScope.of pr l3 p m f d) u = .ok (.target (.decl (.decl k name) d') c)) :
    k ∈ v.modules := by
  have hr := lookupExtendsResolve (NameScope.of pr l3 p m f d) u _ _ hl
  split at hr
  · obtain ⟨md, _, hp⟩ := hr
    exact Modules.path_selected hu hm hf hq hp
  · rcases hr with ⟨md, _, hn⟩ | ⟨_, e⟩
    · exact Modules.name_selected hu hm hf hn
    · cases e

/-- A lookup of such a path in a retained scope finds a declaration of the
module or of a request, in whatever role it is made. Its module is the scope's
module or one the scope's module may name, so the closure facts above place
it. -/
theorem found_reached_ref {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program}
    (hs : SourceFormat p) {m : ModId} (hm : m ∈ p.unitModules) (sp : Supply p m)
    {n : ModId} {f : FileId} {d : DeclView} (hret : retained p m n f d) {u : NameUse}
    (hq : u.path.root = .here ∨ u.path ∈ (p.view f).references n) {k : ModId} {name : String}
    {d' : DeclView} {c : DeclClass}
    (hl : lookup (NameScope.of pr l3 p n f d) u = .ok (.target (.decl (.decl k name) d') c)) :
    k = m ∨ k ∈ (read p m).interfaces := by
  have hmay : p.mayName n k = true := WrittenCycles.lookup_decl lookupExtendsResolve hl
  by_cases hk : k = n
  · rcases hret with ⟨he, _⟩ | ⟨hn, _⟩
    · exact .inl (hk.trans he)
    · exact .inr (hk ▸ hn)
  · have hd : k ∈ p.deps n := dep_of hmay (beq_eq_false_iff_ne.mpr hk)
    rcases hret with ⟨he, hfd⟩ | ⟨hn, _⟩
    · rw [he] at hd hk hl hq
      right
      cases hb : p.isBundleModule m
      · exact req_plain hb (deps_reach p hd) hk
      · obtain ⟨v, hu, hv⟩ := unit_ok hm
        obtain ⟨_, _, _, hunit⟩ := bundle_of hm hb
        have hkv : k ∈ v.modules :=
          bundle_found_ref hu (by rw [← hv]; exact hm) (mem_moduleDecls hfd).1 hq hl
        rw [← hv, hunit] at hkv
        exact req_bundle hs hb ((List.mem_cons.mp hkv).resolve_left hk) (deps_reach p hd) hk
    · exact sp.near n hn k hd

/-- A covered lookup in a retained scope finds a declaration of the module
or of a request. -/
theorem found_reached {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program}
    (hs : SourceFormat p) {m : ModId} (hm : m ∈ p.unitModules) (sp : Supply p m) :
    ∀ n f d, retained p m n f d → ∀ u, SourceRecord.roleCovered f (p.view f) u = true →
      ∀ k name d' c, lookup (NameScope.of pr l3 p n f d) u = .ok (.target (.decl (.decl k name) d') c) →
      k = m ∨ k ∈ (read p m).interfaces :=
  fun _ _ _ hret _ hcov _ _ _ _ hl => found_reached_ref hs hm sp hret (covered_listed hcov hl) hl

/-! ## The declarations a retained scope finds -/

theorem interface_decl {q : Modules.Program} {n : ModId} {f : FileId} {d : DeclView}
    (h : (f, d) ∈ interfaceDecls q n) : (f, d) ∈ moduleDecls q n := by
  unfold interfaceDecls at h
  have inv := (List.mem_filter.mp h).1
  unfold Modules.inventory at inv
  exact (List.mem_filter.mp inv).1

theorem retained_decl {p : Modules.Program} {m n : ModId} {f : FileId} {d : DeclView}
    (h : retained p m n f d) : (f, d) ∈ moduleDecls p n := by
  rcases h with ⟨e, own⟩ | ⟨_, hf⟩
  · rw [e]
    exact own
  · exact interface_decl hf

/-- A retained declaration's record reads the same at module level in both
programs: its own module's records, or a request's interface record, and
the interface declarations of the modules it may name. -/
theorem retained_path_reads {p : Modules.Program} (hs : SourceFormat p) {m : ModId} (sp : Supply p m)
    {n : ModId} {f : FileId} {d : DeclView} (hret : retained p m n f d) :
    RecordReads (read p m).program p n f := by
  have g := readData p m
  have ownV : ∀ f ∈ p.recordsOf m, (read p m).program.view f = p.view f :=
    fun f hf => view_read hs (.inl hf)
  rcases hret with ⟨he, hd⟩ | ⟨hn, hd⟩
  · rw [he]
    have hf := (mem_moduleDecls hd).1
    exact ⟨g, ⟨ownV f hf, fun _ x hx => ownV x hx⟩, fun a ha n' slot hh hmay hne =>
      congrArg Modules.RecordView.decls
        (view_read hs (.inr ⟨n', sp.aliases f hf a ha n' slot hh hmay hne, rfl⟩))⟩
  · have hbn := sp.plain n hn
    rw [iface_decls hbn] at hd
    have hi : isInterface f = true := (List.mem_filter.mp hd).2
    have hfe : f = n.interfaceFile := iface_of hbn (mem_moduleDecls (List.mem_filter.mp hd).1).1 hi
    subst hfe
    exact ⟨g, ⟨view_read hs (.inr ⟨n, hn, rfl⟩), fun h => absurd h (by simp [hi, hbn])⟩,
      fun _ _ x _ _ hmay hne => sp.deps n hn x (dep_of hmay hne)⟩

/-- The declaration a lookup finds is `Located` from the scope's record. -/
theorem found_located {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {n : ModId}
    {f : FileId} {d : DeclView} {u : NameUse} {r : Modules.DeclRef} {a : DeclView} {c : DeclClass}
    (h : lookup (NameScope.of pr l3 p n f d) u = .ok (.target (.decl r a) c)) :
    Resolution.Located p n f r a := by
  have hr := lookupExtendsResolve (NameScope.of pr l3 p n f d) u _ _ h
  split at hr
  · obtain ⟨_, _, hp⟩ := hr
    exact Resolution.path_located hp
  · rcases hr with ⟨_, _, hn⟩ | ⟨_, e⟩
    · exact Resolution.name_located hn
    · cases e

/-- A declaration of the module itself has the same source in both
programs, and that source keeps it. -/
theorem own_kept {p : Modules.Program} (hs : SourceFormat p) {m : ModId} (d : DeclView) :
    declSource (read p m).program (.decl m d.name) d = declSource p (.decl m d.name) d ∧
      ∀ n' f', declSource p (.decl m d.name) d = some (n', f') → retained p m n' f' d := by
  refine ⟨(readData p m).declSourceEq (fun f hf => view_read hs (.inl hf)) d.name d,
    fun n' f' src => ?_⟩
  unfold declSource at src
  obtain ⟨g, hg, eq⟩ := Option.map_eq_some_iff.mp src
  have eq' : (m, g) = (n', f') := eq
  rw [← (Prod.mk.inj eq').1, ← (Prod.mk.inj eq').2]
  have found := List.find?_some hg
  have hp : ((p.view g).decls.any fun x => x.name == d.name && decide (x = d)) = true := found
  obtain ⟨d', hd', same⟩ := List.any_eq_true.mp hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at same
  have hd : d ∈ (p.view g).decls := same.2 ▸ hd'
  exact .inl ⟨rfl, List.mem_flatMap.mpr ⟨g, List.mem_of_find?_eq_some hg, List.mem_map.mpr ⟨d, hd, rfl⟩⟩⟩

/-- A declaration of a request's interface record has the same source in
both programs, that record, which keeps it. -/
theorem iface_kept {p : Modules.Program} (hs : SourceFormat p) {m k : ModId} (sp : Supply p m)
    (hk : k ∈ (read p m).interfaces) (hfile : k.interfaceFile ∈ p.recordsOf k) {d : DeclView}
    (hd : d ∈ (p.view k.interfaceFile).decls) :
    declSource (read p m).program (.decl k d.name) d = declSource p (.decl k d.name) d ∧
      ∀ n' f', declSource p (.decl k d.name) d = some (n', f') → retained p m n' f' d := by
  have hb := sp.plain k hk
  have hmd : (k.interfaceFile, d) ∈ moduleDecls p k :=
    List.mem_flatMap.mpr ⟨_, hfile, List.mem_map.mpr ⟨d, hd, rfl⟩⟩
  refine ⟨iface_source (readData p m) hb (view_read hs (.inr ⟨k, hk, rfl⟩)) hmd, fun n' f' src => ?_⟩
  obtain ⟨rest, hr⟩ := recordsOf_head hb hfile
  have hany : ((p.view k.interfaceFile).decls.any fun d' => d'.name == d.name && decide (d' = d)) = true :=
    List.any_eq_true.mpr ⟨d, hd, by simp⟩
  simp only [declSource, hr, List.find?_cons, hany] at src
  have e : (k, k.interfaceFile) = (n', f') := Option.some.inj src
  rw [← (Prod.mk.inj e).1, ← (Prod.mk.inj e).2]
  refine .inr ⟨hk, ?_⟩
  rw [iface_decls hb]
  exact List.mem_filter.mpr ⟨hmd, by simp [Modules.isInterface, Modules.ModId.interfaceFile]⟩

/-- A declaration a retained scope's reference names, in the module itself
or in a request, has the same source in both programs, and that source
keeps it. -/
theorem located_kept {p : Modules.Program} (hs : SourceFormat p) {m : ModId} (sp : Supply p m)
    {n : ModId} {f : FileId} {d : DeclView} (hret : retained p m n f d) {r : Modules.DeclRef}
    {a : DeclView} (loc : Resolution.Located p n f r a)
    (reach : ∀ k name, r = .decl k name → k = m ∨ k ∈ (read p m).interfaces) :
    declSource (read p m).program r a = declSource p r a ∧
      ∀ n' f', declSource p r a = some (n', f') → retained p m n' f' a := by
  obtain ⟨k, rfl, loc⟩ := loc
  rcases loc with ⟨hkn, seen⟩ | ⟨reg, _, _, mem⟩
  · rw [hkn]
    rcases hret with ⟨he, _⟩ | ⟨hn, hd⟩
    · rw [he]
      exact own_kept hs a
    · have hb := sp.plain n hn
      rw [iface_decls hb] at hd
      have hi : isInterface f = true := (List.mem_filter.mp hd).2
      have hf := (mem_moduleDecls (List.mem_filter.mp hd).1).1
      have hfe : f = n.interfaceFile := iface_of hb hf hi
      subst hfe
      have hvis : a ∈ (p.view n.interfaceFile).decls := by
        simpa [Modules.visibleDecls, hi, hb] using seen
      exact iface_kept hs sp hn hf hvis
  · have hfile : k.interfaceFile ∈ p.recordsOf k := by
      have file := hs.interfaces k
      have nonempty : (p.view k.interfaceFile).decls.isEmpty = false := by
        cases e : (p.view k.interfaceFile).decls with
        | nil => rw [e] at mem; contradiction
        | cons => rfl
      simpa [SourceRecord.interfaceRecorded, reg, nonempty] using file
    rcases reach k a.name rfl with e | hk
    · rw [e]
      exact own_kept hs a
    · exact iface_kept hs sp hk hfile mem

/-- A covered lookup in a retained scope finds a declaration whose source
both programs agree on and which is itself retained. -/
theorem found_kept {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program}
    (hs : SourceFormat p) {m : ModId} (hm : m ∈ p.unitModules) (sp : Supply p m) :
    ∀ n f d, retained p m n f d → ∀ u, SourceRecord.roleCovered f (p.view f) u = true →
      ∀ r d' cls, lookup (NameScope.of pr l3 p n f d) u = .ok (.target (.decl r d') cls) →
      declSource (read p m).program r d' = declSource p r d' ∧
        ∀ n' f', declSource p r d' = some (n', f') → retained p m n' f' d' := by
  intro n f d hret u hcov r d' cls hl
  exact located_kept hs sp hret (found_located hl) fun k name e => by
    subst e
    exact found_reached hs hm sp n f d hret u hcov k name d' cls hl

/-- A path a retained declaration's record lists, or one written alone,
names a declaration of the module or of a request, as a covered lookup
does. -/
theorem path_reached {pr : Modules.Params} {p : Modules.Program}
    (hs : SourceFormat p) {m : ModId} (hm : m ∈ p.unitModules) (sp : Supply p m)
    {n : ModId} {f : FileId} {d : DeclView} (hret : retained p m n f d) {md : Modules.Domain}
    {q : Modules.Path} (hq : q.root = .here ∨ q ∈ (p.view f).references n) {k : ModId} {name : String}
    {a : DeclView} (hp : Modules.resolvePath pr p n f md q = some (.decl (.decl k name) a)) :
    k = m ∨ k ∈ (read p m).interfaces := by
  obtain ⟨k', e, loc⟩ := Resolution.path_located hp
  cases e
  rcases loc with ⟨hkn, _⟩ | ⟨_, hmay, hk, _⟩
  · rw [hkn]
    rcases hret with ⟨he, _⟩ | ⟨hn, _⟩
    · exact .inl he
    · exact .inr hn
  · have hd := dep_of hmay (beq_eq_false_iff_ne.mpr hk)
    rcases hret with ⟨he, hfd⟩ | ⟨hn, _⟩
    · rw [he] at hd hk hp hq
      right
      cases hb : p.isBundleModule m
      · exact req_plain hb (deps_reach p hd) hk
      · obtain ⟨v, hu, hv⟩ := unit_ok hm
        obtain ⟨_, _, _, hunit⟩ := bundle_of hm hb
        have hkv := Modules.path_selected hu (by rw [← hv]; exact hm) (mem_moduleDecls hfd).1 hq hp
        rw [← hv, hunit] at hkv
        exact req_bundle hs hb ((List.mem_cons.mp hkv).resolve_left hk) (deps_reach p hd) hk
    · exact sp.near n hn _ hd

/-- A group use admits the module domain of type names. -/
theorem group_qualified (q : Modules.Path) (pt : Point) (s : Modules.Site) :
    (groupUse q pt s).domain.qualifiedDomains (groupUse q pt s).admits ≠ [] := by
  simp [groupUse, NameDomain.qualifiedDomains, NameDomain.moduleDomains]

/-- A declaration's group path is covered in its record. -/
theorem group_path_covered {p : Modules.Program} (hs : SourceFormat p) {f : FileId} {d : DeclView}
    (hd : d ∈ (p.view f).decls) {g : Modules.Generic} (hg : g ∈ d.header.generics)
    {path : Modules.Path} (hgr : g.group = some path) :
    SourceRecord.roleCovered f (p.view f) (groupUse path none default) = true := by
  have hp := hs.paths f d hd
  unfold SourceRecord.paths at hp
  simp only [Bool.and_eq_true] at hp
  have each := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hp.1.1.1.1.1.2 g hg)).1
  rw [hgr] at each
  exact each

/-- What a retained declaration's covered group path reads beyond its
record is the same in both programs. -/
theorem group_reads {p : Modules.Program} (hs : SourceFormat p) {m : ModId} (sp : Supply p m)
    {n : ModId} {f : FileId} {d : DeclView} (hret : retained p m n f d) {path : Modules.Path}
    (cov : SourceRecord.roleCovered f (p.view f) (groupUse path none default) = true) :
    PathReads (read p m).program p n f path := by
  by_cases hr : path.root = .here
  · exact EntryChange.pathReadsHere hr
  rcases hret with ⟨he, hd⟩ | ⟨hn, _⟩
  · rw [he]
    intro n' hx hmay hne
    exact congrArg Modules.RecordView.decls (view_read hs (.inr ⟨n',
      sp.paths f (mem_moduleDecls hd).1 _ cov hr (group_qualified path none default) n' hx hmay hne, rfl⟩))
  · intro x _ hmay hne
    exact sp.deps n hn x (dep_of hmay hne)

/-- A retained declaration's group path resolves alike in both programs,
to a declaration whose source they agree on and which is itself retained. -/
theorem group_kept {pr : Modules.Params} {p : Modules.Program}
    (hs : SourceFormat p) {m : ModId} (hm : m ∈ p.unitModules) (sp : Supply p m) :
    ∀ n f d, retained p m n f d → ∀ g ∈ d.header.generics, ∀ path, g.group = some path →
      Modules.resolvePath pr (read p m).program n f .typeName path =
        Modules.resolvePath pr p n f .typeName path ∧
      ∀ r i, Modules.resolvePath pr p n f .typeName path = some (.decl r i) →
        declSource (read p m).program r i = declSource p r i ∧
        ∀ n' f', declSource p r i = some (n', f') → retained p m n' f' i := by
  intro n f d hret g hg path hgr
  have cov := group_path_covered hs (mem_moduleDecls (retained_decl hret)).2 hg hgr
  refine ⟨(retained_path_reads hs sp hret).resolvePathEq (group_reads hs sp hret cov) pr .typeName,
    fun r i hp => located_kept hs sp hret (Resolution.path_located hp) fun k name e => ?_⟩
  subst e
  have hq : path.root = .here ∨ path ∈ (p.view f).references n := by
    by_cases hr : path.root = .here
    · exact .inl hr
    · exact .inr (covered_ref cov hr (group_qualified path none default))
  exact path_reached hs hm sp hret hq hp

/-! ## The lookups -/

theorem lookups_of {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program}
    (hs : SourceFormat p) {m : ModId} (hm : m ∈ p.unitModules) : Lookups pr l3 p m := by
  have sp := supply hs hm
  have g := readData p m
  have ownV : ∀ f ∈ p.recordsOf m, (read p m).program.view f = p.view f :=
    fun f hf => view_read hs (.inl hf)
  have foreign : ∀ n ∈ (read p m).interfaces,
      (read p m).program.view n.interfaceFile = p.view n.interfaceFile :=
    fun n hn => view_read hs (.inr ⟨n, hn, rfl⟩)
  refine ⟨fun n hn => ⟨(req_out hs hn).2.1, sp.unit n hn⟩, fun f hf => ?_, fun n hn => ⟨?_, ?_⟩,
    g.moduleDeclsEq ownV, ?_, ?_, found_reached hs hm sp, found_kept hs hm sp, group_kept hs hm sp⟩
  · rw [lookup_read (.inl hf), hit_eq hs]
  · rw [lookup_read (.inr ⟨n, hn, rfl⟩), hit_eq hs]
  · exact iface_declsEq g (sp.plain n hn) (foreign n hn)
  · simp only [type6Inventory, g.inventoryEq ownV, g.moduleDeclsEq ownV]
  · intro n f d hret
    rcases hret with ⟨he, hd⟩ | ⟨hn, hd⟩
    · rw [he]
      have hf := (mem_moduleDecls hd).1
      have r := retained_path_reads hs sp (n := m) (f := f) (d := d) (.inl ⟨rfl, hd⟩)
      refine ⟨g.mayNameEq m, fun a ha => r.aliasTargetEq ha, g.declSourceEq ownV d.name d,
        fun _ => ?_, lookupAgree pr l3 d r fun u hu hr hq n' hx hmay hne =>
          congrArg Modules.RecordView.decls (foreign n' (sp.paths f hf u hu hr hq n' hx hmay hne))⟩
      rw [scope_sites, scope_sites, g.inventoryEq ownV]
    · have hbn := sp.plain n hn
      have hmd : (f, d) ∈ moduleDecls p n := by
        rw [iface_decls hbn] at hd
        exact (List.mem_filter.mp hd).1
      have hi : isInterface f = true := by
        rw [iface_decls hbn] at hd
        exact (List.mem_filter.mp hd).2
      have hfe : f = n.interfaceFile := iface_of hbn (mem_moduleDecls hmd).1 hi
      subst hfe
      have r := retained_path_reads hs sp (n := n) (f := n.interfaceFile) (d := d) (.inr ⟨hn, hd⟩)
      exact ⟨g.mayNameEq n, fun a ha => r.aliasTargetEq ha, iface_source g hbn (foreign n hn) hmd,
        fun hk => iface_scope pr l3 g hbn (foreign n hn) hmd hk,
        lookupAgree pr l3 d r fun _ _ _ _ x _ hmay hne => sp.deps n hn x (dep_of hmay hne)⟩

theorem lookups {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {u : BoundUnit}
    (hc : Checked pr l3 p u) {m : ModId} (hm : m ∈ p.unitModules) : Lookups pr l3 p m :=
  lookups_of hc.source hm

end Kernel.L3.ModuleInput

namespace Kernel

theorem moduleLookupSources : ModuleLookupSources :=
  fun _ _ _ _ hc _ hm => L3.ModuleInput.lookups hc hm

end Kernel

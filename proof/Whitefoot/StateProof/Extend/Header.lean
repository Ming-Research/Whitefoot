import Whitefoot.StateProof.Bounds.Lin
import Whitefoot.StateProof.Extend.ValuesFor
import Whitefoot.StateProof.Extend.Writes

/-!
# A loop's header only adds and keeps the state well formed: `HeaderExtends` (piece 3c, #1710)

A header is computed through three states [STATE-5]: `headerSummaries` gives
each root the loop writes a version and each reference the loop rebinds a
summary, `headerValues` adds the counted binder with its endpoint facts, and
`header` adds the invariants. Each adds nodes and facts to the one before
and stays well formed.

`HeaderOk` is what the proof reads of `HeaderInfo.formedIn`, and only
`headerOk_of` unfolds that check. `Made st V S T` says that `T` is well
formed and `st` with more nodes, each a version named in `V` or a value named
in `S`; the folds of `headerBases` and `headerSummaries` keep it. The names a
header gives are distinct and new to the state it enters, so a summary's
value and the binder's are new where they are added. The endpoints are read
in between with no request, which leaves the binder's names free
(`valuesFor_empty`).
-/

namespace Kernel
namespace StateProof
namespace Extend

open Growing ValueActs

variable {σ : StateSetting}

/-! ## What the formation check gives -/

/-- The names of the versions a header makes. -/
def versionNames (h : HeaderInfo) : List String :=
  (h.overlayRoots ++ h.summaries.map (·.1)).map fun r => h.name ++ " " ++ r

/-- The names of the inputs a header's summaries choose by. -/
def captureNames (h : HeaderInfo) (st : State σ) : List String :=
  h.summaries.flatMap fun (r, ts) => h.summaryInputNames st r ts

/-- The names of a header's opaque inputs: its indices and its captures. -/
def inputNames (h : HeaderInfo) (st : State σ) : List String := h.indices ++ captureNames h st

def summaryNames (h : HeaderInfo) : List String := h.summaries.map fun p => h.summaryName p.1

def binderNames (h : HeaderInfo) : List String := h.counted.toList.flatMap fun b => [b.value, b.ver]

/-- What the proof reads of `HeaderInfo.formedIn`. -/
structure HeaderOk (h : HeaderInfo) (st : State σ) : Prop where
  nodup : (versionNames h ++ h.indices ++ captureNames h st ++ summaryNames h ++ binderNames h).Nodup
  fresh : ∀ x ∈ versionNames h ++ h.indices ++ captureNames h st ++ summaryNames h ++ binderNames h,
    st.fresh x = true
  binder : ∀ b, h.counted = some b → ∀ e ∈ st.known, e.1 ≠ b.root
  operands : ∀ r ts, (r, ts) ∈ h.summaries → ∀ g ∈ st.summaryGroups ts, ∀ u ∈ g, ∀ y ∈ u.operands,
    st.isVal y = true
  targets : ∀ r ts, (r, ts) ∈ h.summaries → ∀ t ∈ h.targets st (headerBases st h) r ts,
    (headerBases st h).isVer t.ver = true ∧
      (∀ i ∈ t.path.subscripts, (headerBases st h).isVal ((headerBases st h).canon i) = true) ∧
      ∀ y ∈ t.capture.operands, (headerBases st h).isVal y = true

theorem headerOk_of {st : State σ} {h : HeaderInfo} {nexts : List (State σ)} (hf : h.formedIn st nexts = true) :
    HeaderOk h st := by
  unfold HeaderInfo.formedIn at hf
  simp only [Bool.and_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, _⟩, _⟩, _⟩, _⟩, c8⟩, c9⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hf
  refine ⟨noRepeat_iff.1 c1, fun x hx => List.all_eq_true.1 c2 x hx, fun b hb e he => ?_,
    fun r ts hp g hg u hu y hy => ?_, fun r ts hp t ht => ?_⟩
  · rw [hb] at c3
    have c3' : st.known.all (fun e => e.1 != b.root) = true := c3
    exact bne_iff_ne.1 (List.all_eq_true.1 c3' e he)
  · have h1 := List.all_eq_true.1 c8 (r, ts) hp
    simp only [Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.1 h1.2 g hg
    simp only [Bool.and_eq_true] at h2
    have h3 := List.all_eq_true.1 h2.2 u hu
    simp only [Bool.and_eq_true] at h3
    exact List.all_eq_true.1 h3.1.2 y hy
  · have h1 := List.all_eq_true.1 c9 (r, ts) hp
    have h2 := List.all_eq_true.1 h1 t ht
    simp only [Bool.and_eq_true] at h2
    have h3 := h2.1.1.2
    unfold State.capturePath at h3
    rw [Bool.and_eq_true] at h3
    exact ⟨h2.1.1.1.2, fun i hi => List.all_eq_true.1 h3.2 i hi, fun y hy => List.all_eq_true.1 h2.1.2 y hy⟩

/-- Names of different kinds a header gives are different. -/
structure NamesApart (h : HeaderInfo) (st : State σ) : Prop where
  version : ∀ x ∈ versionNames h, x ∉ inputNames h st
  summary : ∀ x ∈ summaryNames h, x ∉ versionNames h ∧ x ∉ inputNames h st
  summaries : (summaryNames h).Nodup
  binder : ∀ x ∈ binderNames h, x ∉ versionNames h ∧ x ∉ inputNames h st ++ summaryNames h
  binders : (binderNames h).Nodup

theorem HeaderOk.apart {h : HeaderInfo} {st : State σ} (ok : HeaderOk h st) : NamesApart h st := by
  obtain ⟨n4, n5, d4⟩ := List.nodup_append.1 ok.nodup
  obtain ⟨n3, n4', d3⟩ := List.nodup_append.1 n4
  obtain ⟨n2, _, d2⟩ := List.nodup_append.1 n3
  obtain ⟨_, _, d1⟩ := List.nodup_append.1 n2
  refine ⟨fun x hx hy => ?_, fun x hx => ⟨fun hy => ?_, fun hy => ?_⟩, n4', fun x hx => ⟨fun hy => ?_, fun hy => ?_⟩, n5⟩
  · rcases List.mem_append.1 hy with hy | hy
    · exact d1 x hx x hy rfl
    · exact d2 x (List.mem_append_left _ hx) x hy rfl
  · exact d3 x (List.mem_append_left _ (List.mem_append_left _ hy)) x hx rfl
  · rcases List.mem_append.1 hy with hy | hy
    · exact d3 x (List.mem_append_left _ (List.mem_append_right _ hy)) x hx rfl
    · exact d3 x (List.mem_append_right _ hy) x hx rfl
  · exact d4 x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hy))) x hx rfl
  · rcases List.mem_append.1 hy with hy | hy
    · rcases List.mem_append.1 hy with hy | hy
      · exact d4 x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hy))) x hx rfl
      · exact d4 x (List.mem_append_left _ (List.mem_append_right _ hy)) x hx rfl
    · exact d4 x (List.mem_append_right _ hy) x hx rfl

theorem HeaderOk.freshVersion {h : HeaderInfo} {st : State σ} (ok : HeaderOk h st) {x : String}
    (hx : x ∈ versionNames h) : st.fresh x = true :=
  ok.fresh x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))))

theorem HeaderOk.freshInput {h : HeaderInfo} {st : State σ} (ok : HeaderOk h st) {x : String}
    (hx : x ∈ inputNames h st) : st.fresh x = true := by
  refine ok.fresh x (List.mem_append_left _ (List.mem_append_left _ ?_))
  rcases List.mem_append.1 hx with hx | hx
  · exact List.mem_append_left _ (List.mem_append_right _ hx)
  · exact List.mem_append_right _ hx

theorem HeaderOk.freshSummary {h : HeaderInfo} {st : State σ} (ok : HeaderOk h st) {x : String}
    (hx : x ∈ summaryNames h) : st.fresh x = true :=
  ok.fresh x (List.mem_append_left _ (List.mem_append_right _ hx))

theorem HeaderOk.freshBinder {h : HeaderInfo} {st : State σ} (ok : HeaderOk h st) {x : String}
    (hx : x ∈ binderNames h) : st.fresh x = true :=
  ok.fresh x (List.mem_append_right _ hx)

theorem fresh_not_v {st : State σ} {x : String} (h : st.fresh x = true) : x.startsWith "v " = false := by
  cases hv : x.startsWith "v " with
  | false => rfl
  | true =>
    have hm := (fresh_parts h).2.2.1
    rw [made_of_v hv] at hm
    cases hm

/-! ## A state with new versions and values -/

/-- `st` is well formed and `st0` with more nodes, each a version named in
`V` or named in `S`; its roots may be at new versions. -/
structure Made (st0 : State σ) (V S : List String) (st : State σ) : Prop where
  rooted : Rooted st0 st
  wf : WF st
  new : ∀ x, st.has x = true → st0.has x = true ∨ (x ∈ V ∧ st.isVer x = true) ∨ x ∈ S

theorem Made.refl {st : State σ} (w : WF st) (V S : List String) : Made st V S st :=
  ⟨Rooted.refl st, w, fun _ h => Or.inl h⟩

theorem Made.mono {st0 st : State σ} {V S S' : List String} (h : Made st0 V S st) (hs : ∀ x ∈ S, x ∈ S') :
    Made st0 V S' st := by
  refine ⟨h.rooted, h.wf, fun x hx => ?_⟩
  rcases h.new x hx with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (hs x h1))

/-- A fresh name in neither list is no node and no alias. -/
theorem Made.unused {st0 st : State σ} {V S : List String} (h : Made st0 V S st) {x : String}
    (hf : st0.fresh x = true) (hv : x ∉ V) (hs : x ∉ S) : Unused st x := by
  refine ⟨?_, ?_⟩
  · cases hh : st.has x with
    | false => rfl
    | true =>
      rcases h.new x hh with h1 | h1 | h1
      · rw [(fresh_parts hf).1] at h1
        cases h1
      · exact absurd h1.1 hv
      · exact absurd h1 hs
  · rw [h.rooted.aliases]
    exact Option.isNone_iff_eq_none.1 (fresh_parts hf).2.1

/-- A node of a fresh name asks only what its form asks. -/
theorem Made.nodeOk {st0 st : State σ} {V S : List String} (h : Made st0 V S st) {x : String} {k : NodeKind}
    {ty : σ.Ty} (hf : st0.fresh x = true) (hr : ∀ y ∈ (⟨x, k, ty⟩ : SNode σ).reads, st.has y = true)
    (hk : kindOk st ⟨x, k, ty⟩ = true) : NodeOk st ⟨x, k, ty⟩ := by
  refine ⟨?_, (fresh_parts hf).2.2.2, hr, hk, readNamed_of_not_v (fresh_not_v hf)⟩
  show st.aliases.lookup x = none
  rw [h.rooted.aliases]
  exact Option.isNone_iff_eq_none.1 (fresh_parts hf).2.1

/-- Where only `x` was added, the other nodes are what they were. -/
theorem Made.newAt {st0 st T : State σ} {V S : List String} (h : Made st0 V S st) {x : String}
    (hk : NodesKept st T) (hne : ∀ y, y ≠ x → T.node? y = st.node? y) {S' : List String} (hS : ∀ y ∈ S, y ∈ S')
    (hx : (x ∈ V ∧ T.isVer x = true) ∨ x ∈ S') :
    ∀ y, T.has y = true → st0.has y = true ∨ (y ∈ V ∧ T.isVer y = true) ∨ y ∈ S' := by
  intro y hy
  by_cases he : y = x
  · rw [he]
    exact Or.inr hx
  · rw [has_eq_of_node? (hne y he)] at hy
    rcases h.new y hy with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨h1.1, hk.isVer h1.2⟩)
    · exact Or.inr (Or.inr (hS y h1))

theorem Made.own {st0 st : State σ} {V S : List String} (h : Made st0 V S st) {x : String}
    (hf : st0.fresh x = true) (hx : x ∈ S) (ty : σ.Ty) : Made st0 V S (st.addNode x (.val .own) ty) :=
  ⟨h.rooted.trans (addNode_rooted st x _ ty),
    (addNode_wf h.wf fun _ => h.nodeOk hf (fun _ hy => absurd hy List.not_mem_nil) rfl).2,
    h.newAt (addNode_kept st x _ ty) (fun _ hy => addNode_node?_ne st x _ ty hy) (fun _ hy => hy) (Or.inr hx)⟩

theorem Made.ownsEach {st0 : State σ} {V S : List String} {ty : String → σ.Ty} :
    ∀ (l : List String) {st : State σ}, Made st0 V S st → (∀ x ∈ l, st0.fresh x = true ∧ x ∈ S) →
      Made st0 V S (l.foldl (fun s k => s.addNode k (.val .own) (ty k)) st) ∧
        NodesKept st (l.foldl (fun s k => s.addNode k (.val .own) (ty k)) st) ∧
        ∀ x ∈ l, (l.foldl (fun s k => s.addNode k (.val .own) (ty k)) st).has x = true
  | [], _, h, _ => ⟨h, fun _ _ hn => hn, fun _ hx => absurd hx List.not_mem_nil⟩
  | k :: l, st, h, hl => by
    rw [List.foldl_cons]
    have hk := hl k List.mem_cons_self
    obtain ⟨a, b, c⟩ := Made.ownsEach l (h.own hk.1 hk.2 (ty k)) fun x hx => hl x (List.mem_cons_of_mem _ hx)
    refine ⟨a, fun x n hn => b x n (addNode_kept st k _ (ty k) x n hn), fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with hx | hx
    · rw [hx]
      exact b.has (addNode_has st k _ (ty k))
    · exact c x hx

theorem Made.owns {st0 : State σ} {V S : List String} {ty : σ.Ty} (l : List String) {st : State σ}
    (h : Made st0 V S st) (hl : ∀ x ∈ l, st0.fresh x = true ∧ x ∈ S) :
    Made st0 V S (l.foldl (fun s k => s.addNode k (.val .own) ty) st) ∧
      NodesKept st (l.foldl (fun s k => s.addNode k (.val .own) ty) st) ∧
      ∀ x ∈ l, (l.foldl (fun s k => s.addNode k (.val .own) ty) st).has x = true :=
  Made.ownsEach (ty := fun _ => ty) l h hl

/-- A new version is added and becomes its root's. -/
theorem Made.version {st0 st : State σ} {V S : List String} (h : Made st0 V S st) {x : String} (r : String)
    {v : Ver} {ty : σ.Ty} (hf : st0.fresh x = true) (hx : x ∈ V) (hs : x ∉ S)
    (hr : ∀ y ∈ (⟨x, .ver v, ty⟩ : SNode σ).reads, st.has y = true) (hk : kindOk st ⟨x, .ver v, ty⟩ = true) :
    Made st0 V S ((st.addNode x (.ver v) ty).setRoot r x) := by
  have hver : (st.addNode x (.ver v) ty).isVer x = true := by
    refine addNode_isVer fun hh => ?_
    rcases h.new x hh with h1 | h1 | h1
    · rw [(fresh_parts hf).1] at h1
      cases h1
    · exact h1.2
    · exact absurd h1 hs
  exact ⟨h.rooted.trans ((addNode_rooted st x _ ty).trans (setRoot_rooted _ r x)),
    (setRoot_wf (addNode_wf h.wf fun _ => h.nodeOk hf hr hk).2 r hver).2,
    h.newAt (T := (st.addNode x (.ver v) ty).setRoot r x) (addNode_kept st x _ ty)
      (fun _ hy => addNode_node?_ne st x _ ty hy) (fun _ hy => hy) (Or.inl ⟨hx, hver⟩)⟩

theorem Made.value {st0 st : State σ} {V S : List String} (h : Made st0 V S st) {x : String} {sv : SVal}
    {ty : σ.Ty} (hf : st0.fresh x = true) (hr : ∀ y ∈ (⟨x, .val sv, ty⟩ : SNode σ).reads, st.has y = true)
    (hk : kindOk st ⟨x, .val sv, ty⟩ = true) : Made st0 V (S ++ [x]) (st.addValue x sv ty) := by
  have h1 := addValue_wf h.wf fun _ => h.nodeOk hf hr hk
  exact ⟨h.rooted.trans ⟨h1.1.adds, h1.1.names, h1.1.known, addValue_aliases st x sv ty⟩, h1.2,
    h.newAt h1.1.adds.kept (fun _ hy => addValue_node?_ne st x sv ty hy)
      (fun _ hy => List.mem_append_left _ hy) (Or.inr (List.mem_append_right _ List.mem_cons_self))⟩

theorem addValue_tyOf {st : State σ} {x : String} (h : st.has x = false) (sv : SVal) (ty : σ.Ty) :
    (st.addValue x sv ty).tyOf x = some ty := by
  have h1 : (st.addValue x sv ty).node? x = some ⟨x, .val sv, ty⟩ := by
    unfold State.node?
    rw [addValue_nodes]
    exact addNode_node?_self st x _ ty h
  exact tyOf_of_node? h1

/-- A version that holds a value of its own type is of the kind its form
asks. -/
theorem value_kindOk (hl : StateLaws σ) {st : State σ} {x y : String} {ty : σ.Ty} (hv : st.isVal y = true)
    (ht : st.tyOf y = some ty) : kindOk st ⟨x, .ver (.value y), ty⟩ = true := by
  show (st.isVal y && (st.tyOf y).any (σ.sameTy ty)) = true
  rw [hv, ht, Bool.true_and]
  exact hl.same_ty_refl ty

/-! ## The versions and inputs of a header -/

theorem headerBases_made {h : HeaderInfo} {st : State σ} (w : WF st) (ok : HeaderOk h st) :
    Made st (versionNames h) (inputNames h st) (headerBases st h) := by
  have ap := ok.apart
  unfold headerBases
  dsimp only
  refine foldl_inv (Made st (versionNames h) (inputNames h st)) _ ?summary _
    (Made.owns h.indices (foldl_inv (Made st (versionNames h) (inputNames h st)) _ ?version _
      (Made.refl w _ _)) ?index).1
  case index =>
    intro x hx
    have hm : x ∈ inputNames h st := List.mem_append_left _ hx
    exact ⟨ok.freshInput hm, hm⟩
  case version =>
    intro s r hr hs
    try dsimp only
    cases hv : s.rootVer r with
    | none => exact hs
    | some ev =>
      try dsimp only
      cases ht : s.tyOf ev with
      | none => exact hs
      | some ty =>
        have hm : h.name ++ " " ++ r ∈ versionNames h :=
          List.mem_map.2 ⟨r, List.mem_append_left _ hr, rfl⟩
        refine hs.version r (ok.freshVersion hm) hm (ap.version _ hm) (fun y hy => ?_) rfl
        have hy' : y ∈ [ev] := hy
        rw [List.mem_singleton.1 hy']
        exact has_of_tyOf ht
  case summary =>
    intro s p hp hs
    obtain ⟨r, ts⟩ := p
    try dsimp only
    generalize hq : h.selectorNames st r ts = q
    obtain ⟨ps, qs⟩ := q
    try dsimp only
    have hm : ∀ x ∈ ps ++ qs, st.fresh x = true ∧ x ∈ inputNames h st := by
      intro x hx
      have hi : x ∈ inputNames h st := by
        refine List.mem_append_right _ (List.mem_flatMap.2 ⟨(r, ts), hp, ?_⟩)
        show x ∈ h.summaryInputNames st r ts
        unfold HeaderInfo.summaryInputNames
        rw [hq]
        exact List.mem_append_left _ hx
      exact ⟨ok.freshInput hi, hi⟩
    have h1 := (Made.owns (ty := σ.int 64 false) ps hs fun x hx => hm x (List.mem_append_left _ hx)).1
    cases st.versionType r [] with
    | none => exact h1
    | some ty => exact (Made.ownsEach (ty := h.parentTy st r ts ty) qs h1 fun x hx => hm x (List.mem_append_right _ hx)).1

/-! ## The targets of a summary -/

/-- The step of `HeaderInfo.indexPath`. -/
def indexStep (acc : String × List SStep) (step : SStep) : String × List SStep :=
  match step with
  | .index _ =>
    let k := acc.1 ++ "[]"
    (k, .index k :: acc.2)
  | s => (acc.1 ++ s.key, s :: acc.2)

theorem indexStep_canonical (f : String → String) : ∀ (p : SPath) (acc : String × List SStep),
    (SPath.canonical p f).foldl indexStep acc = p.foldl indexStep acc
  | [], _ => rfl
  | .field x :: rest, acc => indexStep_canonical f rest (indexStep acc (.field x))
  | .payload v x :: rest, acc => indexStep_canonical f rest (indexStep acc (.payload v x))
  | .index i :: rest, acc => indexStep_canonical f rest (indexStep acc (.index i))

/-- A header's path does not depend on the names of the indices it replaces. -/
theorem indexPath_canonical (h : HeaderInfo) (r root : String) (p : SPath) (f : String → String) :
    h.indexPath r root (p.canonical f) = h.indexPath r root p := by
  show ((SPath.canonical p f).foldl indexStep
      (h.name ++ " index " ++ readComponent r ++ "@" ++ readComponent root, [])).2.reverse =
    (p.foldl indexStep (h.name ++ " index " ++ readComponent r ++ "@" ++ readComponent root, [])).2.reverse
  rw [indexStep_canonical]

/-- A shape keeps the path, the root and the projection of a source. -/
theorem shapes_mem {h : HeaderInfo} {st : State σ} {r : String} {ts : List RefTarget} {u : RefTarget}
    (hu : u ∈ h.shapes st r ts) : ∃ g ∈ st.summaryGroups ts, ∃ s ∈ g,
      u.path = s.path ∧ u.root = s.root ∧ u.projection = s.projection := by
  unfold HeaderInfo.shapes HeaderInfo.expandShapes at hu
  obtain ⟨s, hs, hu⟩ := List.mem_flatMap.1 hu
  obtain ⟨g, hg, hs⟩ := List.mem_flatten.1 hs
  refine ⟨g, hg, s, hs, ?_⟩
  try dsimp only at hu
  split at hu
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with hu | hu <;> rw [hu] <;> exact ⟨rfl, rfl, rfl⟩
  · rw [List.mem_singleton.1 hu]
    exact ⟨rfl, rfl, rfl⟩

/-- A resolved source keeps the root of a source and its path with the
subscripts resolved. -/
theorem summaryGroups_mem {st : State σ} {ts : List RefTarget} {g : List RefTarget} {u : RefTarget}
    (hg : g ∈ st.summaryGroups ts) (hu : u ∈ g) : ∃ s ∈ ts,
      u.path = s.path.canonical st.canon ∧ u.root = s.root := by
  unfold State.summaryGroups at hg
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hg
  refine ⟨s, (List.mem_filter.1 hs).1, ?_⟩
  try dsimp only at hu
  repeat' split at hu
  all_goals first
    | (obtain ⟨_, _, rfl⟩ := List.mem_map.1 hu
       exact ⟨rfl, rfl⟩)
    | (rw [List.mem_singleton.1 hu]
       exact ⟨rfl, rfl⟩)

/-- What a summary's targets read is in every state that has the header's
versions and inputs and the summary's choices. -/
theorem targets_has {h : HeaderInfo} {st T : State σ} (w : WF st) (ok : HeaderOk h st) {r : String}
    {ts : List RefTarget} (hp : (r, ts) ∈ h.summaries) (hb : NodesKept (headerBases st h) T)
    (hs : NodesKept st T) (hc : ∀ x ∈ h.choiceNames st r ts, T.has x = true) :
    ∀ t ∈ h.targets st (headerBases st h) r ts, ∀ y ∈ t.ver :: (t.path.subscripts ++ t.operands),
      T.has y = true := by
  intro t ht y hy
  obtain ⟨h1, h2, h3⟩ := ok.targets r ts hp t ht
  unfold HeaderInfo.targets at ht
  obtain ⟨u, hu, he⟩ := List.mem_map.1 (List.mem_eraseDups.1 ht)
  obtain ⟨g, hg, s, hsg, e1, e2, e3⟩ := shapes_mem hu
  rcases List.mem_cons.1 hy with hy | hy
  · rw [hy]
    exact hb.has (has_of_isVer h1)
  rcases List.mem_append.1 hy with hy | hy
  · have hi : y ∈ h.indices := by
      obtain ⟨s', hs', p1, p2⟩ := summaryGroups_mem hg hsg
      have hpath : t.path = h.indexPath r s'.root s'.path := by
        rw [← he]
        show h.indexPath r u.root u.path = _
        rw [e1, e2, p1, p2, indexPath_canonical]
      rw [hpath] at hy
      exact List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨(r, ts), hp, List.mem_flatMap.2 ⟨s', hs', hy⟩⟩)
    have hf := ok.freshInput (List.mem_append_left _ hi)
    have hcan : (headerBases st h).canon y = y := by
      unfold State.canon
      rw [(headerBases_made w ok).rooted.aliases, Option.isNone_iff_eq_none.1 (fresh_parts hf).2.1]
      rfl
    have hv := h2 y hy
    rw [hcan] at hv
    exact hb.has (has_of_isVal hv)
  · have hy' : y ∈ (t.capture.operands ++ t.projection.toList) ++ choiceReads t.choice := hy
    rcases List.mem_append.1 hy' with hy' | hy'
    · rcases List.mem_append.1 hy' with hy' | hy'
      · exact hb.has (has_of_isVal (h3 y hy'))
      · refine hs.has (has_of_isVal (ok.operands r ts hp g hg s hsg y ?_))
        have hpr : t.projection = s.projection := by
          rw [← he]
          exact e3
        rw [hpr] at hy'
        exact List.mem_append_left _ (List.mem_append_right _ hy')
    · refine hc y (List.mem_eraseDups.2 (List.mem_map.2 ⟨u, hu, ?_⟩))
      rw [← he] at hy'
      have hy'' : y ∈ [h.choiceName r u] := hy'
      exact (List.mem_singleton.1 hy'').symm

/-! ## The summaries -/

/-- The step of `headerSummaries`. -/
def summaryStep (st0 : State σ) (h : HeaderInfo) (st : State σ) (p : String × List RefTarget) : State σ :=
  let (r, ts) := p
  match (st.rootVer r).bind st.tyOf with
  | some ty =>
    let hv := h.name ++ " " ++ r
    let targets := h.targets st0 (headerBases st0 h) r ts
    let st := (h.choiceNames st0 r ts).foldl (fun st key => st.addNode key (.val .own) ty) st
    let st := st.addValue (h.summaryName r) (.summary targets) ty
    (st.addNode hv (.ver (.value (h.summaryName r))) ty).setRoot r hv
  | none => st

theorem headerSummaries_eq (st : State σ) (h : HeaderInfo) :
    headerSummaries st h = h.summaries.foldl (summaryStep st h) (headerBases st h) := rfl

theorem summaryStep_made (hl : StateLaws σ) {h : HeaderInfo} {st s : State σ} (w : WF st) (ok : HeaderOk h st)
    {S : List String} {p : String × List RefTarget} (hp : p ∈ h.summaries) (hs : Made st (versionNames h) S s)
    (hb : NodesKept (headerBases st h) s) (hi : ∀ x ∈ inputNames h st, x ∈ S) (hv : ∀ x ∈ versionNames h, x ∉ S)
    (hn : h.summaryName p.1 ∉ S) :
    Made st (versionNames h) (S ++ [h.summaryName p.1]) (summaryStep st h s p) ∧
      NodesKept (headerBases st h) (summaryStep st h s p) := by
  obtain ⟨r, ts⟩ := p
  have ap := ok.apart
  have hsum : h.summaryName r ∈ summaryNames h := List.mem_map.2 ⟨(r, ts), hp, rfl⟩
  have hver : h.name ++ " " ++ r ∈ versionNames h :=
    List.mem_map.2 ⟨r, List.mem_append_right _ (List.mem_map.2 ⟨(r, ts), hp, rfl⟩), rfl⟩
  unfold summaryStep
  dsimp only
  cases (s.rootVer r).bind s.tyOf with
  | none => exact ⟨hs.mono fun _ hx => List.mem_append_left _ hx, hb⟩
  | some ty =>
    dsimp only
    obtain ⟨a, b, c⟩ := Made.owns (ty := ty) (h.choiceNames st r ts) hs fun x hx => by
      have hm : x ∈ inputNames h st := by
        refine List.mem_append_right _ (List.mem_flatMap.2 ⟨(r, ts), hp, ?_⟩)
        show x ∈ h.summaryInputNames st r ts
        unfold HeaderInfo.summaryInputNames
        exact List.mem_append_right _ hx
      exact ⟨ok.freshInput hm, hi x hm⟩
    generalize (h.choiceNames st r ts).foldl (fun s k => s.addNode k (.val .own) ty) s = s1 at a b c ⊢
    have hb1 : NodesKept (headerBases st h) s1 := fun x n hx => b x n (hb x n hx)
    have hnew := (a.unused (ok.freshSummary hsum) (ap.summary _ hsum).1 hn).new
    have h2 := a.value (x := h.summaryName r) (sv := .summary (h.targets st (headerBases st h) r ts)) (ty := ty)
      (ok.freshSummary hsum) (fun y hy => by
        obtain ⟨t, ht, hy⟩ := List.mem_flatMap.1 hy
        exact targets_has w ok hp hb1 a.rooted.adds.kept c t ht y hy) rfl
    have hval : (s1.addValue (h.summaryName r) (.summary (h.targets st (headerBases st h) r ts)) ty).isVal
        (h.summaryName r) = true := addValue_isVal fun hh => by
      rw [hnew] at hh
      cases hh
    have hty := addValue_tyOf hnew (.summary (h.targets st (headerBases st h) r ts)) ty
    have hk2 := (addValue_wf a.wf (name := h.summaryName r)
      (sv := .summary (h.targets st (headerBases st h) r ts)) (ty := ty) fun _ =>
        a.nodeOk (ok.freshSummary hsum) (fun y hy => by
          obtain ⟨t, ht, hy⟩ := List.mem_flatMap.1 hy
          exact targets_has w ok hp hb1 a.rooted.adds.kept c t ht y hy) rfl).1.adds.kept
    refine ⟨h2.version r (ok.freshVersion hver) hver (fun hm => ?_) (fun y hy => ?_)
      (value_kindOk hl hval hty), fun x n hx => addNode_kept _ _ _ _ x n (hk2 x n (hb1 x n hx))⟩
    · rcases List.mem_append.1 hm with hm | hm
      · exact hv _ hver hm
      · rw [List.mem_singleton.1 hm] at hver
        exact (ap.summary _ hsum).1 hver
    · have hy' : y ∈ [h.summaryName r] := hy
      rw [List.mem_singleton.1 hy']
      exact has_of_isVal hval

theorem summaries_made (hl : StateLaws σ) {h : HeaderInfo} {st : State σ} (w : WF st) (ok : HeaderOk h st) :
    ∀ (l : List (String × List RefTarget)) (S : List String) (s : State σ), (∀ p ∈ l, p ∈ h.summaries) →
      (l.map fun p => h.summaryName p.1).Nodup → (∀ p ∈ l, h.summaryName p.1 ∉ S) →
      (∀ x ∈ inputNames h st, x ∈ S) → (∀ x ∈ versionNames h, x ∉ S) → Made st (versionNames h) S s →
      NodesKept (headerBases st h) s →
      Made st (versionNames h) (S ++ l.map fun p => h.summaryName p.1) (l.foldl (summaryStep st h) s)
  | [], S, s, _, _, _, _, _, hs, _ => by
    rw [List.map_nil, List.append_nil]
    exact hs
  | p :: l, S, s, hl', hd, hn, hi, hv, hs, hb => by
    rw [List.foldl_cons, List.map_cons, List.append_cons]
    rw [List.map_cons, List.nodup_cons] at hd
    have hp := hl' p List.mem_cons_self
    obtain ⟨a, b⟩ := summaryStep_made hl w ok hp hs hb hi hv (hn p List.mem_cons_self)
    refine summaries_made hl w ok l _ _ (fun q hq => hl' q (List.mem_cons_of_mem _ hq)) hd.2 (fun q hq hm => ?_)
      (fun x hx => List.mem_append_left _ (hi x hx)) (fun x hx hm => ?_) a b
    · rcases List.mem_append.1 hm with hm | hm
      · exact hn q (List.mem_cons_of_mem _ hq) hm
      · exact hd.1 (List.mem_map.2 ⟨q, hq, List.mem_singleton.1 hm⟩)
    · rcases List.mem_append.1 hm with hm | hm
      · exact hv x hx hm
      · rw [List.mem_singleton.1 hm] at hx
        exact (ok.apart.summary _ (List.mem_map.2 ⟨p, hp, rfl⟩)).1 hx

theorem headerSummaries_made (hl : StateLaws σ) {h : HeaderInfo} {st : State σ} (w : WF st) (ok : HeaderOk h st) :
    Made st (versionNames h) (inputNames h st ++ summaryNames h) (headerSummaries st h) := by
  have ap := ok.apart
  rw [headerSummaries_eq]
  exact summaries_made hl w ok h.summaries (inputNames h st) (headerBases st h) (fun _ hp => hp) ap.summaries
    (fun p hp => (ap.summary _ (List.mem_map.2 ⟨p, hp, rfl⟩)).2) (fun _ hx => hx) ap.version
    (headerBases_made w ok) (fun _ _ hn => hn)

/-! ## The counted binder -/

/-- A name takes a root that is no known formal's, in place of the root it
read before. -/
theorem bindName_wf {st : State σ} (w : WF st) (x : String) {root : String} (h : ∀ e ∈ st.known, e.1 ≠ root) :
    Adds st { st with names := (x, root) :: st.names.filter (·.1 != x) } ∧
      WF { st with names := (x, root) :: st.names.filter (·.1 != x) } := by
  refine ⟨⟨fun _ h => h, fun _ _ h => h, fun _ h => h, rfl, fun _ h => h⟩, ?_⟩
  refine w.sameNodes rfl w.facts w.rootsVer w.carried w.knownNodup w.aliases fun e he => ?_
  have k := w.known e he
  have hu : ((x, root) :: st.names.filter (·.1 != x)).any (·.2 == e.1) = false := by
    rw [List.any_eq_false]
    intro p hp hpe
    rcases List.mem_cons.1 hp with hp | hp
    · rw [hp] at hpe
      exact h e he (beq_iff_eq.1 hpe).symm
    · exact (List.any_eq_false.1 k.unnamed) p (List.mem_filter.1 hp).1 hpe
  exact { k with unnamed := hu }

/-- A comparison of two terms over values of the state is a fact of it. -/
theorem le_factOk {st : State σ} (id : String) {a b : Term} (ha : a.stable = true) (hb : b.stable = true)
    (hna : ∀ y ∈ a.names, st.isVal y = true) (hnb : ∀ y ∈ b.names, st.isVal y = true) :
    FactOk st { id, cond := [], stated := .rel (.cmp .le a b), source := .header } := by
  refine rel_factOk id .header ?_ fun y hy => ?_
  · show (a.stable && b.stable) = true
    rw [ha, hb]
    rfl
  · rcases Bounds.names_cmp.1 hy with hy | hy
    · exact hna y hy
    · exact hnb y hy

theorem termOf_isVal {st : State σ} (w : WF st) {x : String} (h : st.isVal x = true) :
    ∀ y ∈ (st.termOf x).names, st.isVal y = true := by
  intro y hy
  rw [(termOf_form st x).2 y hy, w.canon (has_of_isVal h)]
  exact h

/-- The facts of a counted binder at the header: it is at least the lower
endpoint and, where the endpoints are ordered, at most the upper. -/
theorem binderFacts_wf {st : State σ} (w : WF st) {lo hi v : String} (hlo : st.isVal lo = true)
    (hhi : st.isVal hi = true) (hv : st.isVal v = true) (id1 id2 : String) (ordered : Bool) :
    FactsWF st (
      let t := st.addFact id1 [] (.rel (.cmp .le (st.termOf lo) (.name v))) .header
      if ordered then t.addFact id2 [] (.rel (.cmp .le (.name v) (t.termOf hi))) .header else t) := by
  dsimp only
  have h1 := addFact_wf w id1 [] (.rel (.cmp .le (st.termOf lo) (.name v))) .header none
    (le_factOk id1 (termOf_form st lo).1 rfl (termOf_isVal w hlo) fun y hy => by rw [name_names hy]; exact hv)
  split
  · have h2 := addFact_wf h1.2 id2 [] (.rel (.cmp .le (.name v)
      ((st.addFact id1 [] (.rel (.cmp .le (st.termOf lo) (.name v))) .header).termOf hi))) .header none
      (le_factOk id2 rfl (termOf_form _ hi).1 (fun y hy => by rw [name_names hy]; exact h1.1.kept.isVal hv)
        (termOf_isVal h1.2 (h1.1.kept.isVal hhi)))
    exact ⟨h1.1.trans h2.1, h2.2⟩
  · exact h1

theorem headerValues_wf (hl : StateLaws σ) (derives : State σ → Obligation → Bool) {h : HeaderInfo} {st : State σ}
    (w : WF st) (ok : HeaderOk h st) :
    Adds (headerSummaries st h) (headerValues σ derives st h) ∧ WF (headerValues σ derives st h) := by
  have ap := ok.apart
  have hm := headerSummaries_made hl w ok
  unfold headerValues
  dsimp only
  cases hc : h.counted with
  | none => exact ⟨Adds.refl _, hm.wf⟩
  | some b =>
    dsimp only
    have hE := valuesFor_empty hl hm.wf [b.lower, b.upper]
    have hQ := valuesFor_inv hl hm.wf [b.lower, b.upper] (fun _ => none) (some [])
    have hN := valuesFor_name_isVal hl hm.wf [b.lower, b.upper] (fun _ => none) (some [])
    generalize (headerSummaries st h).valuesFor [b.lower, b.upper] (fun _ => none) (some []) = R at hE hQ hN ⊢
    obtain ⟨s, m⟩ := R
    have hq : Adds (headerSummaries st h) s := hQ.quiet.adds
    have hw : WF s := hQ.wf
    dsimp only
    cases hlo : m.name b.lower with
    | none => cases m.name b.upper <;> exact ⟨hq, hw⟩
    | some lo =>
      cases hhi : m.name b.upper with
      | none => exact ⟨hq, hw⟩
      | some hi =>
        dsimp only
        cases s.tyOf lo with
        | none => exact ⟨hq, hw⟩
        | some ty =>
          dsimp only
          have hbn : binderNames h = [b.value, b.ver] := by
            unfold binderNames
            rw [hc]
            rfl
          have m1 : b.value ∈ binderNames h := by
            rw [hbn]
            exact List.mem_cons_self
          have m2 : b.ver ∈ binderNames h := by
            rw [hbn]
            exact List.mem_cons_of_mem _ List.mem_cons_self
          have hne : b.ver ≠ b.value := by
            have hd := ap.binders
            rw [hbn, List.nodup_cons] at hd
            exact fun he => hd.1 (by rw [he]; exact List.mem_cons_self)
          have f1 := fresh_parts (ok.freshBinder m1)
          have f2 := fresh_parts (ok.freshBinder m2)
          have u1 : Unused s b.value := hE.unused _ f1.2.2.1
            (hm.unused (ok.freshBinder m1) (ap.binder _ m1).1 (ap.binder _ m1).2)
          have u2 : Unused s b.ver := hE.unused _ f2.2.2.1
            (hm.unused (ok.freshBinder m2) (ap.binder _ m2).1 (ap.binder _ m2).2)
          have h1 := addValue_wf hw (name := b.value) (sv := .own) (ty := ty) fun _ =>
            ⟨u1.free, f1.2.2.2, fun _ hy => absurd hy List.not_mem_nil, rfl,
              readNamed_of_not_v (fresh_not_v (ok.freshBinder m1))⟩
          have v1 : (s.addValue b.value .own ty).isVal b.value = true := addValue_isVal fun hh => by
            rw [u1.new] at hh
            cases hh
          have u3 := u2.addValue hne .own ty
          have h2 := newVersion_wf h1.2 (root := b.root) (ver := b.ver) (v := .value b.value) (ty := ty)
            ⟨u3.new, u3.free, f2.2.2.2, fresh_not_v (ok.freshBinder m2)⟩ (fun y hy => by
              have hy' : y ∈ [b.value] := hy
              rw [List.mem_singleton.1 hy']
              exact has_of_isVal v1) (value_kindOk hl v1 (addValue_tyOf u1.new .own ty))
          have hk := h2.1.known.trans (h1.1.known.trans (hQ.quiet.known.trans hm.rooted.known))
          have h3 := bindName_wf h2.2 b.name (root := b.root) fun e he => ok.binder b hc e (by rw [← hk]; exact he)
          have h4 := binderFacts_wf h3.2
            (h3.1.kept.isVal (h2.1.adds.kept.isVal (h1.1.adds.kept.isVal (hN _ _ hlo))))
            (h3.1.kept.isVal (h2.1.adds.kept.isVal (h1.1.adds.kept.isVal (hN _ _ hhi))))
            (h3.1.kept.isVal (h2.1.adds.kept.isVal v1)) (h.name ++ " binder lower") (h.name ++ " binder upper")
            (derives st (.holds .headerInvariant 0 (.rel (.cmp .le (.name b.lower) (.name b.upper))) none))
          exact ⟨hq.trans (h1.1.adds.trans (h2.1.adds.trans (h3.1.trans h4.1.quiet.adds))), h4.2⟩

/-! ## The invariants -/

theorem header_wf (hl : StateLaws σ) (derives : State σ → Obligation → Bool) {h : HeaderInfo} {st : State σ}
    (w : WF (headerValues σ derives st h)) :
    Adds (headerValues σ derives st h) (header σ derives st h) ∧ WF (header σ derives st h) := by
  unfold header
  dsimp only
  split
  · have hQ := valuesFor_inv hl w ((h.invariants.map HeaderInvariant.stated).flatMap Stated.names).eraseDups
      (fun _ => none) (some ((h.invariants.map HeaderInvariant.stated).flatMap Stated.readUses))
    generalize (headerValues σ derives st h).valuesFor
      ((h.invariants.map HeaderInvariant.stated).flatMap Stated.names).eraseDups (fun _ => none)
      (some ((h.invariants.map HeaderInvariant.stated).flatMap Stated.readUses)) = R at hQ ⊢
    obtain ⟨s, m⟩ := R
    dsimp only
    have hf : ∀ {T : State σ}, FactsWF s T → Adds (headerValues σ derives st h) T ∧ WF T := fun hf =>
      ⟨hQ.quiet.adds.trans hf.1.quiet.adds, hf.2⟩
    refine hf (factsWF_foldl hQ.wf _ fun t _ wt a _ => ?_)
    obtain ⟨c, i⟩ := a
    exact addMapped_wf wt _ _ _ _ none (Or.inl rfl)
  · exact ⟨Adds.refl _, w⟩

end Extend
end StateProof

open StateProof StateProof.Extend

theorem headerExtends : HeaderExtends := by
  intro σ derives hl st h nexts hw hf
  have w := wellFormed_iff.1 hw
  have ok := headerOk_of hf
  have h1 := headerSummaries_made hl w ok
  have h2 := headerValues_wf hl derives w ok
  have h3 := header_wf hl derives h2.2
  exact ⟨h1.rooted.adds.extends, h1.wf.wellFormed, h2.1.extends, h2.2.wellFormed,
    (h1.rooted.adds.trans (h2.1.trans h3.1)).extends, h3.2.wellFormed⟩

end Kernel

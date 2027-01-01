module

public import Whitefoot.DescribeProof.RootTypes.Walk
public import Whitefoot.DescribeProof.Forms.Points
public import Whitefoot.DescribeProof.Transfers

/-!
# A function's code in the code of an accepted program (#2031)

The code of a function of an accepted program is the one `buildFn` makes under
the headers its rounds settle (`part_placed`). They add summaries and places
to what the source gives a header, and leave its counted binder as it is
(`Counts`). Each list of acts of the program's code is one of a function's
(`transfers_parts`).
-/

@[expose] public section


namespace Kernel.DescribeProof.RootTypes

open StateProof StateProof.Extend StateProof.Growing StateProof.ValueActs
open _root_.Kernel.DescribeProof.Formed

variable {σ : StateSetting}

/-! ## The counted binder of a header -/

/-- The counted binder of a header is that of the counted loop at its
position, and takes its lower endpoint from the loop's capture. -/
def Counts (f : SourceFn) (q : SPos) (h : HeaderInfo) : Prop :=
  ∀ b, h.counted = some b → ∃ s0 x, stmtAt f.body q = some s0 ∧ s0.stmt.prod = "for_stmt" ∧
    bindsIn s0.stmt 0 = [x] ∧ b.root = binderName x (q ++ [0]) ∧ b.lower = "#lower" ∧ b.name = x

/-- Of every header in a list. -/
def AllCount (f : SourceFn) (hs : List (SPt × HeaderInfo)) : Prop := ∀ x ∈ hs, Counts f x.1.pos x.2

theorem headerOf_counts {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn} {q : SPos}
    {head : SourcePt} {edges : List (SymEdge σ)} {o : OpenHeader σ}
    (h : Kernel.headerOf prm sp src f q head edges = some o) : Counts f q o.info := by
  unfold Kernel.headerOf at h
  split at h
  · rename_i s0 at'
    dsimp only at h
    split at h
    · cases h
      intro b hb
      cases hb
    · split at h
      · rename_i kind
        split at h
        · rename_i x binds
          cases h
          intro b hb
          cases hb
          exact ⟨s0, x, at', by simpa using kind, binds, rfl, rfl, rfl⟩
        · cases h
      · cases h
  · cases h

/-- Each header a function's code opens is what the source gives its loop. -/
theorem headers_opened (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (settled : List (SPt × HeaderInfo)) :
    ∀ x ∈ (buildFn prm sp src f settled).headers, ∃ head,
      Kernel.headerOf prm sp src f x.1.pos head (liveEdges prm sp src f) = some x.2 := by
  intro x hx
  cases entry : sp.entry f with
  | none =>
    unfold buildFn at hx
    rw [entry] at hx
    cases hx
  | some sig =>
    have headers : (buildFn prm sp src f settled).headers =
        ((fnLoops prm sp src f).filterMap (fnHeaderPart prm sp src f settled)).map (·.2.2.2.2) := by
      unfold buildFn
      rw [entry]
      rfl
    rw [headers] at hx
    obtain ⟨part, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨q, _, h⟩ := List.mem_filterMap.1 hp
    unfold fnHeaderPart headerPartOf at h
    dsimp only at h
    split at h
    · rename_i e0 vs0 entering header0 rest found
      cases o : Kernel.headerOf prm sp src f q e0.dst (liveEdges prm sp src f) with
      | none => rw [o] at h; cases h
      | some opened =>
        rw [o] at h
        simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
        subst h
        exact ⟨e0.dst, o⟩
    · cases h

/-- The headers of a function's code count what the source does. -/
theorem headers_count (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (settled : List (SPt × HeaderInfo)) :
    ∀ x ∈ (buildFn prm sp src f settled).headers, Counts f x.1.pos x.2.info := by
  intro x hx
  obtain ⟨_, o⟩ := headers_opened prm sp src f settled x hx
  exact headerOf_counts o

/-! The rounds that settle the headers add summaries and places. What holds of
a header's name and counted binder still does. -/

section Settling

variable (P : SPt → String → Option Counted → Prop)

/-- `P` holds of each header's point, name and counted binder. -/
def Heads (hs : List (SPt × HeaderInfo)) : Prop := ∀ x ∈ hs, P x.1 x.2.name x.2.counted

variable {P}

theorem round_heads (c : FnCode σ) (gone : List (SPt × String)) {hs : List (SPt × HeaderInfo)}
    (h : Heads P hs) : Heads P (c.joinRound gone hs) := by
  intro x hx
  unfold FnCode.joinRound at hx
  dsimp only at hx
  obtain ⟨⟨H, info⟩, hy, rfl⟩ := List.mem_map.1 hx
  exact h (H, info) hy

theorem rounds_heads (c : FnCode σ) (gone : List (SPt × String)) :
    ∀ (n : Nat) (hs hs' : List (SPt × HeaderInfo)), Heads P hs → c.rounds gone n hs = some hs' → Heads P hs'
  | 0, _, _, _, h => by cases h
  | n + 1, hs, hs', all, h => by
    unfold FnCode.rounds at h
    dsimp only at h
    split at h
    · cases h
      exact all
    · exact rounds_heads c gone n _ hs' (round_heads c gone all) h

theorem settle_go_heads (c : FnCode σ) (start : List (SPt × HeaderInfo)) (enough : Nat)
    (all : Heads P start) : ∀ (n : Nat) (gone : List (SPt × String)) (hs : List (SPt × HeaderInfo)),
      FnCode.settle.go c start enough n gone = some hs → Heads P hs
  | 0, _, _, h => by cases h
  | n + 1, gone, hs, h => by
    unfold FnCode.settle.go at h
    obtain ⟨hs1, h1, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · cases h
      exact rounds_heads c gone _ _ _ all h1
    · exact settle_go_heads c start enough all n _ hs h

theorem lookup_mem {β : Type} {p : SPt} {b : β} : ∀ {l : List (SPt × β)}, l.lookup p = some b → (p, b) ∈ l
  | [], h => by cases h
  | (q, d) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i same
      cases h
      rw [eq_of_beq same]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem settle_heads {c : FnCode σ} (headers : ∀ x ∈ c.headers, P x.1 x.2.info.name x.2.info.counted) {s : Nat}
    {hs : List (SPt × HeaderInfo)} (h : c.settle s = some hs) : Heads P hs := by
  have start : Heads P (c.headers.map fun (H, o) => (H, o.header fun _ _ _ => none)) := by
    intro x hx
    obtain ⟨⟨H, o⟩, hy, rfl⟩ := List.mem_map.1 hx
    exact headers _ hy
  unfold FnCode.settle at h
  dsimp only at h
  split at h
  · cases h
    exact start
  · obtain ⟨hs1, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    have all := settle_go_heads c _ _ start _ _ _ h1
    intro x hx
    obtain ⟨⟨H, info⟩, hy, rfl⟩ := List.mem_map.1 hx
    dsimp only
    split
    · rename_i o found
      exact headers (H, o) (lookup_mem found)
    · exact all _ hy

end Settling

theorem settle_counts {f : SourceFn} {c : FnCode σ} (headers : ∀ x ∈ c.headers, Counts f x.1.pos x.2.info) {s : Nat}
    {hs : List (SPt × HeaderInfo)} (h : c.settle s = some hs) : AllCount f hs :=
  settle_heads (P := fun H _ counted => Counts f H.pos { name := "", writes := [], counted }) headers h

/-! ## The code of a function -/

/-- The rounds that settle a function's code leave what `buildFn` makes under
headers that count what the source does. -/
theorem settledFn_counts (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (steps : Nat) (f : SourceFn) :
    ∃ settled, AllCount f settled ∧
      (settledFn prm sp src steps f).table = (buildFn prm sp src f settled).table ∧
      (settledFn prm sp src steps f).nexts = (buildFn prm sp src f settled).nexts ∧
      (settledFn prm sp src steps f).starts = (buildFn prm sp src f settled).starts := by
  have none' : AllCount f [] := fun _ h => by cases h
  unfold settledFn
  dsimp only
  split
  · exact ⟨[], none', rfl, rfl, rfl⟩
  · split
    · rename_i hs found
      exact ⟨hs, settle_counts (headers_count _ _ _ f []) found, rfl, rfl, rfl⟩
    · exact ⟨[], none', rfl, rfl, rfl⟩

/-- The code of a function of an accepted program, as `buildFn` makes it under
its settled headers. -/
theorem part_placed (R : Reader) (src : SourceProgram) (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) {f : SourceFn} (hf : f ∈ (R.source src).fns) :
    ∃ settled sig, (R.stateParams src).entry f = some sig ∧ AllCount f settled ∧
      Placed (R.params src) (R.stateParams src) (R.source src) f settled (R.symbolic src) (R.derives src) ∧
      (partOf R src f).table = (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).table ∧
      (partOf R src f).nexts = (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).nexts ∧
      (partOf R src f).starts = (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).starts := by
  obtain ⟨settled, counts, table, nexts, starts⟩ := settledFn_counts (R.params src) (R.stateParams src) (R.source src)
    (stepBound f) f
  obtain ⟨sig, entry, _⟩ := reads.entry f hf
  have nodup := table_nodup R src reads
  have inTable : ∀ x ∈ (partOf R src f).table, x ∈ (R.symbolic src).table := fun x hx => by
    rw [symbolic_table]
    exact List.mem_flatMap.2 ⟨f, hf, hx⟩
  have order : (R.symbolic src).order = topo (R.symbolic src).table := rfl
  refine ⟨settled, sig, entry, counts, ⟨acceptedCodeFormed R src accepts reads, fun p st h =>
    wellFormed_iff.1 (accepted_wellFormed R src accepts reads laws p st h), fun x hx =>
    into_entry nodup (inTable x (table ▸ hx)), fun x hx => ?_, fun p hp fn => ?_⟩, table, nexts, starts⟩
  · refine accepted_stated R src accepts reads x.1 ?_
    have hx' := inTable x (table ▸ hx)
    change x.1 ∈ (R.symbolic src).order
    rw [order]
    exact (topo_spec _ nodup).2.2.2 x hx' fun d hd => order ▸ table_fed R src accepts reads x hx' d hd
  · obtain ⟨st, h⟩ := accepted_stated R src accepts reads p hp
    obtain ⟨i, hi⟩ := stated_entry reads h
    exact ⟨i, table ▸ in_part reads hf hi fn⟩

/-- The header a function's code has at a loop counts what the source does. -/
theorem headerInfo_counts {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
    {settled : List (SPt × HeaderInfo)} (counts : AllCount f settled) {q : SPos} {head : SourcePt}
    {edges : List (SymEdge σ)} {o : OpenHeader σ} (h : Kernel.headerOf prm sp src f q head edges = some o) :
    Counts f q (headerInfo f settled q o) := by
  unfold headerInfo
  cases found : settled.lookup { fn := f.name, pos := q, tag := "header" } with
  | none => exact headerOf_counts h
  | some info => exact counts _ (lookup_mem found)

/-! ## The lists of acts of the program's code -/

/-- A list of acts of one function's part of the code, with its point and the
state before it. -/
def PartList (R : Reader) (src : SourceProgram) (f : SourceFn)
    (x : SPt × Option (State (R.setting src)) × List (Act (R.setting src))) : Prop :=
  (∃ t ∈ (partOf R src f).table, x ∈ entryLists (R.symbolic src) (R.derives src) t.2) ∨
  (∃ n ∈ (partOf R src f).nexts, ∃ y ∈ n.2, x = (y.1, stateAt (R.symbolic src) (R.derives src) y.1, y.2)) ∨
  ∃ s ∈ (partOf R src f).starts, x = (s.1, stateAt (R.symbolic src) (R.derives src) s.1, s.2.1)

theorem transfers_parts (R : Reader) (src : SourceProgram)
    {x : SPt × Option (State (R.setting src)) × List (Act (R.setting src))}
    (h : x ∈ (R.symbolic src).transfers (R.derives src)) : ∃ f ∈ (R.source src).fns, PartList R src f x := by
  have starts : (R.symbolic src).starts = (R.source src).fns.flatMap fun f => (partOf R src f).starts := by
    change ((R.source src).fns.map (partOf R src)).flatMap (·.starts) = _
    rw [List.flatMap_map]
  unfold SrcCode.transfers at h
  dsimp only at h
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨t, ht, hx⟩ := List.mem_flatMap.1 h
      rw [symbolic_table] at ht
      obtain ⟨f, hf, ht⟩ := List.mem_flatMap.1 ht
      refine ⟨f, hf, .inl ⟨t, ht, ?_⟩⟩
      obtain ⟨q, into⟩ := t
      cases into <;> exact hx
    · obtain ⟨n, hn, hx⟩ := List.mem_flatMap.1 h
      rw [symbolic_nexts] at hn
      obtain ⟨f, hf, hn⟩ := List.mem_flatMap.1 hn
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact ⟨f, hf, .inr (.inl ⟨n, hn, y, hy, rfl⟩)⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
    rw [starts] at hs
    obtain ⟨f, hf, hs⟩ := List.mem_flatMap.1 hs
    exact ⟨f, hf, .inr (.inr ⟨s, hs, rfl⟩)⟩

end Kernel.DescribeProof.RootTypes

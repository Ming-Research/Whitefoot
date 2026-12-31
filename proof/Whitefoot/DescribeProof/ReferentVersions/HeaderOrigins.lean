module

public import Whitefoot.DescribeProof.RootTypes.Placed
public import Whitefoot.DescribeProof.RootTypes.Names
public import Whitefoot.DescribeProof.ClauseReads.RootsSites
public import Whitefoot.DescribeProof.ClauseReads.RootsCounter

/-! # Which writes can give a loop a partial overlay (#2263) -/

@[expose] public section


namespace Kernel.ReferentVersions.HeaderOrigins

open DescribeProof DescribeProof.Formed

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
  {f : SourceFn} {q : SPos} {o : OpenHeader σ} {c : FnCode σ}

/-- An unresolved target and the counter update both contribute whole roots. -/
private theorem whole {head : SourcePt} {edges : List (SymEdge σ)}
    (opened : Kernel.headerOf prm sp src f q head edges = some o) :
    (∀ w ∈ o.anywhere, w.2.whole = true) ∧ (∀ w ∈ o.info.writes, w.2.whole = true) := by
  unfold Kernel.headerOf at opened
  split at opened
  · dsimp only at opened
    split at opened
    · cases opened
      constructor
      · intro w hw
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw
        rfl
      · intro w hw
        cases hw
    · split at opened
      · split at opened
        · cases opened
          constructor
          · intro w hw
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw
            rfl
          · intro w hw
            dsimp only at hw
            split at hw
            · cases List.mem_singleton.mp hw
              rfl
            · cases hw
        · cases opened
      · cases opened
  · cases opened

/-- The lookup of the input and the location calculation use the very
same list of summaries as the last round of settlement. -/
def resolve (c : FnCode σ) (hs : List (SPt × HeaderInfo))
    (input : SPt × List (Act σ)) (ref : String) (row : RowRegion) :
    Option (List (String × ChangedPlace)) := do
  let st ← ((c.statesWith hs).lookup input.1).map (·.applyAll input.2)
  guard (st.placesKnown (st.canon ref))
  (FnCode.locations hs st (st.canon ref)).mapM (·.changed row)

/-- The actual final list of summaries, before writes are resolved.
The bound is the one used by the function whose table supplied the header. -/
def FinalRound (c : FnCode σ) (s : Nat) (hs : List (SPt × HeaderInfo)) : Prop :=
  let start := c.headers.map fun (H, o) => (H, o.header fun _ _ _ => none)
  let k := (c.headers.map (·.2.holders.length)).sum
  let bound := k * s * (s * (k * s + 1) + 3) + 1
  FnCode.settle.go c start bound (k + 1) [] = some hs ∧ c.undescribed hs = []

theorem FinalRound.unique {s : Nat} {left right : List (SPt × HeaderInfo)}
    (a : FinalRound c s left) (b : FinalRound c s right) : left = right :=
  Option.some.inj (a.1.symm.trans b.1)

private theorem location_of_change {row : RowRegion} :
    ∀ {ls : List HeaderLoc} {ps : List (String × ChangedPlace)},
      ls.mapM (·.changed row) = some ps → ∀ w ∈ ps, ∃ l ∈ ls, l.changed row = some w
  | [], _, eq, _, mem => by cases eq; cases mem
  | l :: ls, _, eq, w, mem => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at eq
    obtain ⟨_, first, _, rest, rfl⟩ := eq
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨l, List.mem_cons_self, first⟩
    obtain ⟨loc, member, hit⟩ := location_of_change rest w tail
    exact ⟨loc, List.mem_cons_of_mem _ member, hit⟩

private theorem exact_path {l : HeaderLoc} {row : RowRegion} {w : String × ChangedPlace}
    (hit : l.changed row = some w) (plain : l.cover = false) :
    l.storage.anyOffsets <+: w.2.known := by
  unfold HeaderLoc.changed at hit
  simp only [plain, Bool.false_eq_true, ↓reduceIte] at hit
  obtain ⟨place, selected, rfl⟩ := Option.map_eq_some_iff.mp hit
  suffices ∃ tail, place.path = l.storage ++ tail ∧ place.above = none by
    obtain ⟨tail, path, above⟩ := this
    refine ⟨tail.anyOffsets, ?_⟩
    simp [ChangedPlace.known, above, path, SPath.anyOffsets]
  unfold ReferentPlace.changed at selected
  split at selected
  · cases selected
    exact ⟨[.index "*"], rfl, rfl⟩
  · unfold RowRegion.changed at selected
    split at selected
    · cases selected
      exact ⟨row.path ++ row.suffix, (List.append_assoc ..), rfl⟩
    · split at selected
      · cases selected
        exact ⟨row.path, rfl, rfl⟩
      · cases selected
    · cases selected
      exact ⟨row.path ++ (.index "*" :: row.suffix), (List.append_assoc ..), rfl⟩

/-- The change uses a location of this reference after this input's
acts. An unknown-depth location keeps its own known storage prefix. -/
def Located (c : FnCode σ) (hs : List (SPt × HeaderInfo)) (input : SPt × List (Act σ))
    (ref : String) (row : RowRegion) (w : String × ChangedPlace) : Prop :=
  ∃ st, (c.statesWith hs).lookup input.1 = some st ∧
    let after := st.applyAll input.2
    after.placesKnown (after.canon ref) = true ∧
    ∃ l ∈ FnCode.locations hs after (after.canon ref), l.changed row = some w ∧
      l.root = w.1 ∧ (l.cover = true → w.2.known = l.storage) ∧
      (l.cover = false → l.storage.anyOffsets <+: w.2.known)

theorem located {hs : List (SPt × HeaderInfo)} {input : SPt × List (Act σ)}
    {ref : String} {row : RowRegion} {ps : List (String × ChangedPlace)} {w : String × ChangedPlace}
    (found : resolve c hs input ref row = some ps) (mem : w ∈ ps) :
    Located c hs input ref row w := by
  unfold resolve at found
  obtain ⟨after, lookup, check⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨st, atInput, rfl⟩ := Option.map_eq_some_iff.mp lookup
  obtain ⟨known, changes⟩ := RootTypes.guarded check
  obtain ⟨l, member, changed⟩ := location_of_change changes w mem
  refine ⟨st, atInput, known, l, member, changed, ?_⟩
  have exactPrefix := exact_path changed
  unfold HeaderLoc.changed at changed
  dsimp only at changed
  obtain ⟨place, _, rfl⟩ := Option.map_eq_some_iff.mp changed
  refine ⟨rfl, fun cover => ?_, exactPrefix⟩
  simp only [cover, ↓reduceIte, ChangedPlace.belowAny]
  split <;> rfl

/-- Each partial write retains its root and place. A through-write
also retains its argument, row, input and successful resolution. -/
def Origin (c : FnCode σ) (s : Nat) (o : OpenHeader σ) (w : String × ChangedPlace) : Prop :=
  HeaderWrite.known w.1 w.2 ∈ o.written ∨
    ∃ input ref row hs ps, HeaderWrite.through input ref row ∈ o.written ∧
      FinalRound c s hs ∧ resolve c hs input ref row = some ps ∧ w ∈ ps ∧ Located c hs input ref row w

private theorem from_open {s : Nat} {head : SourcePt} {edges : List (SymEdge σ)}
    (opened : Kernel.headerOf prm sp src f q head edges = some o)
    (get : SPt × List (Act σ) → String → RowRegion → Option (List (String × ChangedPlace)))
    (ok : ∀ i x row ps, get i x row = some ps → ∃ hs, FinalRound c s hs ∧ resolve c hs i x row = some ps)
    {w : String × ChangedPlace} (mem : w ∈ (o.header get).writes) (part : w.2.whole = false) :
    Origin c s o w := by
  have off : w ∉ o.anywhere := fun hw => Bool.false_ne_true (part.symm.trans ((whole opened).1 w hw))
  unfold OpenHeader.header at mem
  rcases List.mem_append.mp mem with inScope | base
  · obtain ⟨write, listed, hit⟩ := List.mem_flatMap.mp
      (List.mem_eraseDups.mp (List.mem_filter.mp inScope).1)
    cases write with
    | known r p =>
      cases List.mem_singleton.mp hit
      exact .inl listed
    | anywhere => exact False.elim (off hit)
    | through i x row =>
      change w ∈ (get i x row).getD o.anywhere at hit
      cases found : get i x row with
      | none => rw [found] at hit; exact False.elim (off hit)
      | some ps =>
        rw [found] at hit
        obtain ⟨hs, finalRound, actual⟩ := ok i x row ps found
        exact .inr ⟨i, x, row, hs, ps, listed, finalRound, actual, hit, located actual hit⟩
  · exact False.elim (Bool.false_ne_true (part.symm.trans ((whole opened).2 w base)))

/-- Settlement never changes the writes until the final resolution. -/
def Initial (c : FnCode σ) (hs : List (SPt × HeaderInfo)) : Prop :=
  ∀ x ∈ hs, ∃ o, (x.1, o) ∈ c.headers ∧ x.2.name = o.info.name ∧
    x.2.writes = (o.header fun _ _ _ => none).writes

private theorem rounds (gone : List (SPt × String)) :
    ∀ n hs result, Initial c hs → c.rounds gone n hs = some result → Initial c result
  | 0, _, _, _, eq => by cases eq
  | n + 1, hs, result, first, eq => by
    unfold FnCode.rounds at eq
    dsimp only at eq
    split at eq
    · cases eq
      exact first
    · refine rounds gone n _ result ?_ eq
      intro x hx
      unfold FnCode.joinRound at hx
      dsimp only at hx
      obtain ⟨⟨H, h⟩, mem, rfl⟩ := List.mem_map.mp hx
      exact first (H, h) mem

private theorem settling {start : List (SPt × HeaderInfo)} (first : Initial c start) (bound : Nat) :
    ∀ n gone hs, FnCode.settle.go c start bound n gone = some hs → Initial c hs ∧ c.undescribed hs = []
  | 0, _, _, eq => by cases eq
  | n + 1, gone, hs, eq => by
    unfold FnCode.settle.go at eq
    obtain ⟨_, done, eq⟩ := Option.bind_eq_some_iff.mp eq
    split at eq
    · rename_i empty
      cases eq
      exact ⟨rounds gone _ _ _ first done, empty⟩
    · exact settling first bound n _ hs eq

def Settled (c : FnCode σ) (s : Nat) (hs : List (SPt × HeaderInfo)) : Prop :=
  ∀ x ∈ hs, ∃ o, (x.1, o) ∈ c.headers ∧
    (x.2.writes = (o.header fun _ _ _ => none).writes ∨
      ∃ prior, FinalRound c s prior ∧ x.2.writes = (o.header (resolve c prior)).writes)

private theorem initial_headers (c : FnCode σ) :
    Initial c (c.headers.map fun (H, o) => (H, o.header fun _ _ _ => none)) := by
  intro x hx
  obtain ⟨⟨H, o⟩, mem, rfl⟩ := List.mem_map.mp hx
  exact ⟨o, mem, rfl, rfl⟩

private theorem settled {s : Nat} {hs : List (SPt × HeaderInfo)} (eq : c.settle s = some hs) :
    Settled c s hs := by
  have first := initial_headers c
  unfold FnCode.settle at eq
  dsimp only at eq
  split at eq
  · cases eq
    intro x hx
    obtain ⟨o, mem, _, same⟩ := first x hx
    exact ⟨o, mem, .inl same⟩
  · obtain ⟨prior, done, rfl⟩ := Option.map_eq_some_iff.mp eq
    obtain ⟨initial, empty⟩ := settling first _ _ _ _ done
    intro x hx
    obtain ⟨⟨H, h⟩, mem, rfl⟩ := List.mem_map.mp hx
    dsimp only
    split
    · rename_i o found
      exact ⟨o, RootTypes.lookup_mem found, .inr ⟨prior, ⟨done, empty⟩, rfl⟩⟩
    · obtain ⟨o, origin, _, same⟩ := initial (H, h) mem
      exact ⟨o, origin, .inl same⟩

private theorem opened_part {hs : List (SPt × HeaderInfo)} {part : HeaderPart σ}
    (found : fnHeaderPart prm sp src f hs q = some part) :
    ∃ head o, Kernel.headerOf prm sp src f q head (liveEdges prm sp src f) = some o ∧
      part.2.2.2.2 = (headerPt f q, o) ∧
      part.2.2.1.2.1 = (hs.lookup (headerPt f q)).getD (o.header fun _ _ _ => none) := by
  unfold fnHeaderPart headerPartOf at found
  dsimp only at found
  split at found
  · rename_i e _ _ _ _ _
    cases opened : Kernel.headerOf prm sp src f q e.dst (liveEdges prm sp src f) with
    | none => rw [opened] at found; cases found
    | some o =>
      rw [opened] at found
      simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at found
      cases found
      exact ⟨e.dst, o, opened, rfl, rfl⟩
  · cases found

private theorem source_part {sig : EntrySig σ} (entry : sp.entry f = some sig)
    {y : SPt} (mem : (y, o) ∈ (buildFn prm sp src f []).headers) :
    ∃ part, fnHeaderPart prm sp src f [] y.pos = some part ∧ part.2.2.2.2 = (y, o) := by
  have headers : (buildFn prm sp src f []).headers =
      ((fnLoops prm sp src f).filterMap (fnHeaderPart prm sp src f [])).map (·.2.2.2.2) := by
    unfold buildFn
    rw [entry]
    rfl
  rw [headers] at mem
  obtain ⟨part, hp, eq⟩ := List.mem_map.mp mem
  obtain ⟨pos, _, found⟩ := List.mem_filterMap.mp hp
  obtain ⟨_, opened, _, atPoint, _⟩ := opened_part found
  have same : (y, o) = (headerPt f pos, opened) := eq.symm.trans atPoint
  cases same
  exact ⟨part, found, atPoint⟩

private theorem source_open {sig : EntrySig σ} (entry : sp.entry f = some sig)
    {y : SPt} (mem : (y, o) ∈ (buildFn prm sp src f []).headers) :
    ∃ head, Kernel.headerOf prm sp src f y.pos head (liveEdges prm sp src f) = some o := by
  obtain ⟨part, found, eq⟩ := source_part entry mem
  obtain ⟨head, _, fromSource, atPoint, _⟩ := opened_part found
  rw [(Prod.mk.inj (eq.symm.trans atPoint)).2]
  exact ⟨head, fromSource⟩

theorem FinalRound.name {sig : EntrySig σ} (entry : sp.entry f = some sig)
    {hs : List (SPt × HeaderInfo)} {s : Nat}
    (round : FinalRound (buildFn prm sp src f []) s hs) {y : SPt} {h : HeaderInfo}
    (mem : (y, h) ∈ hs) (found : (buildFn prm sp src f []).headers.lookup y = some o) :
    h.name = o.info.name := by
  obtain ⟨initial, _⟩ := settling (initial_headers _) _ _ _ _ round.1
  obtain ⟨other, old, name, _⟩ := initial _ mem
  obtain ⟨part, one, left⟩ := source_part entry old
  obtain ⟨part', two, right⟩ := source_part entry (RootTypes.lookup_mem found)
  have eq := Option.some.inj (one.symm.trans two)
  subst part'
  rw [← (Prod.mk.inj (left.symm.trans right)).2]
  exact name

/-- Recover the open header at this same loop position, after table
lookup, deduplication, scope filtering and all summary rounds. -/
theorem partial_write {R : Reader} {program : SourceProgram} (reads : R.Reads program)
    {y e : SPt} {acts : List (Act (R.setting program))} {h : HeaderInfo}
    (into : SymCode.into (R.symbolic program) y = .header e acts h)
    {w : String × ChangedPlace} (mem : w ∈ h.writes) (part : w.2.whole = false) :
    ∃ f ∈ (R.source program).fns, y.fn = f.name ∧ ∃ head o,
      Kernel.headerOf (R.params program) (R.stateParams program) (R.source program) f y.pos head
        (liveEdges (R.params program) (R.stateParams program) (R.source program) f) = some o ∧
      Origin (buildFn (R.params program) (R.stateParams program) (R.source program) f []) (stepBound f) o w := by
  have hm := RootsLive.into_listed reads into (fun eq => by cases eq)
  rw [symbolic_table] at hm
  obtain ⟨f, hf, table⟩ := List.mem_flatMap.mp hm
  obtain ⟨sig, entry, _⟩ := reads.entry f hf
  let build := buildFn (R.params program) (R.stateParams program) (R.source program) f []
  obtain ⟨hs, hsOk, eq⟩ : ∃ hs, Settled build (stepBound f) hs ∧
      (partOf R program f).table =
        (buildFn (R.params program) (R.stateParams program) (R.source program) f hs).table := by
    have empty : Settled build (stepBound f) [] := fun _ hx => by cases hx
    unfold partOf settledFn
    dsimp only
    split
    · exact ⟨[], empty, rfl⟩
    · split
      · rename_i hs done
        exact ⟨hs, settled done, rfl⟩
      · exact ⟨[], empty, rfl⟩
  rw [eq] at table
  obtain ⟨pos, piece, _, found, point, _, _, info⟩ := header_part entry table
  obtain ⟨head, opened, source, _, atPoint⟩ := opened_part found
  subst y
  refine ⟨f, hf, rfl, ?_⟩
  rw [info, atPoint] at mem
  cases lookup : hs.lookup (headerPt f pos) with
  | none =>
    rw [lookup] at mem
    exact ⟨head, opened, source, from_open source (fun _ _ _ => none)
      (fun _ _ _ _ impossible => by cases impossible) mem part⟩
  | some h' =>
    rw [lookup] at mem
    change w ∈ h'.writes at mem
    obtain ⟨o, ho, initial | resolved⟩ := hsOk _ (RootTypes.lookup_mem lookup)
    · obtain ⟨dst, atSource⟩ := source_open entry ho
      change h'.writes = _ at initial
      rw [initial] at mem
      exact ⟨dst, o, atSource, from_open atSource (fun _ _ _ => none)
        (fun _ _ _ _ impossible => by cases impossible) mem part⟩
    · obtain ⟨dst, atSource⟩ := source_open entry ho
      obtain ⟨prior, finalRound, same⟩ := resolved
      change h'.writes = _ at same
      rw [same] at mem
      exact ⟨dst, o, atSource, from_open atSource (resolve build prior)
        (fun _ _ _ _ hit => ⟨prior, finalRound, hit⟩) mem part⟩

/-- Every partial overlay has at least one such source write. -/
theorem partial_root {R : Reader} {program : SourceProgram} (reads : R.Reads program)
    {y e : SPt} {acts : List (Act (R.setting program))} {h : HeaderInfo}
    (into : SymCode.into (R.symbolic program) y = .header e acts h)
    {r : String} (overlay : r ∈ h.overlayRoots)
    (partialOnly : (h.placesOf r).any ChangedPlace.whole = false) :
    ∃ place ∈ h.placesOf r, ∃ f ∈ (R.source program).fns, y.fn = f.name ∧ ∃ head o,
      Kernel.headerOf (R.params program) (R.stateParams program) (R.source program) f y.pos head
        (liveEdges (R.params program) (R.stateParams program) (R.source program) f) = some o ∧
      Origin (buildFn (R.params program) (R.stateParams program) (R.source program) f []) (stepBound f) o (r, place) := by
  obtain ⟨⟨root, place⟩, hw, eq⟩ := List.mem_map.mp (List.mem_eraseDups.mp (List.mem_filter.mp overlay).1)
  change root = r at eq
  subst root
  have listed : place ∈ h.placesOf r :=
    List.mem_map.mpr ⟨(r, place), List.mem_filter.mpr ⟨hw, beq_iff_eq.mpr rfl⟩, rfl⟩
  have part : place.whole = false := by
    apply Bool.eq_false_iff.mpr
    intro full
    exact Bool.false_ne_true (partialOnly.symm.trans (List.any_eq_true.mpr ⟨place, listed, full⟩))
  exact ⟨place, listed, partial_write reads into hw part⟩

end Kernel.ReferentVersions.HeaderOrigins

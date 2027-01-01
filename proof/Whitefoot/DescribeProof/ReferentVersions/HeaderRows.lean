module

public import Whitefoot.DescribeProof.RootTypes.Placed
public import Whitefoot.DescribeProof.ClauseReads.RootsSites
public import Whitefoot.DescribeProof.ClauseReads.RootsCounter
public import Whitefoot.DescribeProof.Expressions.OwnNames
public import Whitefoot.DescribeProof.KnownReferents.Places

/-!
# A parameter a loop's header lists is one the function's row writes (part L8, #2272)

A header lists the places its loop may change (`headerOf`). The referent of a
parameter is in the header's scope only where the function's row has a write
entry for the parameter, and the rounds that settle the headers add summaries
and resolve places, which the same scope restricts. So a listed referent of a
parameter has a write entry in the row (`listed_row`). The entry's region is not
compared with the listed place: this says only which parameters are written.
-/

@[expose] public section


namespace Kernel.ReferentVersions.HeaderRows

open DescribeProof DescribeProof.Formed

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
  {bound : List (String × Owned)} {f : SourceFn} {q : SPos} {o : OpenHeader σ} {c : FnCode σ}

/-- Where the root is the referent of a parameter, the function's row has a write
entry for the parameter. -/
def RowRoot (σ : StateSetting) (f : SourceFn) (r : String) : Prop :=
  ∀ x ∈ f.params, r = referentName x → ∃ row, (x, row) ∈ σ.rowWrites f.name

theorem referent_injective {x y : String} (same : referentName x = referentName y) : x = y := by
  have back := congrArg referentBinding same
  rw [referentBinding_referentName, referentBinding_referentName] at back
  exact Option.some.inj back

/-- A binding of the function is no referent. -/
theorem binding_row (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {r : String}
    (own : BindingRoot f r) : RowRoot σ f r :=
  fun x _ same => absurd same (own.no_referent reads hf x)

/-- A name in scope at a position has the root of a binding of the function. -/
theorem scope_row (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {e : String × String}
    (mem : e ∈ scopeAt f q) : RowRoot σ f e.2 := by
  refine binding_row reads hf ?_
  unfold scopeAt at mem
  rcases KnownReferents.scope_from q f.body [] _ mem with param | ⟨x, p, eq⟩
  · obtain ⟨p, hp, same⟩ := List.mem_map.1 param
    subst same
    exact .inl (List.mem_reverse.1 hp)
  · exact .inr ⟨x, p, eq⟩

/-- A referent the code introduces and the header's scope keeps. -/
theorem static_row (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {p : String × String}
    (mem : p ∈ staticRefs f q)
    (kept : (!f.refParams.contains p.1 || (σ.rowWrites f.name).any (·.1 == p.1)) = true) : RowRoot σ f p.2 := by
  intro x param same
  unfold staticRefs at mem
  rcases List.mem_append.1 mem with mem | mem
  · obtain ⟨y, hy, is⟩ := List.mem_map.1 mem
    subst is
    have e : y = x := referent_injective same
    have here : f.refParams.contains x = true := List.contains_iff_mem.2 (e ▸ hy)
    have kept : (!f.refParams.contains x || (σ.rowWrites f.name).any (·.1 == x)) = true := by
      rw [← e]
      exact kept
    rw [here, Bool.not_true, Bool.false_or] at kept
    obtain ⟨⟨z, row⟩, listed, eq⟩ := List.any_eq_true.1 kept
    have eq : z = x := eq_of_beq eq
    exact ⟨row, eq ▸ listed⟩
  · obtain ⟨at_, _, mem⟩ := List.mem_flatMap.1 mem
    split at mem
    · split at mem
      · obtain ⟨⟨y, _⟩, _, is⟩ := List.mem_map.1 mem
        subst is
        exact absurd (referent_injective same).symm (RootTypes.param_binder reads hf param _ _)
      · cases mem
    · cases mem

/-- What the source gives a header: each root of its scope, and the counted
binder its information lists. -/
theorem opened_rows (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {head : SourcePt}
    {edges : List (SymEdge σ)} (opened : Kernel.headerOf prm sp src f q head edges = some o) :
    (∀ r ∈ o.scope, RowRoot σ f r) ∧ ∀ w ∈ o.info.writes, RowRoot σ f w.1 := by
  have scope : ∀ r ∈ (((scopeAt f q).map (·.2)).filter fun r => !knownReference f r) ++
      ((staticRefs f q).filter fun p =>
        !f.refParams.contains p.1 || (σ.rowWrites f.name).any (·.1 == p.1)).map (·.2), RowRoot σ f r := by
    intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hr).1
      exact scope_row reads hf he
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
      obtain ⟨mem, kept⟩ := List.mem_filter.1 hp
      exact static_row reads hf mem kept
  unfold Kernel.headerOf at opened
  split at opened
  · dsimp only at opened
    split at opened
    · cases opened
      exact ⟨scope, fun w hw => by cases hw⟩
    · split at opened
      · split at opened
        · cases opened
          refine ⟨scope, fun w hw => ?_⟩
          dsimp only at hw
          split at hw
          · cases List.mem_singleton.1 hw
            exact binding_row reads hf (.inr ⟨_, _, rfl⟩)
          · cases hw
        · cases opened
      · cases opened
  · cases opened

/-- Whatever resolves the places, the header lists roots of its scope and its own
binder. -/
theorem header_rows (opened : (∀ r ∈ o.scope, RowRoot σ f r) ∧ ∀ w ∈ o.info.writes, RowRoot σ f w.1)
    (get : SPt × List (Act σ) → String → RowRegion → Option (List (String × ChangedPlace))) :
    ∀ w ∈ (o.header get).writes, RowRoot σ f w.1 := by
  intro w mem
  unfold OpenHeader.header at mem
  rcases List.mem_append.1 mem with inScope | own
  · exact opened.1 _ (List.contains_iff_mem.1 (List.mem_filter.1 inScope).2)
  · exact opened.2 w own

/-! ## The rounds that settle the headers -/

/-- Each header of the list lists only such roots. -/
def AllRows (σ : StateSetting) (f : SourceFn) (hs : List (SPt × HeaderInfo)) : Prop :=
  ∀ x ∈ hs, ∀ w ∈ x.2.writes, RowRoot σ f w.1

/-- What the source gives each header of a code. -/
def OpenRows (f : SourceFn) (c : FnCode σ) : Prop :=
  ∀ x ∈ c.headers, (∀ r ∈ x.2.scope, RowRoot σ f r) ∧ ∀ w ∈ x.2.info.writes, RowRoot σ f w.1

theorem rounds_rows (gone : List (SPt × String)) :
    ∀ (n : Nat) (hs result : List (SPt × HeaderInfo)), AllRows σ f hs → c.rounds gone n hs = some result →
      AllRows σ f result
  | 0, _, _, _, eq => by cases eq
  | n + 1, hs, result, first, eq => by
    unfold FnCode.rounds at eq
    dsimp only at eq
    split at eq
    · cases eq
      exact first
    · refine rounds_rows gone n _ result ?_ eq
      intro x hx
      unfold FnCode.joinRound at hx
      dsimp only at hx
      obtain ⟨⟨H, h⟩, mem, rfl⟩ := List.mem_map.1 hx
      exact first (H, h) mem

theorem go_rows {start : List (SPt × HeaderInfo)} (first : AllRows σ f start) (enough : Nat) :
    ∀ (n : Nat) (gone : List (SPt × String)) (hs : List (SPt × HeaderInfo)),
      FnCode.settle.go c start enough n gone = some hs → AllRows σ f hs
  | 0, _, _, eq => by cases eq
  | n + 1, gone, hs, eq => by
    unfold FnCode.settle.go at eq
    obtain ⟨_, done, eq⟩ := Option.bind_eq_some_iff.1 eq
    split at eq
    · cases eq
      exact rounds_rows gone _ _ _ first done
    · exact go_rows first enough n _ hs eq

theorem settle_rows (opened : OpenRows f c) {n : Nat} {hs : List (SPt × HeaderInfo)}
    (eq : c.settle n = some hs) : AllRows σ f hs := by
  have first : AllRows σ f (c.headers.map fun (H, o) => (H, o.header fun _ _ _ => none)) := by
    intro x hx
    obtain ⟨⟨H, o⟩, mem, rfl⟩ := List.mem_map.1 hx
    exact header_rows (opened _ mem) _
  unfold FnCode.settle at eq
  dsimp only at eq
  split at eq
  · cases eq
    exact first
  · obtain ⟨prior, done, rfl⟩ := Option.map_eq_some_iff.1 eq
    have before := go_rows first _ _ _ _ done
    intro x hx
    obtain ⟨⟨H, h⟩, mem, rfl⟩ := List.mem_map.1 hx
    dsimp only
    split
    · next o found => exact header_rows (opened _ (RootTypes.lookup_mem found)) _
    · exact before (H, h) mem

/-- A header's part has what the source gives the header, and the information the
settled headers have for it, or the first one where they have none. -/
theorem part_open {settled : List (SPt × HeaderInfo)} {part : HeaderPart σ}
    (found : fnHeaderPart prm sp src f settled q = some part) :
    ∃ head, Kernel.headerOf prm sp src f q head (liveEdges prm sp src f) = some part.2.2.2.2.2 ∧
      part.2.2.1.2.1 = (settled.lookup (headerPt f q)).getD (part.2.2.2.2.2.header fun _ _ _ => none) := by
  unfold fnHeaderPart headerPartOf at found
  dsimp only at found
  split at found
  · next e _ _ _ _ _ =>
    cases opened : Kernel.headerOf prm sp src f q e.dst (liveEdges prm sp src f) with
    | none =>
      rw [opened] at found
      cases found
    | some o =>
      rw [opened] at found
      simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at found
      cases found
      exact ⟨e.dst, opened, rfl⟩
  · cases found

/-- The headers of a function's code. -/
theorem built_rows (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) :
    OpenRows f (buildFn prm sp src f []) := by
  cases entry : sp.entry f with
  | none =>
    have none_ : (buildFn prm sp src f []).headers = [] := by
      unfold buildFn
      rw [entry]
    intro x hx
    rw [none_] at hx
    cases hx
  | some sig =>
    have headers : (buildFn prm sp src f []).headers =
        ((fnLoops prm sp src f).filterMap (fnHeaderPart prm sp src f [])).map (·.2.2.2.2) := by
      unfold buildFn
      rw [entry]
      rfl
    intro x hx
    rw [headers] at hx
    obtain ⟨part, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨pos, _, found⟩ := List.mem_filterMap.1 hp
    obtain ⟨_, opened, _⟩ := part_open found
    exact opened_rows reads hf opened

/-! ## The code of a program -/

section Program

variable {R : Reader} {program : SourceProgram}

/-- A parameter whose referent a loop's header lists is one the row of the
header's function writes. -/
theorem listed_row (reads : R.Reads program) {y e : SPt} {acts : List (Act (R.setting program))} {h : HeaderInfo}
    (into : SymCode.into (R.symbolic program) y = .header e acts h) {f : SourceFn}
    (hf : f ∈ (R.source program).fns) (own : y.fn = f.name) {x : String} (param : x ∈ f.params)
    (listed : referentName x ∈ h.writes.map (·.1)) :
    ∃ row, (x, row) ∈ (R.setting program).rowWrites f.name := by
  have hm := RootsLive.into_listed reads into (fun eq => by cases eq)
  rw [symbolic_table] at hm
  obtain ⟨g, hg, table⟩ := List.mem_flatMap.1 hm
  have same : g = f :=
    same_of_nodup_map reads.functionKeys g hg f hf ((part_named R program reads hg _ table).symm.trans own)
  rw [same] at table
  obtain ⟨sig, entry, _⟩ := reads.entry f hf
  have opened : OpenRows f (buildFn (R.params program) (R.stateParams program) (R.source program) f []) :=
    built_rows reads hf
  obtain ⟨hs, rows, eq⟩ : ∃ hs, AllRows (R.setting program) f hs ∧ (partOf R program f).table =
      (buildFn (R.params program) (R.stateParams program) (R.source program) f hs).table := by
    have empty : AllRows (R.setting program) f [] := fun _ hx => by cases hx
    unfold partOf settledFn
    dsimp only
    split
    · exact ⟨[], empty, rfl⟩
    · split
      · next hs done => exact ⟨hs, settle_rows opened done, rfl⟩
      · exact ⟨[], empty, rfl⟩
  rw [eq] at table
  obtain ⟨pos, part, _, found, _, _, _, info⟩ := header_part entry table
  obtain ⟨w, hw, root⟩ := List.mem_map.1 listed
  refine (?_ : RowRoot (R.setting program) f w.1) x param root
  obtain ⟨_, source, first⟩ := part_open found
  rw [info, first] at hw
  cases lookup : hs.lookup (headerPt f pos) with
  | none =>
    rw [lookup] at hw
    exact header_rows (opened_rows reads hf source) _ w hw
  | some h' =>
    rw [lookup] at hw
    exact rows _ (RootTypes.lookup_mem lookup) w hw

/-- The same of a root the header gives a version of its own. -/
theorem overlay_row (reads : R.Reads program) {y e : SPt} {acts : List (Act (R.setting program))} {h : HeaderInfo}
    (into : SymCode.into (R.symbolic program) y = .header e acts h) {f : SourceFn}
    (hf : f ∈ (R.source program).fns) (own : y.fn = f.name) {x : String} (param : x ∈ f.params)
    (listed : referentName x ∈ h.overlayRoots) : ∃ row, (x, row) ∈ (R.setting program).rowWrites f.name :=
  listed_row reads into hf own param (List.mem_eraseDups.1 (List.mem_filter.1 listed).1)

end Program

end Kernel.ReferentVersions.HeaderRows

module

public import Whitefoot.DescribeProof.RootTypes.Placed
public import Whitefoot.SoloTable

/-!
# A function's code entered through its members

A member is judged on the function's code with the headers around it set aside
(`soloCode`). Each entry of that code is the function's own, a header of it that
asks for less, or the first point of a statement that takes the state of another
statement's (`Entered`). A point on the way of an edge keeps its entry
(`EnteredCode.tagged`, `EnteredCode.way`), for no such point is a statement's first
(`edge_points_tagged`, `onWay_tagged`).

Nothing here formalizes a sentence of the specification: it is proof machinery
over the symbolic code.
-/

@[expose] public section


namespace Kernel.DescribeProof.RootTypes

open _root_.Kernel.DescribeProof.Formed

variable {σ : StateSetting}

/-! ## The points on the way of an edge -/

theorem edge_points_tagged {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
    {x : SPt × Into σ SPt} (hx : x ∈ fnPointsOnEdges prm sp src f) : tagClass x.1.tag ≠ 0 := by
  obtain ⟨e, _, t, eq, tag⟩ := point_slot prm sp src f hx
  rw [eq]
  change tagClass t ≠ 0
  rcases chainTag_class tag with h | h <;> (rw [h]; decide)

/-- None of them is a loop's header. -/
theorem edge_points_plain {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
    {sig : EntrySig σ} (entry : sp.entry f = some sig) {x : SPt × Into σ SPt}
    (hx : x ∈ fnPointsOnEdges prm sp src f) (e : SPt) (acts : List (Act σ)) (h : HeaderInfo) :
    x.2 ≠ .header e acts h := by
  intro eq
  rcases assigned_stage entry hx with ⟨_, _, _, _, _, _, cont⟩ | ⟨a, ha, _, s, _, made, row⟩
  · rw [cont] at eq
    cases eq
  · obtain ⟨_, _, direct | ⟨_, _, _, _, _, shape, _⟩⟩ := stage_slot entry ha made
    · rw [direct] at row
      rw [List.mem_singleton.1 row] at eq
      cases eq
    · rw [shape] at row
      rcases List.mem_cons.1 row with one | row
      · rw [one] at eq
        cases eq
      · rw [List.mem_singleton.1 row] at eq
        cases eq

theorem onWay_tagged {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
    {settled : List (SPt × HeaderInfo)} {sig : EntrySig σ} (entry : sp.entry f = some sig) :
    ∀ x ∈ (buildFn prm sp src f settled).table, OnWay x.2 → tagClass x.1.tag ≠ 0 := by
  have walked : ∀ (base : SPt) (label : String) (passed : List Passed),
      (∀ n : Nat, tagClass s!"{label} invariant {n}" ≠ 0) →
      ∀ y ∈ (passChain (σ := σ) f (sp.localInvariant f) base label (base, []) passed 0 []).1, tagClass y.1.tag ≠ 0 := by
    intro base label passed other y hy
    obtain ⟨new, list, keys, _⟩ := passChain_facts (σ := σ) f (sp.localInvariant f) base label passed (base, []) 0 []
    rw [list, List.nil_append] at hy
    obtain ⟨n, _, eq⟩ := keys _ hy
    rw [eq]
    exact other n
  intro x hx way
  rw [buildFn_table prm sp src f settled entry] at hx
  rcases List.mem_append.1 hx with hx | hx
  rcases List.mem_append.1 hx with hx | hx
  rcases List.mem_append.1 hx with hx | hx
  rcases List.mem_append.1 hx with hx | hx
  · -- The entry's points.
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_cons.1 hx with eq | hx
      · subst eq
        exact (way : False).elim
      · exact walked { fn := f.name, pos := [], tag := "entry" } "entry" (entryWith f).2
          (fun n h => absurd ((tagClass_entryInvariant n).symm.trans h) (by decide)) x hx
    · have eq := List.mem_singleton.1 hx
      subst eq
      exact (way : False).elim
  · -- The points of the chains.
    exact edge_points_tagged hx
  · -- A header's points.
    obtain ⟨part, hp, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨q, hq, found⟩ := List.mem_filterMap.1 hp
    obtain ⟨e, he, _, _, rest, o, _, shape, _⟩ := headerPart_shape prm sp src f settled found
    rw [shape] at hx
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_cons.1 hx with eq | hx
      · subst eq
        exact (way : False).elim
      · exact walked { fn := f.name, pos := q, tag := "header" } "header" rest
          (fun n h => absurd ((tagClass_headerInvariant n).symm.trans h) (by decide)) x hx
    · have eq := List.mem_singleton.1 hx
      subst eq
      exact (way : False).elim
  · -- A point that is no header's.
    obtain ⟨r, hr, eq⟩ := List.mem_map.1 hx
    obtain ⟨t, _, is⟩ := List.mem_filterMap.1 hr
    subst eq
    rcases joined_shape prm sp src f is with ⟨_, _, _, _, one⟩ | ⟨_, _, _, one, _⟩
    · rw [one] at way
      exact (way : False).elim
    · rw [one] at way
      exact (way : False).elim
  · -- The ends of the activations.
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨e, _, found⟩ := List.mem_filterMap.1 hr
    unfold SymEdge.exitPoints at found
    cases ex : e.exit with
    | none => simp [ex] at found
    | some v =>
      simp only [ex, Option.map_some, Option.some.injEq] at found
      subst found
      cases called : e.call with
      | none =>
        simp only [called, List.mem_singleton] at hx
        subst hx
        exact (way : False).elim
      | some call =>
        simp only [called, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with eq | eq
        · subst eq
          change tagClass s!"call {e.k}" ≠ 0
          rw [tagClass_call]
          decide
        · subst eq
          exact (way : False).elim

/-! ## The entries of the code -/

/-- An entry of a function's code entered through members, by the table `T` of
the function's own. -/
inductive Entered (T : List (SPt × Into σ SPt)) (fn : String) : SPt × Into σ SPt → Prop
  | same {t} : t ∈ T → Entered T fn t
  | header {p e : SPt} {acts : List (Act σ)} {h h' : HeaderInfo} : (p, Into.header e acts h) ∈ T →
      Lighter h' h → Entered T fn (p, .header e acts h')
  | redirect (here first : SPos) : Entered T fn ({ fn, pos := here }, .step { fn, pos := first } [])

/-- A code each entry of which is such an entry, at the points of the function's
own, with no other next-header input. -/
structure EnteredCode (T : List (SPt × Into σ SPt)) (N : List (SPt × List (SPt × List (Act σ))))
    (A : List (SPt × List (Act σ) × CallInfo σ)) (fn : String) (c : SrcCode σ) : Prop where
  keys : c.table.map (·.1) = T.map (·.1)
  each : ∀ t ∈ c.table, Entered T fn t
  nexts : ∀ n ∈ c.nexts, n ∈ N
  starts : c.starts = A

variable {T : List (SPt × Into σ SPt)} {N : List (SPt × List (SPt × List (Act σ)))}
  {A : List (SPt × List (Act σ) × CallInfo σ)} {fn : String} {c : SrcCode σ}

theorem EnteredCode.edit (h : EnteredCode T N A fn c) {c' : SrcCode σ} (F : SPt × Into σ SPt → SPt × Into σ SPt)
    (table : c'.table = c.table.map F) (nexts : ∀ n ∈ c'.nexts, n ∈ c.nexts) (starts : c'.starts = c.starts)
    (key : ∀ x, (F x).1 = x.1) (keep : ∀ x, Entered T fn x → Entered T fn (F x)) : EnteredCode T N A fn c' := by
  refine ⟨?_, fun t ht => ?_, fun n hn => h.nexts n (nexts n hn), starts.trans h.starts⟩
  · rw [table, List.map_map, ← h.keys]
    exact List.map_congr_left fun x _ => key x
  · rw [table] at ht
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
    exact keep x (h.each x hx)

theorem EnteredCode.code (h : EnteredCode T N A fn c) (m : SoloMember) : EnteredCode T N A fn (m.code fn c) := by
  cases m with
  | statement first here =>
    simp only [SoloMember.code]
    split
    · exact h
    · refine h.edit _ rfl (fun _ mem => mem) rfl (fun ⟨_, _⟩ => rfl) fun ⟨p, i⟩ old => ?_
      dsimp only
      split
      · rename_i same
        rw [eq_of_beq same]
        exact .redirect here first
      · exact old
  | iteration loop =>
    simp only [SoloMember.code]
    refine h.edit _ rfl (fun _ mem => (List.mem_filter.1 mem).1) rfl (fun ⟨_, _⟩ => rfl) fun ⟨p, i⟩ old => ?_
    cases old with
    | same mem =>
      cases i with
      | header e acts info =>
        dsimp only
        split
        · exact .header mem ⟨rfl, fun _ h => absurd h List.not_mem_nil,
          fun _ h => absurd h List.not_mem_nil⟩
        · exact .same mem
      | _ => exact .same mem
    | header mem count =>
      dsimp only
      split
      · exact .header mem ⟨count.counted, fun _ h => absurd h List.not_mem_nil,
          fun _ h => absurd h List.not_mem_nil⟩
      · exact .header mem count
    | redirect here first => exact .redirect here first

theorem EnteredCode.without (h : EnteredCode T N A fn c) (dropped : List (SPt × Nat)) :
    EnteredCode T N A fn (c.without dropped) := by
  unfold SrcCode.without
  split
  · exact h
  · refine h.edit _ rfl (fun _ mem => mem) rfl (fun ⟨_, _⟩ => rfl) fun ⟨p, i⟩ old => ?_
    cases old with
    | same mem =>
      cases i with
      | header e acts info => exact .header mem ⟨rfl, fun _ h => h, fun _ h => h⟩
      | _ => exact .same mem
    | header mem count => exact .header mem ⟨count.counted, count.writes, count.summaries⟩
    | redirect here first => exact .redirect here first

private theorem into_some {p : SPt} {x : SPt × Into σ SPt} (found : c.table.find? (·.1 == p) = some x) :
    SymCode.into c p = x.2 := by
  change ((c.table.find? (·.1 == p)).map (·.2)).getD (.step p []) = _
  rw [found]
  rfl

/-- What a point of the code takes is such an entry. -/
theorem EnteredCode.into (h : EnteredCode T N A fn c) (ordered : SymCode.Ordered c) {p : SPt} (mem : p ∈ c.order) :
    Entered T fn (p, SymCode.into c p) := by
  cases found : c.table.find? (·.1 == p) with
  | none =>
    have into : SymCode.into c p = .step p [] := by
      change ((c.table.find? (·.1 == p)).map (·.2)).getD (.step p []) = _
      rw [found]
      rfl
    obtain ⟨pre, post, eq⟩ := List.append_of_mem mem
    have before : p ∈ pre := ordered.2.1 pre p post eq p (by rw [into]; exact List.mem_singleton.2 rfl)
    have unique : c.order.Nodup := ordered.1
    rw [eq, List.nodup_append] at unique
    exact absurd rfl (unique.2.2 p before p List.mem_cons_self)
  | some x =>
    have at_ : x.1 = p := by simpa using List.find?_some found
    have each := h.each x (List.mem_of_find?_eq_some found)
    rw [into_some found, ← at_]
    exact each

/-- A point with a tag that is no header has the entry the function's own code gives. -/
theorem EnteredCode.tagged (h : EnteredCode T N A fn c) (nodup : (T.map (·.1)).Nodup) {x : SPt × Into σ SPt}
    (hx : x ∈ T) (tag : tagClass x.1.tag ≠ 0) (plain : ∀ e acts info, x.2 ≠ .header e acts info) :
    SymCode.into c x.1 = x.2 := by
  have key : x.1 ∈ c.table.map (·.1) := by
    rw [h.keys]
    exact List.mem_map_of_mem hx
  obtain ⟨y, hy, at_⟩ := List.mem_map.1 key
  cases found : c.table.find? (·.1 == x.1) with
  | none => exact absurd (beq_iff_eq.2 at_) (List.find?_eq_none.1 found y hy)
  | some z =>
    have at_ : z.1 = x.1 := by simpa using List.find?_some found
    have each := h.each z (List.mem_of_find?_eq_some found)
    rw [into_some found]
    cases each with
    | same mem => rw [same_of_nodup_map nodup z mem x hx at_]
    | header mem _ =>
      have eq := same_of_nodup_map nodup _ mem x hx at_
      exact absurd (congrArg Prod.snd eq).symm (plain _ _ _)
    | redirect here first =>
      refine absurd ?_ tag
      rw [← at_]
      exact tagClass_empty

/-- A point on the way of an edge has the entry the function's own code gives. -/
theorem EnteredCode.way (h : EnteredCode T N A fn c) (nodup : (T.map (·.1)).Nodup)
    (tagged : ∀ x ∈ T, OnWay x.2 → tagClass x.1.tag ≠ 0) {x : SPt × Into σ SPt} (hx : x ∈ T) (way : OnWay x.2) :
    SymCode.into c x.1 = x.2 :=
  h.tagged nodup hx (tagged x hx way) fun _ _ _ eq => by
    rw [eq] at way
    exact (way : False).elim

/-- The code a member is judged on is the function's code so entered. -/
theorem solo_entered {src : Source} {prm : RowParams} {f : SourceFn} {T : List (SPt × Into (siteStateSetting src) SPt)}
    {N : List (SPt × List (SPt × List (Act (siteStateSetting src))))}
    {A : List (SPt × List (Act (siteStateSetting src)) × CallInfo (siteStateSetting src))} (ms : List SoloMember)
    (table : (siteSym prm src f).table = T) (nexts : (siteSym prm src f).nexts = N)
    (starts : (siteSym prm src f).starts = A) : EnteredCode T N A f.name (soloCode prm src f ms) := by
  unfold soloCode
  suffices ∀ c : SrcCode (siteStateSetting src), EnteredCode T N A f.name c →
      EnteredCode T N A f.name (ms.foldl (enterAlone src f.name) c) from
    this _ ⟨by rw [table], fun t ht => .same (table ▸ ht), fun n hn => nexts ▸ hn, starts⟩
  induction ms with
  | nil => exact fun _ h => h
  | cons m ms ih =>
    intro c h
    exact ih _ (SoloTable.enterAlone_cases (EnteredCode T N A f.name) (h.code m) fun d => (h.code m).without d)

end Kernel.DescribeProof.RootTypes

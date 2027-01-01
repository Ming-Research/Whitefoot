module

public import Whitefoot.DescribeProof.Headers.Records
public import Whitefoot.SafetyProof.MemberPoints

/-!
# The body of a loop in the code of a site's member [STATE-5, PAR-1]

The code a member is judged on is the function's own, entered through the member
and those around it. So it comes to a point in the body of a loop from the body
or from the loop's header (`member_body_edge`), and back to the header from the
body alone (`member_next_edge`), where no member enters at a statement of that
body (`Clear`): a run's later statement has the state of the run's first.

Then each state of the body has what the state entering the loop has
(`body_carries`), in the site's own steps, and a join of the body is none that
the entering state names (`Carries.fresh`).
-/

@[expose] public section


namespace Kernel.SiteEdges

open StateProof StateProof.SourceEdges StateProof.Extend DescribeProof.Formed SiteSteps
open DescribeProof.RootTypes (Lighter)

section Table

variable {σ : StateSetting}

/-- An entry of a code that is the function's own, but for what its header writes. -/
def OwnEntry (T : List (SPt × Into σ SPt)) (t : SPt × Into σ SPt) : Prop :=
  t ∈ T ∨ ∃ e acts h h', t.2 = .header e acts h' ∧ (t.1, Into.header e acts h) ∈ T ∧ Lighter h' h

variable {T : List (SPt × Into σ SPt)} {y : SPt}

theorem OwnEntry.lighten {e : SPt} {acts : List (Act σ)} {h h' : HeaderInfo} (own : OwnEntry T (y, .header e acts h))
    (light : Lighter h' h) : OwnEntry T (y, .header e acts h') := by
  rcases own with mem | ⟨e0, acts0, g, g', eq, mem, less⟩
  · exact .inr ⟨e, acts, h, h', rfl, mem, light⟩
  · have eq : (Into.header e acts h : Into σ SPt) = .header e0 acts0 g' := eq
    cases eq
    exact .inr ⟨e, acts, g, h', rfl, mem, light.trans less⟩

/-- The lists of acts of such an entry are the function's own. -/
theorem OwnEntry.takes_own {i : Into σ SPt} (own : OwnEntry T (y, i)) :
    ∃ i', (y, i') ∈ T ∧ takes i' = i.edges := by
  have same : ∀ i : Into σ SPt, takes i = i.edges := fun i => by cases i <;> rfl
  rcases own with mem | ⟨e, acts, h, h', eq, mem, _⟩
  · exact ⟨i, mem, same i⟩
  · have eq : i = .header e acts h' := eq
    subst eq
    exact ⟨_, mem, rfl⟩

/-- A later statement of a run, entered from where the run is. -/
def Later (fn : String) (ms : List SoloMember) (t : SPt × Into σ SPt) : Prop :=
  ∃ first here, SoloMember.statement first here ∈ ms ∧ first ≠ here ∧
    t = ({ fn := fn, pos := here }, .step { fn := fn, pos := first } [])

/-- An entry of the code of a member: the function's own, or a later statement's. -/
abbrev CodeEntry (T : List (SPt × Into σ SPt)) (fn : String) (ms : List SoloMember) (t : SPt × Into σ SPt) : Prop :=
  OwnEntry T t ∨ Later fn ms t

variable {fn : String} {ms : List SoloMember}

theorem entry_code {c : SrcCode σ} (h : ∀ t ∈ c.table, CodeEntry T fn ms t) {m : SoloMember} (among : m ∈ ms) :
    ∀ t ∈ (m.code fn c).table, CodeEntry T fn ms t := by
  cases m with
  | statement first here =>
    simp only [SoloMember.code]
    split
    · exact h
    · rename_i other
      intro t mem
      obtain ⟨⟨p, i⟩, there, rfl⟩ := List.mem_map.1 mem
      dsimp only
      split
      · rename_i same
        rw [eq_of_beq same]
        exact .inr ⟨first, here, among, fun eq => other (beq_iff_eq.2 eq), rfl⟩
      · exact h (p, i) there
  | iteration loop =>
    simp only [SoloMember.code]
    intro t mem
    obtain ⟨⟨p, i⟩, there, rfl⟩ := List.mem_map.1 mem
    have old := h (p, i) there
    cases i with
    | header e acts info =>
      dsimp only
      split
      · rcases old with own | ⟨_, _, _, _, eq⟩
        · exact .inl (own.lighten ⟨rfl, fun _ mem => (List.not_mem_nil mem).elim,
            fun _ mem => (List.not_mem_nil mem).elim⟩)
        · cases eq
      · exact old
    | _ => exact old

theorem entry_without {c : SrcCode σ} (h : ∀ t ∈ c.table, CodeEntry T fn ms t) (dropped : List (SPt × Nat)) :
    ∀ t ∈ (c.without dropped).table, CodeEntry T fn ms t := by
  unfold SrcCode.without
  split
  · exact h
  · intro t mem
    obtain ⟨⟨p, i⟩, there, rfl⟩ := List.mem_map.1 mem
    have old := h (p, i) there
    cases i with
    | header e acts info =>
      rcases old with own | ⟨_, _, _, _, eq⟩
      · exact .inl (own.lighten ⟨rfl, fun _ mem => mem, fun _ mem => mem⟩)
      · cases eq
    | _ => exact old

end Table

variable {prm : RowParams} {src : Source} {f : SourceFn} {ms : List SoloMember}

/-- The points of the body of the loop with the header `q`. -/
abbrev BodyOf (prm : RowParams) (src : Source) (f : SourceFn) (q x : SPt) : Prop :=
  InPart prm (siteStateParams src prm) src f q x

/-- No member is entered at a later statement of a run in the loop's body. -/
def Clear (fn : String) (ms : List SoloMember) (q : SPt) : Prop :=
  ∀ first here, SoloMember.statement first here ∈ ms → first ≠ here → ¬ InLoop q { fn := fn, pos := here }

/-- Every entry of the code of a member is such an entry. -/
theorem solo_each : ∀ t ∈ (soloCode prm src f ms).table, CodeEntry (siteSym prm src f).table f.name ms t := by
  unfold soloCode
  suffices ∀ (ns : List SoloMember) (c : SrcCode (siteStateSetting src)), (∀ m ∈ ns, m ∈ ms) →
      (∀ t ∈ c.table, CodeEntry (siteSym prm src f).table f.name ms t) →
        ∀ t ∈ (ns.foldl (enterAlone src f.name) c).table, CodeEntry (siteSym prm src f).table f.name ms t from
    this ms _ (fun _ mem => mem) fun _ mem => .inl (.inl mem)
  intro ns
  induction ns with
  | nil => exact fun _ _ h => h
  | cons m ns ih =>
    intro c among h
    have one := entry_code h (among m List.mem_cons_self)
    exact ih _ (fun n mem => among n (List.mem_cons_of_mem _ mem))
      (SoloTable.enterAlone_cases (fun k => ∀ t ∈ k.table, CodeEntry (siteSym prm src f).table f.name ms t) one
        fun d => entry_without one d)

/-- Where no member enters, the entry is the function's own. -/
theorem solo_own {y : SPt} {i : Into (siteStateSetting src) SPt}
    (off : ∀ first here, SoloMember.statement first here ∈ ms → first ≠ here → y ≠ { fn := f.name, pos := here })
    (mem : (y, i) ∈ (soloCode prm src f ms).table) : OwnEntry (siteSym prm src f).table (y, i) := by
  rcases solo_each (y, i) mem with own | ⟨first, here, among, ne, eq⟩
  · exact own
  · exact absurd (congrArg Prod.fst eq) (off first here among ne)

/-- What the code has at a point it lists. -/
theorem into_found {σ : StateSetting} {c : SrcCode σ} {y : SPt} {i : Into σ SPt} (into : SymCode.into c y = i)
    (other : i ≠ .step y []) : (y, i) ∈ c.table := by
  have into : ((c.table.find? fun x => x.1 == y).map fun x => x.2).getD (Into.step y [] : Into σ SPt) = i := into
  cases found : c.table.find? fun x => x.1 == y with
  | none =>
    rw [found] at into
    exact absurd into.symm other
  | some x =>
    have at_ : x.1 = y := by simpa using List.find?_some found
    have mem := List.mem_of_find?_eq_some found
    rw [found] at into
    obtain ⟨z, j⟩ := x
    have into : j = i := into
    have at_ : z = y := at_
    rw [← into, ← at_]
    exact mem

theorem site_built (prm : RowParams) (src : Source) (f : SourceFn) : ∃ settled,
    (siteSym prm src f).table = (buildFn prm (siteStateParams src prm) src f settled).table ∧
      (siteSym prm src f).nexts = (buildFn prm (siteStateParams src prm) src f settled).nexts := by
  obtain ⟨settled, table, _, nexts⟩ := settledFn_built prm (siteStateParams src prm) src (stepBound f) f
  exact ⟨settled, table, nexts⟩

/-- A header of the code is at a loop statement of the function. -/
theorem solo_header {q e : SPt} {eacts : List (Act (siteStateSetting src))} {h : HeaderInfo}
    (headed : SymCode.into (soloCode prm src f ms) q = .header e eacts h) :
    ∃ pos settled sig h0, q = headerPt f pos ∧
      (prodAt f.body pos = some "loop_stmt" ∨ prodAt f.body pos = some "for_stmt") ∧
      (siteStateParams src prm).entry f = some sig ∧
      (siteSym prm src f).table = (buildFn prm (siteStateParams src prm) src f settled).table ∧
      (siteSym prm src f).nexts = (buildFn prm (siteStateParams src prm) src f settled).nexts ∧
      (q, Into.header e eacts h0) ∈ (siteSym prm src f).table ∧ Lighter h h0 := by
  have E := DescribeProof.RootTypes.solo_entered (prm := prm) (src := src) (f := f) ms rfl rfl rfl
  have own := E.each _ (into_found headed fun eq => by cases eq)
  obtain ⟨settled, table, nexts⟩ := site_built prm src f
  have known : ∃ h0, (q, Into.header e eacts h0) ∈ (siteSym prm src f).table ∧ Lighter h h0 := by
    cases own with
    | same mem => exact ⟨h, mem, .refl h⟩
    | header mem light => exact ⟨_, mem, light⟩
  obtain ⟨h0, mem, light⟩ := known
  have mem' := mem
  rw [table] at mem'
  cases entry : (siteStateParams src prm).entry f with
  | none =>
    have empty : (buildFn prm (siteStateParams src prm) src f settled).table = [] := by
      unfold buildFn
      simp only [entry]
    rw [empty] at mem'
    cases mem'
  | some sig =>
    obtain ⟨pos, at_, kind⟩ := header_point entry mem'
    exact ⟨pos, settled, sig, h0, at_, kind, rfl, table, nexts, mem, light⟩

theorem solo_next {q p : SPt} {acts : List (Act (siteStateSetting src))}
    (next : (p, acts) ∈ SymCode.nextInputs (soloCode prm src f ms) q) :
    ∃ ins, (q, ins) ∈ (siteSym prm src f).nexts ∧ (p, acts) ∈ ins := by
  have E := DescribeProof.RootTypes.solo_entered (prm := prm) (src := src) (f := f) ms rfl rfl rfl
  have next : (p, acts) ∈ ((soloCode prm src f ms).nexts.lookup q).getD [] := next
  cases found : (soloCode prm src f ms).nexts.lookup q with
  | none =>
    rw [found] at next
    cases next
  | some xs =>
    rw [found] at next
    exact ⟨xs, E.nexts _ (DescribeProof.Formed.mem_of_lookup q xs _ found), next⟩

section Body

variable {q e : SPt} {eacts : List (Act (siteStateSetting src))} {h : HeaderInfo}

/-- **The code comes to a point of a loop's body from the body or from the header.** -/
theorem member_body_edge (headed : SymCode.into (soloCode prm src f ms) q = .header e eacts h)
    (clear : Clear f.name ms q) {p r : SPt} {acts : List (Act (siteStateSetting src))}
    (edge : (p, acts) ∈ (SymCode.into (soloCode prm src f ms) r : Into (siteStateSetting src) SPt).edges ++
      SymCode.nextInputs (soloCode prm src f ms) r)
    (within : BodyOf prm src f q r) : p = q ∨ BodyOf prm src f q p := by
  obtain ⟨pos, settled, sig, _, rfl, kind, entry, table, nexts, _, _⟩ := solo_header headed
  rcases List.mem_append.1 edge with edge | edge
  · by_cases unset : SymCode.into (soloCode prm src f ms) r = .step r []
    · rw [unset] at edge
      cases List.mem_singleton.1 edge
      exact .inr within
    · have own := solo_own (prm := prm) (src := src) (f := f) (ms := ms)
        (fun first here mem ne eq => clear first here mem ne (eq ▸ within.1)) (into_found rfl unset)
      obtain ⟨i, mem, same⟩ := own.takes_own
      rw [table] at mem
      exact body_taken entry kind within mem (by rw [same]; exact edge)
  · obtain ⟨ins, mem, taken⟩ := solo_next edge
    rw [nexts] at mem
    exact .inr (body_next entry kind (.inr within.1) mem taken).2

/-- **A further iteration comes from the loop's body.** -/
theorem member_next_edge (headed : SymCode.into (soloCode prm src f ms) q = .header e eacts h) {p : SPt}
    {acts : List (Act (siteStateSetting src))} (next : (p, acts) ∈ SymCode.nextInputs (soloCode prm src f ms) q) :
    BodyOf prm src f q p := by
  obtain ⟨pos, settled, sig, _, rfl, kind, entry, _, nexts, _, _⟩ := solo_header headed
  obtain ⟨ins, mem, taken⟩ := solo_next next
  rw [nexts] at mem
  exact (body_next entry kind (.inl rfl) mem taken).2

/-- An activation does not begin in a loop's body. -/
theorem member_entry_outside (headed : SymCode.into (soloCode prm src f ms) q = .header e eacts h) {p : SPt}
    {s : EntrySig (siteStateSetting src)} (enters : SymCode.into (soloCode prm src f ms) p = .entry s) :
    ¬ BodyOf prm src f q p := by
  intro within
  obtain ⟨pos, settled, sig, _, rfl, kind, entry, table, _, _, _⟩ := solo_header headed
  have E := DescribeProof.RootTypes.solo_entered (prm := prm) (src := src) (f := f) ms rfl rfl rfl
  have own := E.each _ (into_found enters fun eq => by cases eq)
  cases own with
  | same mem =>
    rw [table] at mem
    have under : pos <+: p.pos := within.1.2.1
    rw [entry_position entry mem] at under
    have odd := loop_odd kind
    rw [List.prefix_nil.1 under] at odd
    simp at odd

end Body

/-! ## What the states of the body have -/

/-- `T` has the nodes, the facts and the join records of `E`. -/
structure Carries {σ : StateSetting} (E T : State σ) : Prop where
  nodes : ∀ n ∈ E.nodes, n ∈ T.nodes
  records : DescribeProof.Headers.Records E T
  wf : WF T

section Carried

variable {σ : StateSetting} {E T U : State σ}

theorem Carries.refl (w : WF E) : Carries E E := ⟨fun _ mem => mem, .refl E, w⟩

theorem Carries.adds (h : Carries E T) (more : Adds T U) (w : WF U) : Carries E U :=
  ⟨fun n mem => more.nodes n (h.nodes n mem), h.records.adds more, w⟩

/-- A join no state of the body names is none the entering state names. -/
theorem Carries.fresh (h : Carries E T) {j : String} (free : T.namesJoin j = false) : E.namesJoin j = false := by
  cases named : E.namesJoin j with
  | false => rfl
  | true =>
    have still := DescribeProof.Headers.names_join h.nodes h.records named
    rw [free] at still
    cases still

theorem Carries.header (h : Carries E T) (laws : StateLaws σ) (derives : State σ → Obligation → Bool)
    {info : HeaderInfo} {nexts : List (State σ)} (formed : info.formedIn T nexts = true) :
    Carries E (Kernel.header σ derives T info) := by
  have fine := headerOk_of formed
  have values := headerValues_wf laws derives h.wf fine
  have whole := header_wf laws derives values.2
  exact h.adds (((headerSummaries_made laws h.wf fine).rooted.adds.trans values.1).trans whole.1.adds) whole.2

theorem carries_join (laws : StateLaws σ) {j : String} {fork : State σ} {inputs : List (State σ)}
    (formed : joinFormed j fork inputs = true) (each : ∀ s ∈ inputs, Carries E s) :
    Carries E (Kernel.join σ j fork inputs) := by
  have some_ := (JoinStages.joinFormed_parts formed).nonempty
  obtain ⟨wf, extends_⟩ := joinExtends σ laws j fork inputs formed fun s mem => (each s mem).wf.wellFormed
  obtain ⟨⟨i, s⟩, live⟩ := List.exists_mem_of_ne_nil _ (JoinStages.liveInputs_ne some_)
  have place := JoinStages.mem_liveInputs live
  have kept : basisContradictory σ s = false ∨ inputs.all (basisContradictory σ ·) = true := by
    unfold liveInputs at live
    split at live
    · rename_i none_
      refine .inr (List.all_eq_true.2 fun t mem => ?_)
      cases out : basisContradictory σ t with
      | true => rfl
      | false =>
        obtain ⟨k, at_⟩ := List.getElem?_of_mem mem
        have left := JoinStages.mem_joinRemaining.2 ⟨at_, out⟩
        rw [List.isEmpty_iff.1 none_] at left
        cases left
    · exact .inl (JoinStages.mem_joinRemaining.1 live).2
  exact ⟨fun n mem => (extends_ i s place kept).1 n ((each s (List.mem_of_getElem? place)).nodes n mem),
    DescribeProof.Headers.join_records some_ fun s mem => (each s mem).records, wellFormed_iff.1 wf⟩

end Carried

/-- A site's step adds facts alone to what its ordinary act leaves. -/
theorem siteAct_more (laws : StateLaws (siteStateSetting src)) {t : SiteState src} (w : WF t)
    {act : Act (siteStateSetting src)} (ok : (taken t act).formedIn t = true) :
    Adds (t.perform (taken t act)) (siteAct t act) ∧ WF (siteAct t act) := by
  have one := perform_addsWF laws w (taken t act) ok
  have facts := siteAct_adds t act
  obtain ⟨fs, eq⟩ := facts.shape
  exact ⟨⟨fun n mem => by rw [eq]; exact mem, fun x n found => by rw [eq]; exact found, facts.keeps,
    by rw [eq], fun k mem => by rw [eq]; exact mem⟩,
    wellFormed_iff.1 (siteAct_wf one.2.wellFormed (records_formed laws w.wellFormed ok))⟩

/-- The site's steps add to a state and change nothing it has. -/
theorem siteActs_more (laws : StateLaws (siteStateSetting src)) {acts : List (Act (siteStateSetting src))}
    {t : SiteState src} (h : EdgeFormed t acts) (w : WF t) : Adds t (siteActs t acts) := by
  induction acts generalizing t with
  | nil => exact .refl t
  | cons act acts ih =>
    have ok : (taken t act).formedIn t = true := by
      rw [h.ordinary]
      exact h.formed [] act acts rfl
    have one := perform_addsWF laws w (taken t act) ok
    obtain ⟨two, next⟩ := siteAct_more laws w ok
    exact (one.1.trans two).trans (ih h.tail next)

theorem edge_dep {σ : StateSetting} {i : Into σ SPt} {p : SPt} {acts : List (Act σ)} (edge : (p, acts) ∈ i.edges) :
    p ∈ i.deps := by
  cases i with
  | entry sig => cases edge
  | join j fork inputs => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := (·.1)) edge)
  | _ =>
    cases List.mem_singleton.1 edge
    exact List.mem_cons_self

/-- The state at a header the code has, from the state before its entering edge. -/
theorem header_at (laws : StateLaws (siteStateSetting src)) {derive : SiteState src → Obligation → Bool}
    {D : SPt → Prop} (F : PointsFormed (soloCode prm src f ms) derive D) {q e : SPt}
    {eacts : List (Act (siteStateSetting src))} {h : HeaderInfo}
    (headed : SymCode.into (soloCode prm src f ms) q = .header e eacts h) (judged : D q) {est st : SiteState src}
    (at_ : (siteStatesOf (soloCode prm src f ms) derive).lookup e = some est)
    (look : (siteStatesOf (soloCode prm src f ms) derive).lookup q = some st) :
    (siteActs est eacts).WellFormed = true ∧ st = (Kernel.header _ derive (siteActs est eacts) h).readMeasures ∧
      ∃ nexts, h.formedIn (siteActs est eacts) nexts = true := by
  obtain ⟨inside, made, _⟩ := SoloTable.stated_at (soloCode prm src f ms) derive F.listed.once look
  have formed := F.each q inside judged
  rw [headed] at formed made
  have wfE : WF est := siteTable_wf laws (solo_named prm src f ms) F (siteTable_some.2 ⟨formed.1, at_⟩)
  obtain ⟨ok, asked⟩ := formed.2 est at_
  refine ⟨(edge_wf laws ok wfE).wellFormed, ?_, asked⟩
  unfold siteTransfer at made
  obtain ⟨t, ruled, rfl⟩ := Option.map_eq_some_iff.1 made
  unfold siteTransferRule at ruled
  dsimp only at ruled
  obtain ⟨u, arrived, rfl⟩ := Option.map_eq_some_iff.1 ruled
  obtain ⟨s, state, rfl⟩ := Option.map_eq_some_iff.1 arrived
  obtain rfl := Option.some.inj (at_.symm.trans state)
  rfl

/-- **Each state of a loop's body has what a state has that the one at the header has.** -/
theorem body_from (laws : StateLaws (siteStateSetting src)) {derive : SiteState src → Obligation → Bool}
    {D : SPt → Prop} (F : PointsFormed (soloCode prm src f ms) derive D) {q e : SPt}
    {eacts : List (Act (siteStateSetting src))} {h : HeaderInfo}
    (headed : SymCode.into (soloCode prm src f ms) q = .header e eacts h) (clear : Clear f.name ms q)
    (judged : ∀ x, x = q ∨ BodyOf prm src f q x → D x) {B : SiteState src}
    (start : ∀ st, (siteStatesOf (soloCode prm src f ms) derive).lookup q = some st → Carries B st) :
    ∀ x st, (siteStatesOf (soloCode prm src f ms) derive).lookup x = some st → x = q ∨ BodyOf prm src f q x →
      Carries B st := by
  refine stated_induct (c := soloCode prm src f ms) (derive := derive) F.listed.once
    (P := fun x st => x = q ∨ BodyOf prm src f q x → Carries B st) ?_
  intro x st look pre closed old here
  rcases here with rfl | within
  · exact start st look
  obtain ⟨mem, made, _⟩ := SoloTable.stated_at (soloCode prm src f ms) derive F.listed.once look
  have formed := F.each x mem (judged x (.inr within))
  have edges : ∀ y acts s,
      (y, acts) ∈ (SymCode.into (soloCode prm src f ms) x : Into (siteStateSetting src) SPt).edges →
      (siteStatesOf (soloCode prm src f ms) derive).lookup y = some s → EdgeFormed s acts →
        Carries B (siteActs s acts) := by
    intro y acts s edge state ok
    have from_ := member_body_edge headed clear (List.mem_append_left _ edge) within
    have before := old y (closed x (.inl rfl) y (edge_dep edge)) s state from_
    exact before.adds (siteActs_more laws ok before.wf) (edge_wf laws ok before.wf)
  have outside : ∀ sig, (SymCode.into (soloCode prm src f ms) x : Into (siteStateSetting src) SPt) ≠ .entry sig :=
    fun sig enters => member_entry_outside headed enters within
  unfold siteTransfer at made
  obtain ⟨t, ruled, rfl⟩ := Option.map_eq_some_iff.1 made
  suffices raw : Carries B t from
    raw.adds (readMeasures_more laws raw.wf).quiet.adds (readMeasures_more laws raw.wf).wf
  clear made look closed old
  generalize (SymCode.into (soloCode prm src f ms) x : Into (siteStateSetting src) SPt) = i
    at ruled formed edges outside
  unfold siteTransferRule at ruled
  dsimp only at ruled
  cases i with
  | entry sig => exact absurd rfl (outside sig)
  | step y as =>
    obtain ⟨s, state, rfl⟩ := Option.map_eq_some_iff.1 ruled
    exact edges y as s (List.mem_singleton.2 rfl) state (formed.2 s state)
  | header y as g =>
    obtain ⟨u, arrived, rfl⟩ := Option.map_eq_some_iff.1 ruled
    obtain ⟨s, state, rfl⟩ := Option.map_eq_some_iff.1 arrived
    obtain ⟨ok, nexts, asked⟩ := formed.2 s state
    exact (edges y as s (List.mem_singleton.2 rfl) state ok).header laws derive asked
  | invariant y as inv site =>
    obtain ⟨u, arrived, rfl⟩ := Option.map_eq_some_iff.1 ruled
    obtain ⟨s, state, rfl⟩ := Option.map_eq_some_iff.1 arrived
    have base := edges y as s (List.mem_singleton.2 rfl) state (formed.2 s state)
    have stated := DescribeProof.RootTypes.invariant_quiet laws derive base.wf inv site
    exact base.adds stated.1.adds stated.2
  | continuation y before info after =>
    obtain ⟨u, arrived, rfl⟩ := Option.map_eq_some_iff.1 ruled
    obtain ⟨s, state, rfl⟩ := Option.map_eq_some_iff.1 arrived
    obtain ⟨ok, asked, rest⟩ := formed.2 s state
    have base := edges y before s (List.mem_singleton.2 rfl) state ok
    have called := callContinuation_wf laws base.wf asked
    have next := base.adds called.1 called.2
    exact next.adds (siteActs_more laws rest next.wf) (edge_wf laws rest next.wf)
  | join j fork inputs =>
    obtain ⟨fs, atFork, ruled⟩ := Option.bind_eq_some_iff.1 ruled
    obtain ⟨sts, arms, ruled⟩ := Option.bind_eq_some_iff.1 ruled
    cases ruled
    refine carries_join laws (formed.2 fs sts atFork arms).1 (gives_mapM inputs (fun y edge => ?_) sts arms)
    intro u made
    obtain ⟨s, state, rfl⟩ := Option.map_eq_some_iff.1 made
    exact edges y.1 y.2 s edge state ((formed.1 y edge).2 s state)

/-- **Each state of a loop's body has what the state entering the loop has**, and so has the
state at the loop's header. -/
theorem body_carries (laws : StateLaws (siteStateSetting src)) {derive : SiteState src → Obligation → Bool}
    {D : SPt → Prop} (F : PointsFormed (soloCode prm src f ms) derive D) {q e : SPt}
    {eacts : List (Act (siteStateSetting src))} {h : HeaderInfo}
    (headed : SymCode.into (soloCode prm src f ms) q = .header e eacts h) (clear : Clear f.name ms q)
    (judged : ∀ x, x = q ∨ BodyOf prm src f q x → D x)
    {est : SiteState src} (at_ : (siteStatesOf (soloCode prm src f ms) derive).lookup e = some est) :
    ∀ x st, (siteStatesOf (soloCode prm src f ms) derive).lookup x = some st → x = q ∨ BodyOf prm src f q x →
      Carries (siteActs est eacts) st := by
  refine body_from laws F headed clear judged fun st look => ?_
  obtain ⟨wf, same, nexts, formed⟩ := header_at laws F headed (judged q (.inl rfl)) at_ look
  have raw := (Carries.refl (wellFormed_iff.1 wf)).header laws derive formed
  rw [same]
  exact raw.adds (readMeasures_more laws raw.wf).quiet.adds (readMeasures_more laws raw.wf).wf

/-- The input taken at a join is live. Its records and facts need not
survive verbatim, but adding the arm literal preserves every old name. -/
theorem live_input_names {σ : StateSetting} {j x : String} {fork s first J : State σ}
    {inputs : List (State σ)} {i k : Nat} {v : SValuation}
    (take : JoinCovered.Take j fork inputs i k s first J v) (named : s.namesJoin x = true) :
    J.namesJoin x = true := by
  cases free : J.namesJoin x with
  | true => rfl
  | false =>
    have tail : ∀ (t : Took) (c : Cond), condNamesJoin (t :: c) x = false → condNamesJoin c x = false := by
      intro t c h
      simp only [condNamesJoin, List.any_cons, Bool.or_eq_false_iff] at h
      exact h.2
    obtain ⟨records, facts, nodes⟩ := namesJoin_parts free
    rw [take.grows.joins, take.made.joins] at records
    have baseFacts : ∀ f ∈ (JoinCovered.baseOf j fork inputs first).facts, condNamesJoin f.cond x = false := by
      rw [← take.made.facts]
      exact fun f mem => facts f (take.grows.facts.subset mem)
    simp only [State.namesJoin, Bool.or_eq_true, List.any_eq_true] at named
    rcases named with (⟨e, mem, used⟩ | ⟨f, mem, used⟩) | ⟨n, mem, used⟩
    · obtain ⟨c, key, arms⟩ := e
      cases common : (liveInputs σ inputs).all (fun p => p.2.joins.contains (c, key, arms)) with
      | true =>
        have atFirst := List.contains_iff_mem.1 (List.all_eq_true.1 common (k, first) take.live)
        have no := records (c, key, arms) (List.mem_append_left _ (List.mem_cons_of_mem _
          (List.mem_filter.2 ⟨atFirst, common⟩)))
        rcases used with h | h
        · exact Bool.false_ne_true (no.1.symm.trans h)
        · exact Bool.false_ne_true (no.2.symm.trans h)
      | false =>
        have no := records ({ join := j, input := i } :: c, key, arms) (List.mem_append_right _
          (List.mem_flatMap.2 ⟨(i, s), take.taken, List.mem_map.2
            ⟨(c, key, arms), List.mem_filter.2 ⟨mem, congrArg Bool.not common⟩, rfl⟩⟩))
        rcases used with h | h
        · exact Bool.false_ne_true (no.1.symm.trans h)
        · exact Bool.false_ne_true ((tail ⟨j, i⟩ c no.2).symm.trans h)
    · cases common : (liveInputs σ inputs).all (fun p => p.2.facts.any (Fact.same f)) with
      | true =>
        have atFirst := JoinStages.mem_same_fact (List.all_eq_true.1 common (k, first) take.live)
        have no := baseFacts f (List.mem_append_left _ (List.mem_filter.2 ⟨atFirst, common⟩))
        exact Bool.false_ne_true (no.symm.trans used)
      | false =>
        have no := baseFacts { f with cond := { join := j, input := i } :: f.cond } (List.mem_append_right _
          (List.mem_flatMap.2 ⟨(i, s), take.taken, List.mem_map.2
            ⟨f, List.mem_filter.2 ⟨mem, congrArg Bool.not common⟩, rfl⟩⟩))
        exact Bool.false_ne_true ((tail ⟨j, i⟩ f.cond no).symm.trans used)
    · exact Bool.false_ne_true ((nodes n (take.sub n mem)).symm.trans used)

/-- A name used by the actual input is still present after the join and
the final measure reads, even when another input supplied the common facts. -/
theorem joined_names {row : List RowEntry} {alive : String → Prop} {s fork : SiteState src}
    {a : ArrivalAt (siteStateSetting src)} {prior : SValuation → Prop} {v : SValuation}
    {j x : String} {i : Nat} {inputs : List (SiteState src)}
    (rules : SiteRules src) (point : SitePoint row alive s a prior v)
    (formed : joinFormed j fork inputs = true) (wfs : ∀ st ∈ inputs, st.WellFormed = true)
    (input : inputs[i]? = some s) (fresh : s.namesJoin j = false) (named : s.namesJoin x = true) :
    (Kernel.join _ j fork inputs).readMeasures.namesJoin x = true := by
  obtain ⟨facts, forms⟩ := fork_kept formed (List.mem_of_getElem? input)
  obtain ⟨_, _, _, _, _, _, _, _, take⟩ := StateProof.join_input rules.laws formed wfs input fresh facts forms
    point.measured.covered point.measured.holds (constantsInStore_stores point.measured.stores rfl rfl) rules.cells rfl
    point.measured.typed point.measured.carried
  have parts := join_parts_wf rules.laws (wellFormed_iff.1 take.jwf)
  have more := parts.1.adds.trans (readMeasures_more rules.laws parts.2).quiet.adds
  exact DescribeProof.Headers.names_join more.nodes ((DescribeProof.Headers.Records.refl _).adds more)
    (live_input_names take named)

#print axioms live_input_names
#print axioms joined_names

#print axioms member_body_edge
#print axioms body_carries

end Kernel.SiteEdges

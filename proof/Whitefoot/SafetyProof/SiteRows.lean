module

public import Whitefoot.DescribeProof.TransferShapes
public import Whitefoot.DescribeProof.ListedActs
public import Whitefoot.DescribeProof.CallEdges
public import Whitefoot.DescribeProof.RootTypes.Placed
public import Whitefoot.SafetyProof.SiteEdges

/-!
# Every edge of a site's code keeps the formation of its acts [STATE-1, OP-17]

A site's code is a function's own with the headers of the members it is entered
through set aside (`soloCode`). None of this renames an operation or anything
else an act, a join, a header or a call makes, so each operation the code lists
is named by its program point (`solo_named`), and
`siteActs_formed` holds of every edge of the setting (`edge_steps`). At a point
of a member the judgment accepts, the judgment gives what is left to ask
(`judged_steps`).
-/

@[expose] public section


namespace Kernel.SiteEdges

open StateProof StateProof.SourceEdges DescribeProof.Formed DescribeProof.ListedActs

variable {σ : StateSetting}

/-- Every act a code lists has the shape and the names an edge of the source
gives it, and so has what its joins, headers and calls make. -/
structure NamedCode (c : SrcCode σ) : Prop where
  table : ∀ t ∈ c.table, ∀ x ∈ listsOf t.2, Batch x.2
  makes : ∀ t ∈ c.table, TransferNamed t.2
  nexts : ∀ n ∈ c.nexts, ∀ x ∈ n.2, Batch x.2
  starts : ∀ s ∈ c.starts, Batch s.2.1

section Function

variable {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}

theorem shaped_of_edge {x : SPt × List (Act σ)} (h : OfEdge prm sp src f x) : Batch x.2 := by
  intro act mem
  obtain ⟨e, here, _, _, _, made⟩ := h act mem
  obtain ⟨before, after⟩ := symEdges_shaped prm sp src f e.src e here
  rcases made with made | ⟨c, called, made⟩
  · exact before act made
  · exact (after c called).1 act made

theorem built_named (settled : List (SPt × HeaderInfo)) :
    (∀ t ∈ (buildFn prm sp src f settled).table, ∀ x ∈ listsOf t.2, Batch x.2) ∧
      (SettledNamed settled → ∀ t ∈ (buildFn prm sp src f settled).table, TransferNamed t.2) ∧
      (∀ n ∈ (buildFn prm sp src f settled).nexts, ∀ x ∈ n.2, Batch x.2) ∧
        ∀ s ∈ (buildFn prm sp src f settled).starts, Batch s.2.1 := by
  cases entry : sp.entry f with
  | none =>
    have empty : buildFn prm sp src f settled = {} := by
      unfold buildFn
      rw [entry]
    rw [empty]
    exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ _ h => (List.not_mem_nil h).elim,
      fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
  | some sig =>
    obtain ⟨table, nexts, starts⟩ := part_acts (prm := prm) (src := src) (settled := settled) entry
    exact ⟨fun t ht x hx => shaped_of_edge (table t ht x hx), fun named t ht => (built entry t ht).2 named,
      fun n hn x hx => shaped_of_edge (nexts n hn x hx), fun s hs => shaped_of_edge (starts s hs)⟩

theorem settled_named {c : FnCode σ} {settled : List (SPt × HeaderInfo)} {steps : Nat}
    (made : c = buildFn prm sp src f) (h : c.settle steps = some settled) : SettledNamed settled := by
  refine DescribeProof.RootTypes.settle_heads (P := fun _ name counted => HeaderNamed name counted) ?_ h
  subst made
  intro x hx
  obtain ⟨_, opened⟩ := DescribeProof.RootTypes.headers_opened prm sp src f [] x hx
  exact headerOf_named opened

theorem settledFn_makes (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (steps : Nat) (f : SourceFn) :
    ∀ t ∈ (settledFn prm sp src steps f).table, TransferNamed t.2 := by
  have plain : ∀ t ∈ (buildFn prm sp src f).table, TransferNamed t.2 :=
    (built_named (prm := prm) (sp := sp) (src := src) (f := f) []).2.1 fun _ h => by cases h
  unfold settledFn
  dsimp only
  split
  · exact plain
  · split
    · next found => exact (built_named _).2.1 (settled_named rfl found)
    · exact plain

theorem settled_starts (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (steps : Nat) (f : SourceFn) :
    ∃ settled, (settledFn prm sp src steps f).starts = (buildFn prm sp src f settled).starts := by
  unfold settledFn
  dsimp only
  split
  · exact ⟨[], rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨[], rfl⟩

end Function

/-- A table whose entries keep their lists, or lose them, names its acts as before. -/
theorem table_kept {table : List (SPt × Into σ SPt)} (h : ∀ t ∈ table, ∀ x ∈ listsOf t.2, Batch x.2)
    (edit : SPt × Into σ SPt → SPt × Into σ SPt)
    (kept : ∀ t, ∀ x ∈ listsOf (edit t).2, x ∈ listsOf t.2 ∨ x.2 = []) :
    ∀ t ∈ table.map edit, ∀ x ∈ listsOf t.2, Batch x.2 := by
  intro t ht x hx
  obtain ⟨t0, ht0, rfl⟩ := List.mem_map.1 ht
  rcases kept t0 x hx with old | none'
  · exact h t0 ht0 x old
  · rw [none']
    exact batch_nil

theorem makes_kept {table : List (SPt × Into σ SPt)} (h : ∀ t ∈ table, TransferNamed t.2)
    (edit : SPt × Into σ SPt → SPt × Into σ SPt) (kept : ∀ t, TransferNamed t.2 → TransferNamed (edit t).2) :
    ∀ t ∈ table.map edit, TransferNamed t.2 := by
  intro t ht
  obtain ⟨t0, ht0, rfl⟩ := List.mem_map.1 ht
  exact kept t0 (h t0 ht0)

theorem NamedCode.code {c : SrcCode σ} (h : NamedCode c) (m : SoloMember) (fn : String) :
    NamedCode (m.code fn c) := by
  cases m with
  | statement first here =>
    simp only [SoloMember.code]
    split
    · exact h
    · refine ⟨table_kept h.table _ fun ⟨p, i⟩ x hx => ?_, makes_kept h.makes _ fun ⟨p, i⟩ old => ?_,
        h.nexts, h.starts⟩
      · dsimp only at hx
        split at hx
        · obtain rfl := List.mem_singleton.1 hx
          exact .inr rfl
        · exact .inl hx
      · dsimp only
        split
        · exact trivial
        · exact old
  | iteration loop =>
    simp only [SoloMember.code]
    refine ⟨table_kept h.table _ fun ⟨p, i⟩ x hx => .inl ?_, makes_kept h.makes _ fun ⟨p, i⟩ old => ?_,
      fun n hn => h.nexts n (List.mem_filter.1 hn).1, h.starts⟩
    · cases i with
      | header e acts info =>
        dsimp only at hx
        split at hx <;> exact hx
      | _ => exact hx
    · cases i with
      | header e acts info =>
        dsimp only
        split <;> exact old
      | _ => exact old

theorem NamedCode.without {c : SrcCode σ} (h : NamedCode c) (dropped : List (SPt × Nat)) :
    NamedCode (c.without dropped) := by
  unfold SrcCode.without
  split
  · exact h
  · refine ⟨table_kept h.table _ fun ⟨p, i⟩ x hx => .inl ?_, makes_kept h.makes _ fun ⟨p, i⟩ old => ?_,
      h.nexts, h.starts⟩
    · cases i <;> exact hx
    · cases i <;> exact old

theorem withholding_shaped (rows : List String) {act : Act σ} (h : Shaped act) :
    Shaped (act.withholding rows) := by
  unfold Act.withholding
  split
  · split
    · exact ⟨rfl, h.names, trivial⟩
    · exact h
  · exact h

theorem withholding_batch (rows : List String) {acts : List (Act σ)} (h : Batch acts) :
    Batch (acts.map (Act.withholding rows)) := by
  intro act mem
  obtain ⟨a, there, rfl⟩ := List.mem_map.1 mem
  exact withholding_shaped rows (h a there)

/-- An operation withheld keeps the name of its result, and so does a call. -/
theorem NamedCode.withholding {c : SrcCode σ} (h : NamedCode c) (w : Withheld) :
    NamedCode (c.withholding w) := by
  have kept := h.without w.headers
  unfold SrcCode.withholding
  split
  · exact h
  · refine ⟨?_, makes_kept kept.makes _ fun ⟨p, i⟩ old => ?_, ?_, kept.starts⟩
    · intro t ht x hx
      obtain ⟨⟨p, i⟩, ht0, rfl⟩ := List.mem_map.1 ht
      have old := kept.table _ ht0
      cases i with
      | entry => cases hx
      | join j fork inputs =>
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact withholding_batch _ (old y hy)
      | continuation q before info after =>
        rcases List.mem_cons.1 hx with rfl | hx
        · exact withholding_batch _ (old (q, before) List.mem_cons_self)
        · obtain rfl := List.mem_singleton.1 hx
          exact withholding_batch _ (old (q, after) (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)))
      | step q acts =>
        obtain rfl := List.mem_singleton.1 hx
        exact withholding_batch _ (old (q, acts) List.mem_cons_self)
      | header q acts info =>
        obtain rfl := List.mem_singleton.1 hx
        exact withholding_batch _ (old (q, acts) List.mem_cons_self)
      | invariant q acts inv site =>
        obtain rfl := List.mem_singleton.1 hx
        exact withholding_batch _ (old (q, acts) List.mem_cons_self)
    · cases i with
      | continuation q before info after =>
        change Unlike (if _ then info.withoutPosts else info).result
        repeat' split
        all_goals exact old
      | _ => exact old
    · intro n hn x hx
      obtain ⟨n0, hn0, rfl⟩ := List.mem_map.1 hn
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact withholding_batch _ (kept.nexts n0 hn0 y hy)

variable {src : Source} {prm : RowParams} {f : SourceFn}

theorem site_named (prm : RowParams) (src : Source) (f : SourceFn) : NamedCode (siteSym prm src f) := by
  obtain ⟨settled, table, _, nexts⟩ := settledFn_built prm (siteStateParams src prm) src (stepBound f) f
  obtain ⟨settled', starts⟩ := settled_starts prm (siteStateParams src prm) src (stepBound f) f
  refine ⟨fun t ht => ?_, settledFn_makes prm (siteStateParams src prm) src (stepBound f) f, fun n hn => ?_, fun s hs => ?_⟩
  · have ht : t ∈ (settledFn prm (siteStateParams src prm) src (stepBound f) f).table := ht
    rw [table] at ht
    exact (built_named settled).1 t ht
  · have hn : n ∈ (settledFn prm (siteStateParams src prm) src (stepBound f) f).nexts := hn
    rw [nexts] at hn
    exact (built_named settled).2.2.1 n hn
  · have hs : s ∈ (settledFn prm (siteStateParams src prm) src (stepBound f) f).starts := hs
    rw [starts] at hs
    exact (built_named settled').2.2.2 s hs

/-- The code entered through members names what it makes as the source does. -/
theorem solo_named (prm : RowParams) (src : Source) (f : SourceFn) (ms : List SoloMember) :
    NamedCode (soloCode prm src f ms) := by
  unfold soloCode
  suffices ∀ c : SrcCode (siteStateSetting src), NamedCode c → NamedCode (ms.foldl (enterAlone src f.name) c) from
    this _ (site_named prm src f)
  induction ms with
  | nil => exact fun _ h => h
  | cons m ms ih =>
    intro c h
    refine ih _ ?_
    unfold enterAlone
    dsimp only
    split
    · exact h.code m f.name
    · exact (h.code m f.name).without _

variable {c : SrcCode (siteStateSetting src)} {states : List (SPt × SiteState src)}

/-- Every edge the site judges has the shapes and the names of the source's. -/
theorem NamedCode.edge (h : NamedCode c)
    {x : SPt × Option (SiteState src) × List (Act (siteStateSetting src))} (mem : x ∈ siteEdges c states) :
    Batch x.2.2 := by
  unfold siteEdges at mem
  dsimp only at mem
  rcases List.mem_append.1 mem with mem | mem
  · rcases List.mem_append.1 mem with mem | mem
    · obtain ⟨⟨q, into⟩, there, mem⟩ := List.mem_flatMap.1 mem
      have lists := h.table _ there
      rcases List.mem_append.1 mem with mem | mem
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 mem
        refine lists y ?_
        cases into with
        | continuation p before info after => exact List.mem_cons.2 (.inl (List.mem_singleton.1 hy))
        | _ => exact hy
      · cases into with
        | continuation p before info after =>
          obtain rfl := List.mem_singleton.1 mem
          exact lists (p, after) (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
        | _ => cases mem
    · obtain ⟨n, there, mem⟩ := List.mem_flatMap.1 mem
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 mem
      exact h.nexts n there y hy
  · obtain ⟨s, there, rfl⟩ := List.mem_map.1 mem
    exact h.starts s there

/-- An edge into a point of the code is one the site judges, unless it has no act. -/
theorem edge_listed {p q : SPt} {acts : List (Act (siteStateSetting src))}
    (edge : (p, acts) ∈ (SymCode.into c q : Into (siteStateSetting src) SPt).edges ++ SymCode.nextInputs c q) :
    acts = [] ∨ (p, states.lookup p, acts) ∈ siteEdges c states := by
  rcases List.mem_append.1 edge with edge | edge
  · have edge : (p, acts) ∈ Into.edges (σ := siteStateSetting src) (P := SPt)
        (((c.table.find? fun x => x.1 == q).map fun x => x.2).getD (.step q [])) := edge
    cases found : c.table.find? (·.1 == q) with
    | none =>
      rw [found] at edge
      cases List.mem_singleton.1 edge
      exact .inl rfl
    | some x =>
      rw [found] at edge
      refine .inr (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2
        ⟨x, List.mem_of_find?_eq_some found, List.mem_append_left _ (List.mem_map.2 ⟨(p, acts), edge, rfl⟩)⟩)))
  · have edge : (p, acts) ∈ (c.nexts.lookup q).getD [] := edge
    cases found : c.nexts.lookup q with
    | none =>
      rw [found] at edge
      cases edge
    | some xs =>
      rw [found] at edge
      exact .inr (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2
        ⟨(q, xs), DescribeProof.Formed.mem_of_lookup q xs _ found, List.mem_map.2 ⟨(p, acts), edge, rfl⟩⟩)))

/-- What the steps of an edge keep: each act is formed in the state the site
takes it in, that state differs from the ordinary one only in the facts of
the operations, and no operation is withheld. -/
structure Steps (s t : SiteState src) (acts : List (Act (siteStateSetting src))) : Prop where
  formed : ∀ before act after, acts = before ++ act :: after → act.formedIn (siteActs t before) = true
  differ : ∀ before after, acts = before ++ after → FactsDiffer (s.applyAll before) (siteActs t before)
  kept : ∀ before name r args ty after, acts = before ++ .row name r args ty :: after →
    siteRowFaults (siteStateParams src) rowDerives (siteActs t before) r args = []

/-- **Any edge of a site's code.** From a state that differs only in facts from
one the acts are formed from, an edge without a fault is formed step by step. -/
theorem edge_steps {ms : List SoloMember} {p : SPt} {s t : SiteState src} {from_ : Option (SiteState src)}
    {acts : List (Act (siteStateSetting src))} {base : SrcCode (siteStateSetting src)}
    (edge : (p, from_, acts) ∈ siteEdges (soloCode prm src f ms) states)
    (start : FactsDiffer s t) (formed : s.actsFormed acts = true)
    (clean : siteFaults (siteStateParams src prm) (siteDerivationFor src base) (some t) acts = []) :
    Steps s t acts := by
  have kept : ∀ before name r args ty after, acts = before ++ .row name r args ty :: after →
      siteRowFaults (siteStateParams src) rowDerives (siteActs t before) r args = [] :=
    fun _ _ _ _ _ _ at_ => rowKept clean at_
  obtain ⟨each, last⟩ := siteActs_formed start formed kept fun _ _ _ _ mem =>
    ((solo_named prm src f ms).edge edge _ mem).point
  refine ⟨fun before act after eq => (each before act after eq).1, fun before after eq => ?_, kept⟩
  cases after with
  | nil =>
    rw [List.append_nil] at eq
    rw [← eq]
    exact last
  | cons act after => exact (each before act after eq).2

/-- An accepted member's points are formed. -/
theorem formed_of_owes {m : SoloMember} {q : SPt} (ok : m.owesNothing prm src f c = true)
    (mine : m.holds f.name q = true) (inside : q ∈ c.order) :
    SymCode.formedAt c (siteDerives src) (fun p => (siteStatesOf c (siteDerivationFor src c)).lookup p) q = true := by
  refine formed_of_checked inside fun bad => ?_
  have empty := List.isEmpty_iff.mp ok
  unfold SoloMember.unproved at empty
  simp only [List.append_eq_nil_iff] at empty
  have gaps := empty.1.1.2
  unfold SoloMember.gaps at gaps
  have none' := List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp gaps).2
  exact List.eq_nil_iff_forall_not_mem.1 none' q (List.mem_filter.2 ⟨bad, mine⟩)

/-- **An edge between two points of an accepted member.** The judgment gives the
formation and the operations' domains, so the steps ask for nothing else. -/
theorem judged_steps {m : SoloMember} {ms : List SoloMember} {p q : SPt} {t : SiteState src}
    {acts : List (Act (siteStateSetting src))} (ok : m.owesNothing prm src f (soloCode prm src f ms) = true)
    (from_ : m.holds f.name p = true) (to : m.holds f.name q = true) (inside : q ∈ (soloCode prm src f ms).order)
    (edge : (p, acts) ∈ (SymCode.into (soloCode prm src f ms) q : Into (siteStateSetting src) SPt).edges ++
      SymCode.nextInputs (soloCode prm src f ms) q)
    (at_ : (siteStatesOf (soloCode prm src f ms) (siteDerivationFor src (soloCode prm src f ms))).lookup p = some t) :
    Steps t t acts := by
  have formed := edge_formed (formed_of_owes ok to inside) edge at_
  rcases edge_listed (states := siteStatesOf (soloCode prm src f ms)
    (siteDerivationFor src (soloCode prm src f ms))) edge with rfl | listed
  · refine ⟨fun before _ _ eq => ?_, fun before after eq => ?_, fun before _ _ _ _ _ eq => ?_⟩
    · cases before <;> cases eq
    · obtain ⟨rfl, _⟩ := List.append_eq_nil_iff.1 eq.symm
      exact .refl _
    · cases before <;> cases eq
  · rw [at_] at listed
    exact edge_steps listed (.refl _) formed (MemberEntry.cleanEdge ok from_ listed)

#print axioms edge_steps
#print axioms judged_steps

end Kernel.SiteEdges

module

public import Whitefoot.DescribeProof.Headers.Increment
public import Whitefoot.DescribeProof.Headers.Unwritten
public import Whitefoot.SafetyProof.MemberKept

/-!
# A further iteration in a site's member keeps what the header asks [STATE-5, PAR-1]

At the edge back to any loop's header, a run of an accepted member has the roots at
their places, the entry store, the constants and the joins of the last visit; each
binding and referent the header does not list whole has contents where it had them; and
a counted loop's counter is one more than it was, below the upper endpoint
(`member_next`). Nothing here names a loop: what it takes of the run is what
`LoopsKeep` carries and `run_covered` gives, and that the counter holds a value where the
next iteration reads it.
-/

@[expose] public section


namespace Kernel.SiteEdges

open StateProof StateProof.SourceEdges StateProof.Extend StateProof.Iterations DescribeProof.Formed SiteSteps
open DescribeProof.Headers
open DescribeProof.AtomicPoints (Flat)

/-- Each arrival of a loop keeps what its first one had, and the first one's reads. -/
theorem arrival_first {σ : StateSetting} {enter : State σ} {h : HeaderInfo} {nexts : List (State σ)} {input : State σ}
    (rooted : ∀ e ∈ enter.known, ∀ x ∈ e.2.parameter :: e.2.params, ∃ ver, (x, ver) ∈ enter.roots)
    {a : ArrivalAt σ} {v : SValuation} (arrived : HeaderArrival σ enter h nexts input a v) :
    ∃ a0 v0, FromFirst enter h a0 v0 a v ∧ SummaryInputs σ enter enter h v0 a0 ∧
      ReadsHeld σ enter a0 (enter.valueReads h.endpoints) := by
  induction arrived with
  | base a v cov _ _ sums ends => exact ⟨a, v, .first h cov, sums, ends⟩
  | next previous prev a st u v _ _ _ keeps unwritten _ _ _ _ _ _ _ ih =>
    obtain ⟨a0, v0, first, sums, ends⟩ := ih
    exact ⟨a0, v0, first.next rooted keeps unwritten, sums, ends⟩

variable {prm : RowParams} {src : Source} {f : SourceFn} {ms : List SoloMember}
  {derive : SiteState src → Obligation → Bool} {D : SPt → Prop}

/-- A counted loop of the member's code takes its counter's next value from the counter's root. -/
theorem solo_own_next {bound : List (String × Owned)} (reads : SiteReads src prm bound) (hf : f ∈ src.fns) {q e : SPt}
    {acts : List (Act (siteStateSetting src))} {h : HeaderInfo}
    (headed : SymCode.into (soloCode prm src f ms) q = .header e acts h) : DescribeProof.RootsLive.OwnNext h := by
  obtain ⟨_, _, _, h0, _, _, _, _, _, mem, light⟩ := solo_header headed
  obtain ⟨sig, entry, _⟩ := reads.entry f hf
  have entry : (siteStateParams src prm).entry f = some sig := entry
  have shape := DescribeProof.RootsLive.settled_shape (prm := prm) (sp := siteStateParams src prm) (src := src)
    (steps := stepBound f) entry mem
  intro c counted
  exact shape.1 c (light.counted.symm.trans counted)

section Next

variable {bound : List (String × Owned)} {row : List RowEntry} {alive : String → Prop} {id : ActId}
  {base : Option (Entered src)} {loop : OpenLoop src} {loops : List (OpenLoop src)} {p : SPt}
  {a b : ArrivalAt (siteStateSetting src)} {prior out : SValuation → Prop} {st : SiteState src}
  {acts : List (Act (siteStateSetting src))} {v : SValuation}

/-- **A further iteration of any loop of an accepted member keeps what its header asks.** -/
theorem member_next (reads : SiteReads src prm bound) (rules : SiteRules src) (hf : f ∈ src.fns) (flat : Flat f.body)
    (starts : ∀ sig, (siteStateParams src prm).entry f = some sig → sig.formed = true) (runs : Runs ms)
    (F : PointsFormed (soloCode prm src f ms) derive D)
    (h : LoopsKeep prm src f ms derive D (loop :: loops) p a prior)
    (open_ : Visited (soloCode prm src f ms) derive row alive base (loop :: loops) st v)
    (mem : (p, acts) ∈ SymCode.nextInputs (soloCode prm src f ms) loop.point)
    (look : codeAt prm src f ms derive p = some st) (point : SitePoint row alive st a prior v)
    (edge : SiteSteps.SiteEdge row id st acts a b prior out)
    (names : ∀ t ∈ nextStates (soloCode prm src f ms) derive loop.point, ∀ y ∈ loop.info.endpoints,
      t.names.lookup y = loop.enter.names.lookup y)
    (live : ∀ c, loop.info.counted = some c → RootLive _ (siteActs st acts) b c.next false) :
    UnwrittenKept _ loop.enter loop.info loop.at_ b ∧ BinderHolds _ loop.info loop.enter b true ∧
      NextBinder loop.enter loop.info loop.at_ b ∧ TookKept loop.enter loop.at_ b := by
  have laws := rules.laws
  have wf := point.measured.wf
  obtain ⟨w, hw, keeps, wf', cov, steps⟩ := edge_ran laws point edge
  have listed : (p, acts) ∈ (SymCode.into (soloCode prm src f ms) loop.point :
      Into (siteStateSetting src) SPt).edges ++ SymCode.nextInputs (soloCode prm src f ms) loop.point :=
    List.mem_append_right _ mem
  obtain ⟨_, K, M, now⟩ := LoopsStay.acts reads laws hf flat starts runs F h.stay steps listed loop List.mem_cons_self
  obtain ⟨here, H, L, _⟩ := h.stay loop List.mem_cons_self
  obtain rfl := Option.some.inj (L.state.symm.trans M.state)
  obtain ⟨u, _, _, seen, _, _, wfE, formed, _, inside, kept, _⟩ := open_
  have is := (L.start laws F).2.1
  have toH := L.carries laws F look here
  have wfH := L.wf laws F
  have input := next_state mem look
  have parts := headerParts_of laws formed.formed
  have since : KeepsInputs loop.enter u w :=
    Identities.keeps_trans kept (Identities.keeps_down wfE.wellFormed wf.wellFormed inside keeps)
  obtain ⟨_, _, hist, old⟩ := seen.earlier
  obtain ⟨a0, v0, F0, sums, ends⟩ := arrival_first (fun e he x hx => (parts.params e he x hx).1) hist.arrival
  have first := F0.under old
  obtain ⟨z, _, covers, back⟩ :=
    h.back loop List.mem_cons_self _ st L.state look v point.measured.input point.measured.covered
  have past : KeepsInputs H z w :=
    Identities.keeps_trans back (Identities.keeps_down wfH.wellFormed wf.wellFormed toH.nodes keeps)
  obtain ⟨roots, counter⟩ := DescribeProof.RootsLive.header_keeps laws derive wfE.wellFormed formed.formed
  have places : ∀ x, loop.info.hasRoot loop.enter x → ∃ q, loop.at_.place x = some q ∧ b.place x = some q := by
    intro x has
    have root : (H.rootVer x).isSome = true := by
      rw [is]
      rcases has with ⟨ver, there⟩ | ⟨c, counted, rfl⟩
      · exact roots.roots x (Option.isSome_iff_ne_none.2 (lookup_ne_none _ there))
      · exact (counter c counted).2
    obtain ⟨ver, found⟩ := Option.isSome_iff_exists.1 root
    obtain ⟨q, at_, _⟩ := covers.2.2.2.1 (x, ver) (StateProof.mem_of_lookup _ found)
    exact ⟨q, at_, now.place x root q at_⟩
  have shares : SharesRoots loop.enter (siteActs st acts) :=
    ⟨wf'.wellFormed, parts.known _ input, parts.roots _ input, fun x hx y hy => (parts.params x hx y hy).2.2 _ input⟩
  have unwritten : UnwrittenKept _ loop.enter loop.info loop.at_ b := by
    refine unwritten_of_versions laws wfE.wellFormed parts shares first cov (fun r root => ?_) now.entry now.constants
      fun r old last spared root there plain visible => ?_
    · obtain ⟨_, one, two⟩ := places r root
      exact two.trans one.symm
    · exact stay_of_good laws wfE.wellFormed wf'.wellFormed formed.kept input
        (fun _ _ parts => (h.acted laws F look wf edge.run (member_effects reads hf flat listed) List.mem_cons_self
          parts root visible).2) hw cov (Identities.keeps_trans first.inputs since) spared root there
  obtain ⟨_, _, _, headed, _, _⟩ := L.headed
  have own := solo_own_next reads hf headed
  refine ⟨unwritten, fun c counted => ?_, fun c counted => ?_, now.took⟩
  · have counted : loop.info.counted = some c := counted
    obtain ⟨q, _, at_⟩ := places c.root (.inr ⟨c, counted, rfl⟩)
    refine ⟨q, q, at_, ?_, rfl⟩
    show b.place c.next = some q
    rw [own c counted]
    exact at_
  · have counted : loop.info.counted = some c := counted
    have step := count_step formed.kept input counted
    obtain ⟨q, place, place'⟩ := places c.root (.inr ⟨c, counted, rfl⟩)
    have values := (headerValues_wf laws derive wfE (headerOk_of formed.formed)).2
    have raw := (header_wf laws derive values).2.wellFormed
    have before : CoversUnder _ (Kernel.header _ derive loop.enter loop.info) loop.at_ z :=
      FormsProof.covers_down laws raw (is ▸ covers)
    have sub := performs_nodes laws edge.run wf.wellFormed
    obtain ⟨t, n, was, holds, operand⟩ := step.stores reads laws wfE.wellFormed wf'.wellFormed formed.formed input
      counted (own c counted) before cov (by rw [← is]; exact fun n mem => sub n (toH.nodes n mem))
      (by rw [← is]; exact past) (live c counted) place place'
    have pastE : KeepsInputs loop.enter z w :=
      Identities.keeps_down wfE.wellFormed wfH.wellFormed (L.enters laws F L.state (.inl rfl)).nodes past
    have again : KeepsInputs loop.enter u z := fun n mem => (since n mem).trans (pastE n mem).symm
    have upper : c.upper ∈ loop.info.endpoints := by simp [HeaderInfo.endpoints, counted]
    exact ⟨q, t.bits, t.signed, n, place, was, holds, step.upper laws wfE.wellFormed wf'.wellFormed formed.formed
      formed.kept input counted (names _ input _ upper) before cov (first.under again) sums ends pastE
      unwritten operand, step.endpoints⟩

end Next

#print axioms member_next

end Kernel.SiteEdges

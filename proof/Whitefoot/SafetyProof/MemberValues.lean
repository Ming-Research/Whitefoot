module

public import Whitefoot.SafetyProof.MemberRuns
public import Whitefoot.SoloOffsets

/-!
# The value an offset is observed with [STATE-1, PAR-1, PAR-2]

A member's place has an offset that is the value of a binding where a statement
begins (`SiteOffset.value`). The machine's side of it is `offsetAt`, the number
the binding holds there. The judgment's side is `SiteOffset.value?`, a value the
state of that point names. `observed_value` says that they are one: where the
member's run has an arrival that reads the machine, the named value has the
observed number as its content, under a valuation that keeps what the member
began with. `last_observed` applies it to the observation kept at a later
machine, and names the prefix that made it. -/

@[expose] public section


namespace Kernel.SiteEdges

open StateProof SiteSteps

/-! ## The value of a root -/

/-- **The value a state names for a root has the content the store has there.** -/
theorem root_value {σ : StateSetting} (laws : StateLaws σ) {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    (hw : st.WellFormed = true) (cover : CoversUnder σ st a v) {r ver x : String} {p : Place} {h : Held}
    (root : st.rootVer r = some ver) (own : st.formal? r = none) (value : st.valueOf ver = some x)
    (at_ : a.place r = some p) (stored : a.store.get? p = some h) :
    contentIn (evalAll σ v st) x = some h := by
  have mem : (r, ver) ∈ st.roots := StateProof.mem_of_lookup _ root
  obtain ⟨q, place, agree⟩ := cover.2.2.2.1 _ mem
  obtain rfl := Option.some.inj (at_.symm.trans place)
  unfold RootAgreement at agree
  rw [own] at agree
  obtain ⟨content, typed, _⟩ := agree
  obtain ⟨ty, hty⟩ := tyOf_of_has (has_of_isVer (Growing.wf_rootVer hw _ mem))
  obtain ⟨n, _, _, _, path, read⟩ := Bounds.reads_value laws v hw (.inl ⟨rfl, value⟩) hty
  have same : ty = n.ty := Option.some.inj path
  have whole : readContent σ (evalAll σ v st) st.tyOf ver [] = some h := content.symm.trans stored
  have fits : inTypeRange σ h ty = true := inTypeRange_of_typedHeld (typed h ty stored hty)
  rw [read, whole, ← same]
  simp [Option.filter, fits]

/-! ## Along a member's path -/

variable {prm : RowParams} {src : Source} {f : SourceFn} {ms : List SoloMember}
  {derive : SiteState src → Obligation → Bool} {D : SPt → Prop} {row : List RowEntry} {alive : String → Prop}
  {id : ActId} {base : Option (Entered src)} {bound : List (String × Owned)} {loops : List (OpenLoop src)}
  {p : SPt} {a : ArrivalAt (siteStateSetting src)} {prior : SValuation → Prop}

/-- An arrival reads a machine at a frame: it has the store there, and the binding
the frame has for each root. -/
structure ReadsMachine (a : ArrivalAt (siteStateSetting src)) (u : Machine SourcePt) (g : Frame SourcePt)
    (st : SiteState src) : Prop where
  store : a.store = u.store
  place : ∀ r ver, st.rootVer r = some ver → st.formal? r = none → a.place r = some (memberBinding g r)

/-- **What the machine observes of a binding is the content of the value the
judgment names there.** -/
theorem observed_value (G : RunGround prm src f ms derive D row alive base bound)
    (run : MemberRun prm src f ms derive D row alive id base p a prior loops) {u : Machine SourcePt} {y : StrandId}
    {fn r x : String} {here : SPos} {n : Nat} {st : SiteState src} (point : p = { fn, pos := here })
    (look : codeAt prm src f ms derive p = some st) (own : st.formal? r = none)
    (reads : ∀ s g rest, u.strand? y = some s → s.frames = g :: rest → ReadsMachine a u g st)
    (named : (SiteOffset.value r here).value? fn (siteStatesOf (soloCode prm src f ms) derive) = some x)
    (seen : offsetAt y fn u (.value r here) = some n) :
    ∃ v z, SitePoint row alive st a prior v ∧ Visited (soloCode prm src f ms) derive row alive base loops st v ∧
      contentIn (evalAll _ v st) x = some (.owned (.int 64 false z)) ∧ z.toNat = n := by
  subst point
  obtain ⟨v, covered, visited⟩ := run.point G look
  obtain ⟨t, there, named⟩ := Option.bind_eq_some_iff.1 named
  obtain rfl := Option.some.inj (there.symm.trans look)
  obtain ⟨ver, root, value⟩ := Option.bind_eq_some_iff.1 named
  obtain ⟨s, strand, got⟩ := Option.bind_eq_some_iff.1 seen
  cases frames : s.frames with
  | nil => simp [frames] at got
  | cons g rest =>
    simp only [frames] at got
    split at got
    · obtain ⟨store, place⟩ := reads s g rest strand frames
      unfold countIn at got
      split at got
      · rename_i z stored
        refine ⟨v, z, covered, visited, ?_, Option.some.inj got⟩
        exact root_value G.rules.laws covered.measured.wf.wellFormed covered.measured.covered root own value
          (place r ver root own) (by rw [store]; exact stored)
      · cases got
    · cases got

/-- **The value kept of an offset was the content of the value the judgment names**, at
the last prefix that observed it. `stands` gives the member's run there. -/
theorem last_observed (G : RunGround prm src f ms derive D row alive base bound) {c : Started SiteCode} {env : Env}
    {y : StrandId} {fn r x : String} {here : SPos} {os : List SiteOffset} {start u : Machine SourcePt}
    {initial L : Ledger} {seen : List (Option Nat)} {i n : Nat} {st : SiteState src}
    (path : OffsetsSeen c env y fn os start initial u seen L) (hit : os[i]? = some (.value r here))
    (kept : seen[i]?.join = some n) (look : codeAt prm src f ms derive { fn, pos := here } = some st)
    (own : st.formal? r = none)
    (named : (SiteOffset.value r here).value? fn (siteStatesOf (soloCode prm src f ms) derive) = some x)
    (stands : ∀ w before l, OffsetsSeen c env y fn os start initial w before l →
      offsetAt y fn w (.value r here) = some n →
        ∃ a prior loops, MemberRun prm src f ms derive D row alive id base { fn, pos := here } a prior loops ∧
          ∀ s g rest, w.strand? y = some s → s.frames = g :: rest → ReadsMachine a w g st) :
    ∃ w before l a prior loops v z, OffsetsSeen c env y fn os start initial w before l ∧
      OffsetsSeen.Unchanged c env y fn (.value r here) w l u L ∧
      MemberRun prm src f ms derive D row alive id base { fn, pos := here } a prior loops ∧
      SitePoint row alive st a prior v ∧ Visited (soloCode prm src f ms) derive row alive base loops st v ∧
      contentIn (evalAll _ v st) x = some (.owned (.int 64 false z)) ∧ z.toNat = n := by
  obtain ⟨w, before, l, reached, found, rest⟩ := path.lastRead hit kept
  obtain ⟨a, prior, loops, run, reads⟩ := stands w before l reached found
  obtain ⟨v, z, covered, visited, content, number⟩ := observed_value G run rfl look own reads named found
  exact ⟨w, before, l, a, prior, loops, v, z, reached, rest, run, covered, visited, content, number⟩

#print axioms root_value
#print axioms observed_value
#print axioms last_observed

end Kernel.SiteEdges

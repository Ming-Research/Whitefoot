module

public import Whitefoot.DescribeProof.Headers.Placing
public import Whitefoot.DescribeProof.Headers.Stays
public import Whitefoot.SafetyProof.MemberBody
public import Whitefoot.SiteRuns

/-!
# What an iteration in a site's member leaves as it was [STATE-5, PAR-1]

From a visit of a loop's header to a later point of the loop's body a run of a
member keeps the activation's entry store, the named constants, the inputs taken
at the joins that the state entering the loop names, and the place of each root
of the header's state (`LoopSince`): an act of the body opens no root of that
state (`member_shuts`), since the atomic statement whose root it opens is in the
loop, and those whose roots the header's state has are around it
(`member_open`).

`LoopsStay` says it of every loop a run is in. It follows the run edge by edge:
one lemma for the acts of an edge, and one for what a join, a call, another
strand, a header and a loop's end do beside them.
-/

@[expose] public section


namespace Kernel.SiteEdges

open StateProof StateProof.SourceEdges StateProof.Extend DescribeProof.Formed SiteSteps
open DescribeProof.Headers (Shuts OpensAt OpensFrom)
open DescribeProof.AtomicPoints (Flat)

variable {prm : RowParams} {src : Source} {f : SourceFn} {ms : List SoloMember}
  {derive : SiteState src → Obligation → Bool} {D : SPt → Prop}

/-! ## The roots the body of a loop opens -/

/-- Two statements of one block. -/
def Beside (a b : SPos) : Prop := ∃ block i j, a = block ++ [i] ∧ b = block ++ [j]

/-- Each later statement of a run a member is at stands in the block of the run's first. -/
def Runs (ms : List SoloMember) : Prop := ∀ first here, SoloMember.statement first here ∈ ms → Beside first here

theorem around_beside {body : List Tree} {a b c : SPos} (beside : Beside a b)
    (around : DescribeProof.AtomicPoints.Around body c a) :
    DescribeProof.AtomicPoints.Around body c b := by
  obtain ⟨block, i, j, rfl, rfl⟩ := beside
  obtain ⟨atomic, under, ne⟩ := around
  have above : c <+: block := (List.prefix_concat_iff.1 under).resolve_left ne
  refine ⟨atomic, above.trans (List.prefix_append _ _), fun eq => ?_⟩
  have short := above.length_le
  rw [eq, List.length_append, List.length_singleton] at short
  omega

section Open

variable {bound : List (String × Owned)} (reads : SiteReads src prm bound) (laws : StateLaws (siteStateSetting src))
  (hf : f ∈ src.fns) (flat : Flat f.body)
  (starts : ∀ sig, (siteStateParams src prm).entry f = some sig → sig.formed = true) (runs : Runs ms)
  (F : PointsFormed (soloCode prm src f ms) derive D)

include reads laws hf flat starts runs F

/-- **A root of the state at a loop's header that stands for a referent is a reference
parameter's, or that of an atomic statement around the loop.** -/
theorem member_open {pos : SPos} (judged : D (headerPt f pos)) {st : SiteState src}
    (look : (siteStatesOf (soloCode prm src f ms) derive).lookup (headerPt f pos) = some st) {r ver : String}
    (has : st.rootVer r = some ver) (ref : referentBinding r ≠ none) :
    (∃ x ∈ f.params, r = referentName x) ∨ ∃ b, DescribeProof.AtomicPoints.RootAt f b r ∧
      DescribeProof.AtomicPoints.Around f.body b pos := by
  obtain ⟨settled, counts, table, nexts, begins⟩ :=
    DescribeProof.RootTypes.settledFn_counts prm (siteSourceParams src prm) src (stepBound f) f
  obtain ⟨sameTable, sameNexts, sameStarts⟩ := siteSym_source prm src f
  obtain ⟨sig, entry, _⟩ := reads.entry f hf
  have own := sameTable.symm.trans table
  have E := DescribeProof.RootTypes.solo_entered (prm := prm) (src := src) (f := f) ms own
    (sameNexts.symm.trans nexts) (sameStarts.symm.trans begins)
  have jumps : ∀ here first : SPos, (SymCode.into (soloCode prm src f ms) ({ fn := f.name, pos := here } : SPt) :
      Into (siteStateSetting src) SPt) = .step { fn := f.name, pos := first } [] →
      (({ fn := f.name, pos := here } : SPt), (Into.step { fn := f.name, pos := first } [] :
        Into (siteStateSetting src) SPt)) ∈ (buildFn prm (siteSourceParams src prm) src f settled).table ∨
        (first = here ∨ Beside first here) := by
    intro here first into
    by_cases eq : first = here
    · exact .inr (.inl eq)
    · have other : (Into.step { fn := f.name, pos := first } [] : Into (siteStateSetting src) SPt) ≠
          .step { fn := f.name, pos := here } [] := by
        intro same
        injection same with point
        injection point with _ pos
        exact eq pos
      rcases solo_each _ (into_found into other) with (mem | ⟨_, _, _, _, is, _⟩) | ⟨a, b, among, _, is⟩
      · rw [own] at mem
        exact .inl mem
      · cases is
      · cases is
        exact .inr (.inr (runs _ _ among))
  have P := site_table_by (J := fun a b => a = b ∨ Beside a b) laws (solo_named prm src f ms) F entry E jumps
  obtain ⟨rootTy, pageTy, map⟩ := DescribeProof.RootTypes.map_read reads hf
  have O := DescribeProof.RootTypes.walk_ok (S := siteTable (soloCode prm src f ms) derive D)
    (jump := fun a b => a = b ∨ Beside a b) reads laws hf map entry (starts sig entry) counts
  have known : ∀ e ∈ liveEdges prm (siteSourceParams src prm) src f, ∀ st,
      siteTable (soloCode prm src f ms) derive D (SPt.of e.src) = some st →
      DescribeProof.RootTypes.At (DescribeProof.RootTypes.WantArrived prm (siteSourceParams src prm) src f)
        (DescribeProof.RootTypes.Reached prm (siteSourceParams src prm) src f) e.src.pos e.src.phase st := by
    intro e he st hst
    obtain ⟨_, efn, ecaller⟩ := live_at _ _ _ _ he
    rw [SPt.of_plain ecaller] at hst
    exact (DescribeProof.RootTypes.base_all laws P entry O _ st hst efn).1 (.inl tagClass_empty) st hst
  have W := DescribeProof.AtomicPoints.open_walk_by (J := fun a b => a = b ∨ Beside a b) reads laws hf flat entry
    (starts sig entry) O known fun a b jump c around => jump.elim (fun eq => eq ▸ around) (around_beside · around)
  have state := siteTable_some.2 ⟨judged, look⟩
  have typed := (DescribeProof.RootTypes.base_all laws P entry W _ st state rfl).2.2 tagClass_header st state
  obtain ⟨ty, ht⟩ := Writes.version_typed (siteTable_wf laws (solo_named prm src f ms) F state) has
  exact typed r ty (DescribeProof.RootTypes.rootTyOf_some has ht) ref

omit reads laws hf starts runs F in
/-- The acts the code takes from a point open roots of the statement there alone. -/
theorem solo_opens {settled : List (SPt × HeaderInfo)} {sig : EntrySig (siteStateSetting src)}
    (entry : (siteStateParams src prm).entry f = some sig)
    (table : (siteSym prm src f).table = (buildFn prm (siteStateParams src prm) src f settled).table) {r : SPt}
    {i : Into (siteStateSetting src) SPt} (into : SymCode.into (soloCode prm src f ms) r = i) : OpensFrom f i := by
  have still : ∀ p : SPt, OpensFrom f (.step p [] : Into (siteStateSetting src) SPt) := fun _ =>
    DescribeProof.Headers.opens_step DescribeProof.Headers.opensAt_nil
  by_cases same : i = .step r []
  · rw [same]
    exact still r
  · rcases solo_each _ (into_found into same) with (mem | ⟨e, acts, h, h', eq, mem, _⟩) | ⟨_, _, _, _, eq⟩
    · rw [table] at mem
      exact DescribeProof.Headers.built_opens flat entry _ mem
    · have eq : i = .header e acts h' := eq
      rw [table] at mem
      rw [eq]
      exact DescribeProof.Headers.opens_header ((DescribeProof.Headers.built_opens flat entry _ mem).1 (e, acts)
        (List.mem_singleton.2 rfl))
    · have eq := congrArg Prod.snd eq
      have eq : i = _ := eq
      rw [eq]
      exact still _

/-- **No act from a point of a loop opens a root of the header's state.** -/
theorem member_shuts {q e : SPt} {eacts : List (Act (siteStateSetting src))} {h : HeaderInfo}
    (headed : SymCode.into (soloCode prm src f ms) q = .header e eacts h) (judged : D q) {st : SiteState src}
    (look : (siteStatesOf (soloCode prm src f ms) derive).lookup q = some st) {x : String}
    (root : (st.rootVer x).isSome = true) {p : SPt} (from_ : p = q ∨ BodyOf prm src f q p) :
    (∀ r acts, (p, acts) ∈ (SymCode.into (soloCode prm src f ms) r : Into (siteStateSetting src) SPt).edges ++
      SymCode.nextInputs (soloCode prm src f ms) r → Shuts acts x) ∧
    ∀ r before info after, (SymCode.into (soloCode prm src f ms) r : Into (siteStateSetting src) SPt) =
      .continuation p before info after → Shuts after x := by
  obtain ⟨pos, settled, sig, _, rfl, _, entry, table, nexts, _, _⟩ := solo_header headed
  have under : pos <+: p.pos := by
    rcases from_ with rfl | within
    · exact List.prefix_refl _
    · exact within.1.2.1
  obtain ⟨ver', has⟩ := Option.isSome_iff_exists.1 root
  have shut : ∀ acts : List (Act (siteStateSetting src)), OpensAt f p.pos acts → Shuts acts x := by
    intro acts opens act mem z ver ty site eq same
    subst same
    have at_ := (opens act mem).2 z ver ty site eq
    obtain ⟨y, name⟩ := at_.referent
    have ref : referentBinding z ≠ none := by
      rw [name, referentBinding_referentName]
      exact Option.some_ne_none _
    rcases member_open reads laws hf flat starts runs F judged look has ref with ⟨w, param, is⟩ | ⟨b, there, around⟩
    · exact DescribeProof.RootTypes.param_binder reads hf param y _ (referentName_inj (is.symm.trans name))
    · obtain ⟨y', name'⟩ := there.referent
      have key := DescribeProof.RootTypes.binder_position (referentName_inj (name.symm.trans name'))
      have same : p.pos = b := List.append_cancel_right key
      exact around.2.2 (around.2.1.eq_of_length_le (by rw [← same]; exact under.length_le))
  constructor
  · intro r acts edge
    rcases List.mem_append.1 edge with edge | edge
    · refine shut acts ((solo_opens (ms := ms) flat entry table (r := r) rfl).1 (p, acts) ?_)
      generalize (SymCode.into (soloCode prm src f ms) r : Into (siteStateSetting src) SPt) = i at edge ⊢
      cases i <;> exact edge
    · obtain ⟨ins, mem, taken⟩ := solo_next edge
      rw [nexts] at mem
      exact shut acts (DescribeProof.Headers.nexts_open flat entry mem taken).2
  · intro r before info after into
    exact shut after ((solo_opens flat entry table into).2 p before info after rfl)

end Open

/-! ## What the acts of an edge keep -/

/-- A step opens a root only where it is written to. -/
theorem taken_atomic {s : SiteState src} {act : Act (siteStateSetting src)} {r ver : String}
    {ty : (siteStateSetting src).Ty} {site : String} (eq : taken s act = .atomic r ver ty site) :
    act = .atomic r ver ty site := by
  cases act with
  | row name r args ty =>
    exfalso
    unfold taken at eq
    dsimp only at eq
    repeat' split at eq
    all_goals cases eq
  | _ => exact eq

/-- Steps keep the entry store, the named constants, the inputs taken at joins and the
place of each root they do not open. -/
theorem steps_stay {s : SiteState src} {acts : List (Act (siteStateSetting src))}
    {a b : ArrivalAt (siteStateSetting src)} {v w : SValuation} (steps : SiteSteps.Steps s acts a b v w) :
    b.entry = a.entry ∧ ConstantsKept (siteStateSetting src).toRelSetting a.store b.store ∧ b.took = a.took ∧
      ∀ x, Shuts acts x → ∀ z, a.place x = some z → b.place x = some z := by
  induction steps with
  | nil => exact ⟨rfl, fun _ _ _ _ => rfl, rfl, fun _ _ _ at_ => at_⟩
  | cons _ act_ _ _ _ _ ih =>
    obtain ⟨entry, constants⟩ := act_keepsConstants act_
    obtain ⟨entries, kept, took, place⟩ := ih
    refine ⟨entries.trans entry, constantsKept_trans constants kept, took.trans (FormsProof.act_keeps act_).2.1,
      fun x off z at_ => ?_⟩
    exact place x (fun y mem => off y (List.mem_cons_of_mem _ mem)) z
      (DescribeProof.Headers.act_place act_
        (fun r ver ty site eq => off _ List.mem_cons_self r ver ty site (taken_atomic eq)) at_)

/-! ## The loops of a run -/

/-- What an arrival keeps of the last visit of a loop's header: `E` is the state entering
the loop and `H` the state at the header. -/
structure LoopSince (E H : SiteState src) (prev a : ArrivalAt (siteStateSetting src)) : Prop where
  entry : a.entry = prev.entry
  constants : ConstantsKept (siteStateSetting src).toRelSetting prev.store a.store
  took : TookKept E prev a
  place : ∀ x, (H.rootVer x).isSome = true → ∀ z, prev.place x = some z → a.place x = some z

theorem LoopSince.refl (E H : SiteState src) (a : ArrivalAt (siteStateSetting src)) : LoopSince E H a a :=
  ⟨rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ at_ => at_⟩

/-- A loop of the member's code, with the state at its header. -/
structure LoopAt (prm : RowParams) (src : Source) (f : SourceFn) (ms : List SoloMember)
    (derive : SiteState src → Obligation → Bool) (D : SPt → Prop) (loop : OpenLoop src) (H : SiteState src) : Prop where
  headed : ∃ e eacts est, SymCode.into (soloCode prm src f ms) loop.point = .header e eacts loop.info ∧
    (siteStatesOf (soloCode prm src f ms) derive).lookup e = some est ∧ loop.enter = siteActs est eacts
  clear : Clear f.name ms loop.point
  inside : loop.point ∈ (soloCode prm src f ms).order
  judged : ∀ x, x = loop.point ∨ BodyOf prm src f loop.point x → D x
  state : (siteStatesOf (soloCode prm src f ms) derive).lookup loop.point = some H

/-- The point is in each loop of the list, and the arrival keeps what the last visit of its
header had. -/
def LoopsStay (prm : RowParams) (src : Source) (f : SourceFn) (ms : List SoloMember)
    (derive : SiteState src → Obligation → Bool) (D : SPt → Prop) (loops : List (OpenLoop src)) (p : SPt)
    (a : ArrivalAt (siteStateSetting src)) : Prop :=
  ∀ loop ∈ loops, (p = loop.point ∨ BodyOf prm src f loop.point p) ∧
    ∃ H, LoopAt prm src f ms derive D loop H ∧ LoopSince loop.enter H loop.at_ a

namespace LoopsStay

variable {loops : List (OpenLoop src)} {p r : SPt} {a b : ArrivalAt (siteStateSetting src)}

/-- The run goes on to a point of each of the loops. -/
theorem to_point (h : LoopsStay prm src f ms derive D loops p a)
    (within : ∀ loop ∈ loops, r = loop.point ∨ BodyOf prm src f loop.point r) :
    LoopsStay prm src f ms derive D loops r a := fun loop mem => ⟨within loop mem, (h loop mem).2⟩

/-- A call that returned leaves all of it as it was. -/
theorem called (h : LoopsStay prm src f ms derive D loops p a) (same : a.sameBut b) :
    LoopsStay prm src f ms derive D loops p b := by
  intro loop mem
  obtain ⟨here, H, at_, since⟩ := h loop mem
  refine ⟨here, H, at_, same.1.trans since.entry, constantsKept_trans since.constants same.2.2.2, fun j named => ?_,
    fun x root z place => ?_⟩
  · rw [same.2.2.1]
    exact since.took j named
  · rw [same.2.1]
    exact since.place x root z place

/-- And so do the steps of other strands. -/
theorem others (h : LoopsStay prm src f ms derive D loops p a) (entry : b.entry = a.entry) (place : b.place = a.place)
    (took : b.took = a.took) (constants : ConstantsKept (siteStateSetting src).toRelSetting a.store b.store) :
    LoopsStay prm src f ms derive D loops p b := h.called ⟨entry, place, took, constants⟩

/-- The run enters one more loop. -/
theorem enter (h : LoopsStay prm src f ms derive D loops p a) {loop : OpenLoop src} {H : SiteState src}
    (new : LoopAt prm src f ms derive D loop H) (here : loop.at_ = a)
    (within : ∀ old ∈ loops, loop.point = old.point ∨ BodyOf prm src f old.point loop.point) :
    LoopsStay prm src f ms derive D (loop :: loops) loop.point a := by
  intro old mem
  rcases List.mem_cons.1 mem with rfl | mem
  · exact ⟨.inl rfl, H, new, here ▸ LoopSince.refl _ _ _⟩
  · exact h.to_point within old mem

/-- It visits the header of the innermost loop again. -/
theorem visit {loop : OpenLoop src} (h : LoopsStay prm src f ms derive D (loop :: loops) p a)
    (last : SValuation → Prop)
    (within : ∀ old ∈ loops, loop.point = old.point ∨ BodyOf prm src f old.point loop.point) :
    LoopsStay prm src f ms derive D ({ loop with at_ := a, last := last } :: loops) loop.point a := by
  obtain ⟨_, H, at_, _⟩ := h loop List.mem_cons_self
  exact enter (loops := loops) (fun old mem => h old (List.mem_cons_of_mem _ mem))
    (loop := { loop with at_ := a, last := last }) ⟨at_.headed, at_.clear, at_.inside, at_.judged, at_.state⟩ rfl within

/-- It leaves that loop. -/
theorem leave {loop : OpenLoop src} (h : LoopsStay prm src f ms derive D (loop :: loops) p a) :
    LoopsStay prm src f ms derive D loops p a := fun old mem => h old (List.mem_cons_of_mem _ mem)

section Edges

variable {bound : List (String × Owned)} (reads : SiteReads src prm bound) (laws : StateLaws (siteStateSetting src))
  (hf : f ∈ src.fns) (flat : Flat f.body)
  (starts : ∀ sig, (siteStateParams src prm).entry f = some sig → sig.formed = true) (runs : Runs ms)
  (F : PointsFormed (soloCode prm src f ms) derive D)

include reads laws hf flat starts runs F

omit reads laws hf flat starts runs F in
private theorem moved (h : LoopsStay prm src f ms derive D loops p a) {st : SiteState src}
    {acts : List (Act (siteStateSetting src))} {v w : SValuation} (steps : SiteSteps.Steps st acts a b v w)
    (edge : ∀ q e eacts info H x, SymCode.into (soloCode prm src f ms) q = .header e eacts info → D q →
      (siteStatesOf (soloCode prm src f ms) derive).lookup q = some H → (H.rootVer x).isSome = true →
      (p = q ∨ BodyOf prm src f q p) → Shuts acts x) : LoopsStay prm src f ms derive D loops p b := by
  intro loop mem
  obtain ⟨here, H, at_, since⟩ := h loop mem
  obtain ⟨e, eacts, est, headed, _, _⟩ := at_.headed
  obtain ⟨entry, constants, took, place⟩ := steps_stay steps
  refine ⟨here, H, at_, entry.trans since.entry, constantsKept_trans since.constants constants, fun j named => ?_,
    fun x root z was => ?_⟩
  · rw [took]
    exact since.took j named
  · exact place x (edge loop.point e eacts loop.info H x headed (at_.judged _ (.inl rfl)) at_.state root here) z
      (since.place x root z was)

/-- **The acts of an edge of the code leave what the loops around it keep.** -/
theorem acts (h : LoopsStay prm src f ms derive D loops p a) {st : SiteState src}
    {acts : List (Act (siteStateSetting src))} {v w : SValuation} (steps : SiteSteps.Steps st acts a b v w)
    (edge : (p, acts) ∈ (SymCode.into (soloCode prm src f ms) r : Into (siteStateSetting src) SPt).edges ++
      SymCode.nextInputs (soloCode prm src f ms) r) : LoopsStay prm src f ms derive D loops p b :=
  moved h steps fun _ _ _ _ _ _ headed judged look root from_ =>
    (member_shuts reads laws hf flat starts runs F headed judged look root from_).1 r acts edge

/-- And so do those after a call. -/
theorem after (h : LoopsStay prm src f ms derive D loops p a) {st : SiteState src}
    {before post : List (Act (siteStateSetting src))} {info : CallInfo (siteStateSetting src)} {v w : SValuation}
    (steps : SiteSteps.Steps st post a b v w)
    (into : (SymCode.into (soloCode prm src f ms) r : Into (siteStateSetting src) SPt) =
      .continuation p before info post) : LoopsStay prm src f ms derive D loops p b :=
  moved h steps fun _ _ _ _ _ _ headed judged look root from_ =>
    (member_shuts reads laws hf flat starts runs F headed judged look root from_).2 r before info post into

omit reads hf flat starts runs in
/-- **A join inside a loop is none that the state entering the loop names.** -/
theorem join (h : LoopsStay prm src f ms derive D loops p a) {j : String} {fork : SPt}
    {inputs : List (SPt × List (Act (siteStateSetting src)))} (inside : r ∈ (soloCode prm src f ms).order)
    (into : (SymCode.into (soloCode prm src f ms) r : Into (siteStateSetting src) SPt) = .join j fork inputs)
    {acts : List (Act (siteStateSetting src))} (arm : (p, acts) ∈ inputs) {st : SiteState src}
    (look : (siteStatesOf (soloCode prm src f ms) derive).lookup p = some st)
    (free : (siteActs st acts).namesJoin j = false) (i : Nat)
    (within : ∀ loop ∈ loops, r = loop.point ∨ BodyOf prm src f loop.point r) :
    LoopsStay prm src f ms derive D loops r (joinArrival a j i) := by
  intro loop mem
  obtain ⟨here, H, at_, since⟩ := h loop mem
  obtain ⟨e, eacts, est, headed, entering, eq⟩ := at_.headed
  have formed := F.each r inside (at_.judged r (within loop mem))
  rw [into] at formed
  have ok : EdgeFormed st acts := (formed.1 (p, acts) arm).2 st look
  have base := body_carries laws F headed at_.clear at_.judged entering p st look here
  have fresh : loop.enter.namesJoin j = false := by
    rw [eq]
    exact (base.adds (siteActs_more laws ok base.wf) (edge_wf laws ok base.wf)).fresh free
  refine ⟨within loop mem, H, at_, since.entry, since.constants, fun k named => ?_, since.place⟩
  have other : k ≠ j := fun same => by
    rw [same, fresh] at named
    cases named
  change (if (k == j) = true then some i else a.took k) = loop.at_.took k
  rw [ite_eq_right (by simpa using other)]
  exact since.took k named

end Edges

end LoopsStay

#print axioms LoopsStay.acts
#print axioms LoopsStay.join

end Kernel.SiteEdges

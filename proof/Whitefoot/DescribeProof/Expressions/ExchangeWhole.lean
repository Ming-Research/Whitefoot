module

public import Whitefoot.DescribeProof.Expressions.ExchangeTemporarySlots
public import Whitefoot.DescribeProof.Expressions.TargetReads
public import Whitefoot.DescribeProof.Expressions.ThroughMeasures
public import Whitefoot.DescribeProof.KnownReferents.Proved
public import Whitefoot.DescribeProof.RootKeys.Readings
public import Whitefoot.DescribeProof.RootKeys.GuardTransfers

/-!
# What the second operand of an exchange says of its target [OP-11, EFF-1]

The version of a parameter's referent agrees with the store only at what the contract
observes. So where the second operand's target is not a plain place, the place it names
is compared with that version in one of two ways. If the source does not fix the referent,
the row reads the place through the reference, and that read is of a version the contract
lets the function read (`ExchangeSite.second_known`). If the source fixes it, the reference
is to the whole of one root and captured what that root is a run of
(`ExchangeSite.second_whole`), so its target is plain unless the root is a run.
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.Extend PassedLive

section States

variable {σ : StateSetting}

/-- A value has the targets of the version that holds it. -/
theorem heldBy_targets {T : State σ} (wf : T.WellFormed = true) {x ver : String} (held : HeldBy T ver x) :
    T.targetsOf T.nodes.length x = T.targetsOf T.nodes.length ver := by
  obtain ⟨⟨nm, k, ty⟩, mem, rfl, kind | ⟨⟨mm, l, tz⟩, memm, rfl, kind⟩⟩ := held
  · cases kind
    exact (HeldReferences.passes_on wf mem (.inl rfl)).1
  · cases kind
    exact (HeldReferences.passes_on wf memm (.inr (.inl rfl))).1.symm

/-- A value a version holds is one of the state. -/
theorem heldBy_has {T : State σ} {x ver : String} (held : HeldBy T ver x) : T.has x = true := by
  obtain ⟨_, mem, rfl, _⟩ := held
  exact has_of_mem mem

/-- A version may be read later where it could be before. -/
theorem versionRead_carried {S T : State σ} {v w : SValuation} (h : FormsProof.Carried S T v w) {root : String}
    {path : SPath} (has_ : ∀ y ∈ path.subscripts, S.has y = true) :
    T.versionRead root path = S.versionRead root path := by
  have formal : T.formal? root = S.formal? root :=
    (KnownReferents.formal_known (wellFormed_iff.1 h.after) root).trans
      ((congrArg (List.lookup root) h.known).trans (KnownReferents.formal_known (wellFormed_iff.1 h.before) root).symm)
  have same : T.versionRead root (path.canonical id) = S.versionRead root path :=
    versionRead_congr formal fun y mem i => positionMatches_congr (by
      have here := has_ y mem
      change T.node? (T.canon y) = _
      rw [h.names y (.inl here), canon_of_has h.before here]
      obtain ⟨n, inside, called⟩ := has_iff.1 here
      have found := node?_of_mem (wf_parts h.before).1 inside
      rw [called] at found
      rw [found]
      exact h.adds.kept y n found) i
  rw [canonical_self (f := id) path fun _ _ => rfl] at same
  exact same

end States

section Edges

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- On an edge the version of a binding whose referent the source fixes holds a reference
to the whole of it. -/
theorem edge_holds (h : DescribePremises w permits src env start received) {s : StrandId} {f : Frame SourcePt}
    {acts : List (Act (R.setting src))} {S : State (R.setting src)} {a : ArrivalAt (R.setting src)}
    {held : SValuation → Prop} (edge : OnEdge R src m prior s f acts S a held) {fn : SourceFn}
    (found : (R.source src).fn? f.point.fn = some fn) {r root ver : String}
    (points : KnownReferents.Points fn r root) (at_ : S.rootVer r = some ver) :
    S.known = (KnownReferents.sourceFixes (R.stateParams src) fn).known ∧
      KnownReferents.Holds (KnownReferents.sourceFixes (R.stateParams src) fn) S ver root := by
  obtain ⟨T, _, pre, post, _, listed, rfl, _, _⟩ := edge
  rw [List.append_assoc] at listed
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some found
  have named : (SPt.of f.point).fn = fn.name := (RootTypes.named_fn found).symm
  obtain ⟨_, good⟩ := KnownReferents.good_along (G := KnownReferents.sourceFixes (R.stateParams src))
    h.accepts h.reads h.laws (KnownReferents.source_sound h.accepts h.reads h.laws)
    (KnownReferents.source_walks R src h.accepts h.reads h.laws) hf _ _ _ pre (acts ++ post) listed named rfl
  exact ⟨good.known, (good.held r root ver points at_).2⟩

end Edges

namespace ExchangeSite

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- No exchange is in the guard of an atomic statement: the edges from there bind, read and
release, and none writes a value. -/
theorem no_guard (u : ExchangeSite R src m prior) (h : DescribePremises w permits src env start received) {r : String}
    (guard : RootKeys.GuardBinding u.fn u.f.point r) : False := by
  obtain ⟨T, _, pre, post, _, listed, _, _, _⟩ := u.located.last.on
  have binds := RootKeys.guard_transfer h.accepts h.reads u.lookup guard listed
  have mem : u.c ∈ (pre ++ [u.i, u.j, u.c, u.d, .lit u.name .unit u.ty]) ++ post := by simp
  have writes : (∃ ref path x k, u.c = .through ref path (.value x) k) ∨
      ∃ root path x k, u.c = .write root path (.value x) k := by
    have wc := u.wc
    unfold PlaceAt.writing at wc
    split at wc
    · exact .inl ⟨_, _, _, _, (Option.some.inj wc).symm⟩
    · obtain ⟨_, _, is⟩ := Option.map_eq_some_iff.1 wc
      exact .inr ⟨_, _, _, _, is.symm⟩
  have off : ¬ RootKeys.Later u.c := by
    rcases writes with ⟨_, _, _, _, is⟩ | ⟨_, path, _, _, is⟩
    · rw [is]
      intro bad
      cases bad
    · rw [is]
      intro bad
      cases path <;> cases bad
  obtain ⟨_, exits, eq, ⟨xs, x, v, ty, ver, ys, first, rfl, later⟩, leaves⟩ := binds
  rw [eq] at mem
  simp only [List.mem_append, List.mem_cons] at mem
  rcases mem with (mem | is | is | mem) | mem
  · exact off (first _ mem)
  · rcases writes with ⟨_, _, _, _, k⟩ | ⟨_, _, _, _, k⟩ <;> cases is.symm.trans k
  · rcases writes with ⟨_, _, _, _, k⟩ | ⟨_, _, _, _, k⟩ <;> cases is.symm.trans k
  · exact off (later _ mem)
  · have gone := leaves _ mem
    rcases writes with ⟨_, _, _, _, k⟩ | ⟨_, _, _, _, k⟩ <;> rw [k] at gone <;> cases gone

/-- A second operand whose referent the source fixes is reached through a reference to the
whole of that root. -/
theorem second_whole (u : ExchangeSite R src m prior) (h : DescribePremises w permits src env start received)
    {ref : String} (via : u.r.through = some ref) {root : String} (fixed : u.r.root = some root) {t : RefTarget}
    (mem : t ∈ ((((u.st.applyAll u.as).applyAll u.bs).perform u.i).perform u.j).targetsOf
      ((((u.st.applyAll u.as).applyAll u.bs).perform u.i).perform u.j).nodes.length ref) :
    t.root = root ∧ t.capture = ((((((u.st.applyAll u.as).applyAll u.bs).perform u.i).perform u.j).formal?
      root).bind (·.mode) |>.map Capture.formal).getD .plain := by
  have edge := u.located.edge.on
  obtain ⟨wf, acts⟩ := edge.formed h.accepts h.reads h.laws
  have w0 := wellFormed_iff.1 wf
  have front : (u.st.applyAll u.as).actsFormed (u.bs ++ [u.i, u.j]) = true :=
    (RootTypes.formed_append (xs := u.bs ++ [u.i, u.j]) (ys := [u.c, u.d, .lit u.name .unit u.ty])
      (by rw [List.append_assoc]; exact acts)).1
  have args : Formed.ArgumentActs (u.bs ++ [u.i, u.j]) :=
    Formed.argument_append ((Formed.argument_walks u.rd u.fuel).place _ _ _ u.secondActs)
      (Formed.argument_cons (Formed.reading_argument _ _ _ u.ri)
        (Formed.argument_one (Formed.reading_argument _ _ _ u.rj)))
  have made := u.secondActs
  generalize u.fuel = n at made
  cases n with
  | zero => unfold placeActs at made; cases made
  | succ n =>
  obtain ⟨x, r, _, _, scope, form⟩ := place_cases made
  rcases form with ⟨_, _, _, direct, _⟩ | ⟨_, _, _, rest, _, _, _, is, source, through, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, none_, _⟩
  · rw [via] at direct
    cases direct
  · obtain rfl : ref = (u.name ++ " operand 1") ++ " reference" := Option.some.inj (via.symm.trans through)
    have refers : u.rd.referent r = some root := source.symm.trans fixed
    have points := (RootKeys.reading u.listed refers).resolve_right fun g => u.no_guard h g.1
    have own := (edge.named h.accepts h.reads h.laws u.lookup u.listed scope).1
    have whole : (((u.st.applyAll u.as).applyAll u.bs).perform u.i).perform u.j =
        (u.st.applyAll u.as).applyAll (u.bs ++ [u.i, u.j]) :=
      (RootTypes.applyAll_append (u.st.applyAll u.as) u.bs [u.i, u.j]).symm
    rw [whole] at mem ⊢
    rw [is, List.cons_append] at front args mem ⊢
    obtain ⟨ver, _, at_, _⟩ := read_version (RootTypes.formed_cons front).1
    obtain ⟨known, holds⟩ := edge_holds h edge u.lookup points at_
    have wT := RootTypes.applyAll_wf h.laws w0 front
    obtain ⟨_, same, nodes, _⟩ := operands_keep h.laws w0 front args
    have held := read_held_after h.laws w0 front (fun a inside => args a (List.mem_cons_of_mem _ inside)) own at_
    have kept := holds.kept (T := (u.st.applyAll u.as).applyAll _) fun y n found => by
      obtain ⟨inside, called⟩ := node?_mem found
      rw [← called]
      exact node?_of_mem (wf_parts wT.wellFormed).1 (nodes n inside)
    obtain ⟨t', only, root', _, _, _, capture⟩ := kept.targets wT
    rw [← HeldReferences.targetsOf_canon _ (canon_of_has wT.wellFormed (heldBy_has held)),
      heldBy_targets wT.wellFormed held, only] at mem
    obtain rfl := List.mem_singleton.1 mem
    have formal := KnownReferents.formal_known wT root
    rw [same, known] at formal
    exact ⟨root', capture.trans (congrArg (fun o => ((o.bind (·.mode)).map Capture.formal).getD .plain) formal.symm)⟩
  · rw [fixed] at none_
    cases none_

/-- Where the source does not fix the second operand's referent, the version of its target
may be read at the target's path: the read of the operand is one. -/
theorem second_known (u : ExchangeSite R src m prior) (h : DescribePremises w permits src env start received)
    {out : SValuation → Prop} (reads : ActsTaken (R.setting src) ((u.st.applyAll u.as).applyAll u.bs) [u.i, u.j]
      u.endWalk u.endWalk u.out out) {ref : String} (via : u.r.through = some ref) (free : u.r.root = none)
    {z : SValuation} (holds : out z)
    (covers : CoversUnder (R.setting src) ((((u.st.applyAll u.as).applyAll u.bs).perform u.i).perform u.j) u.endWalk z)
    {t : RefTarget} (one : ((((((u.st.applyAll u.as).applyAll u.bs).perform u.i).perform u.j)).targetsOf
      ((((u.st.applyAll u.as).applyAll u.bs).perform u.i).perform u.j).nodes.length ref).filter (RefTarget.selected z
        (evalAll (R.setting src) z ((((u.st.applyAll u.as).applyAll u.bs).perform u.i).perform u.j))) = [t])
    (other : t.capture ≠ .plain) (ordinary : t.entriesLength = false) :
    ((((u.st.applyAll u.as).applyAll u.bs).perform u.i).perform u.j).versionRead t.root t.path = true := by
  have rj := u.rj
  unfold PlaceAt.reading at rj
  rw [free, via] at rj
  have act : Act.readThrough (u.name ++ " operand 1") ref u.r.path = u.j := Option.some.inj rj
  have edge := u.located.edge.on
  obtain ⟨wf, acts⟩ := edge.formed h.accepts h.reads h.laws
  have w0 := wellFormed_iff.1 wf
  have front := (RootTypes.formed_append acts).1
  have names := fun x r (scope : List.lookup x u.rd.names = some r) =>
    edge.named h.accepts h.reads h.laws u.lookup u.listed scope
  have placed : NamesPlaced u.rd.names u.f.readAct (u.st.applyAll u.as) u.b u.mid := fun v hv cv x r scope =>
    OwnWriteApart.value_place (u.located.edge.placed v hv cv) (names x r scope).2
  have own : ∀ x r, List.lookup x u.rd.names = some r → (u.st.applyAll u.as).formal? r = none :=
    fun x r scope => (names x r scope).1
  obtain ⟨_, placed1, own1⟩ := emptied_segment h.laws w0 front ((operands_empty u.rd u.fuel).place _ _ _ u.secondActs)
    own placed u.located.second
  obtain ⟨_, last⟩ := u.located.last.on.formed h.accepts h.reads h.laws
  have wS := RootTypes.applyAll_wf h.laws w0 front
  obtain ⟨b, mid, first, second⟩ := taken_split [u.i] (ys := [u.j]) reads
  obtain ⟨formed1, more⟩ :=
    RootTypes.formed_append (xs := [u.i]) (ys := [u.j, u.c, u.d, .lit u.name .unit u.ty]) last
  obtain ⟨_, placed2, own2⟩ :=
    emptied_segment h.laws wS formed1 (.one (reading_empties _ _ _ u.ri)) own1 placed1 first
  have w1 := RootTypes.applyAll_wf h.laws wS formed1
  have formed2 := (RootTypes.formed_append (xs := [u.j]) (ys := [u.c, u.d, .lit u.name .unit u.ty]) more).1
  obtain ⟨v, hv, cv, carry⟩ := (emptied_segment h.laws w1 formed2 (.one (reading_empties _ _ _ u.rj)) own2 placed2
    second).1 z holds covers
  obtain ⟨known, there⟩ := made_has h.laws w0 (acts := u.bs ++ [u.i])
    (RootTypes.formed_append (xs := u.bs ++ [u.i]) (ys := [u.j, u.c, u.d, .lit u.name .unit u.ty])
      (by rw [List.append_assoc]; exact acts)).1
    (Formed.argument_append ((Formed.argument_walks u.rd u.fuel).place _ _ _ u.secondActs)
      (Formed.argument_one (Formed.reading_argument _ _ _ u.ri)))
    (through_makes u.secondActs via).left
  rw [RootTypes.applyAll_append] at known there
  have only := (filter_carried carry known there).symm.trans one
  obtain ⟨batch, fresh, taken⟩ := prepare_one second v hv cv
  have formedRead := (RootTypes.formed_cons formed2).1
  rw [← act] at taken formedRead
  obtain ⟨_, _, _, t', _, _, ⟨picked, c, _, chosen⟩, _⟩ := taken
  rw [evalAll_supply v _ batch fresh] at picked
  rw [(List.cons.inj (picked.symm.trans only)).1] at chosen
  simp only [Act.formedIn, Bool.and_eq_true] at formedRead
  obtain ⟨⟨_, some_⟩, _⟩ := formedRead
  obtain ⟨⟨ty, selection, rs⟩, all_⟩ := Option.isSome_iff_exists.1 some_
  obtain ⟨r, inside, target, _⟩ := reads_chosen all_ chosen
  obtain ⟨_, found⟩ := (refReads_parts all_).2 r inside
  rw [target] at found
  have ok := targetsOf_ok w1 _ _ t (List.mem_filter.1 (only.symm ▸ List.mem_singleton_self t)).1
  refine (versionRead_carried carry ok.path).trans ?_
  unfold State.refReadAt State.refReadVersion at found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
  split at found
  · next plain => exact (other (eq_of_beq plain)).elim
  · obtain ⟨_, checked, _⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨_, either⟩ := Bool.and_eq_true_iff.1 (of_guard_some checked)
    rcases Bool.or_eq_true_iff.1 either with read | length
    · exact read
    · have bad := (Bool.and_eq_true_iff.1 length).2
      exact Bool.noConfusion (ordinary.symm.trans bad)

end ExchangeSite

end Kernel.DescribeProof

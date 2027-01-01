module

public import Whitefoot.DescribeProof.EdgeBegins
public import Whitefoot.DescribeProof.FormalsApart
public import Whitefoot.DescribeProof.Forms.Simple
public import Whitefoot.DescribeProof.Transfers
public import Whitefoot.ConcurrencyProof.SerialJoins
public import Whitefoot.OwnProofs.RowOperands
public import Whitefoot.RowActsStatements.Storage
public import Whitefoot.StateProof.CallWrites.Roots
public import Whitefoot.StateProof.OwnEntry
public import Whitefoot.StateProof.RowTrail
public import Whitefoot.ViewsProof.Program

/-!
# A row's own write is apart from what the other roots read (part L8, #2010)

The acts of an edge are taken from the store of the machine that runs the row, and
chapter 9's answers speak of that store (`RowApartOn`). The state after some of the
acts observes its parameters in another one. `Trail` relates the two part of the way:
each write so far is under a root of no parameter's referent, or it went through a
parameter and lies under what a written entry of that parameter selects in the
machine's store. The store with the second kind alone agrees with the arrival's at
each referent, and `StateProof/RowTrail.lean` reads the parameters there.

- `nodeRow_of`: what chapters 7 and 9 say at the node of a running frame's row.
- `formal_at`: what the state has of a parameter, in the terms of those views
  (`UnderRow.FormalAt`).
- `trail_along`: the acts before a write keep the trail.
- `write_apart`: a write attributed to the row is apart from every other root of the
  state (`PlaceApart`). It compares nothing made when the call began.
- `attributed_through`: a write through a reference is attributed to the row.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof.OwnWriteApart

open StateProof RootsMade FormalsApart StateProof.UnderRow
open StateProof.Extend (fresh_name wellFormed_iff)

/-! ## The node of a row -/

/-- What chapters 7 and 9 say at the node of the row of the frame `f`, which stands at
the node `j` of the body `i`: chapter 9's function `fn` with its body `b`, node `n` and
answers `o` there, each pair of places the function's row holds apart being apart in
the machine's store, and the entries of one parameter that EFF-5 compares. -/
structure NodeRow (R : Reader) (w : Witness R) (src : SourceProgram) (m : Machine SourcePt) (f : Frame SourcePt)
    (i j : Nat) (body : Body R.BodyTy) (fn : Fn R.BodyTy R.Clause) (b : BodyView R.BodyTy) (n : Nat)
    (o : OverlapAt R.BodyTy) : Prop where
  node : w.nodeOf f.point = some (i, j)
  code : (R.bodies src)[i]? = some body
  view : viewAt (R.functions src) (R.nodeStates src) w.views i j = some (fn, b, n, o)
  cells : o.tc = R.cells src
  lawful : LawfulCells (R.cells src)
  whole : letI := R.bodyTypes src; RowApartOn (fun _ => True) fn.boundary o (w.callVal m f) m.store f.act
  below : letI := R.bodyTypes src; RowRangesApartOn fn.boundary o (w.callVal m f) m.store f.act
  own : letI := R.bodyTypes src; OwnEntriesApart fn.boundary o (w.callVal m f) m.store f.act
  params : body.params = fn.boundary.bodyParams
  eff2 : eff2Check (R.functions src) fn.boundary b = none
  bound : n < b.nodes.length
  projection : ∀ y ∈ nodeContributes (R.functions src) b n, ∀ x, y.path.root = .refParam x →
    ∀ k ≤ (anchorSteps y.path.steps).length,
      ProjectedCut o (w.callVal m f) (y.path.upTo k) ((b.rowAccess n y).path.upTo k)

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed}

/-- What chapter 9 says of a running row's places in the store of `m`: those its
function's row holds apart are apart, as are the ranges below them and the entries
of one parameter that EFF-5 compares. It is a premise beside the evidence of a
prefix, and only what the row of `m` does next asks it: no arrival does. -/
structure RowsApart (w : Witness R) (src : SourceProgram) (env : Env) (start : EntryStart)
    (received : start.Formed) (m : Machine SourcePt) : Prop where
  apart : letI := R.bodyTypes src
    RowApartHoldsAt (R.started src start received) env (R.functions src) (w.realization src) m
  ranges : letI := R.bodyTypes src
    RowRangesApartHoldsAt (R.started src start received) env (R.functions src) (w.realization src) m
  own : letI := R.bodyTypes src
    OwnEntriesApartHoldsAt (R.started src start received) env (R.functions src) (w.realization src) m

theorem _root_.Kernel.DescribePremises.rowsApart (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt} (inOrder : NoneTaken m) :
    RowsApart w src env start received m :=
  ⟨h.apart free m inOrder, h.ranges free m inOrder, h.own free m inOrder⟩

theorem nodeRow_of {m : Machine SourcePt} (h : RunsAt w permits src env start received m)
    (apart : RowsApart w src env start received m) {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) :
    ∃ i j body fn b n o, NodeRow R w src m f i j body fn b n o := by
  letI := R.bodyTypes src
  have reach := h.reaches
  obtain ⟨st, running⟩ : ∃ st, RunningFrame (R.started src start received) env m s st f := by
    obtain ⟨live, st, found, _, pend, mode, rest⟩ := ready
    exact ⟨st, reach, live, found, pend, mode, rest⟩
  obtain ⟨i, j, body, _, node, point, hb, _, hn⟩ :=
    stateAt_running (R := (w.realized src env start received).run)
      h.source.1 (Realized.run_running.mpr running) (fun _ => .inr ⟨trivial, rfl⟩)
  have point : w.nodeOf f.point = some (i, j) := point
  have hb : (R.bodies src)[i]? = some body := hb
  have views := h.ownership.views.agree
  have cl := ViewsProof.clauses views.program
  obtain ⟨len, _⟩ := List.getElem?_eq_some_iff.mp hb
  obtain ⟨fn, hf⟩ : ∃ fn, (R.functions src).fn? (w.views.name i) = some fn := by
    have all := cl.functions
    unfold functionsAgree at all
    simp only [Bool.and_eq_true] at all
    exact Option.isSome_iff_exists.1 (List.all_eq_true.1 all.1.2 i (List.mem_range.2 len))
  obtain ⟨b, hv⟩ : ∃ b, fn.body = some b := by
    have num := ViewsProof.functionsAll_at cl.numbered hb hf
    try dsimp only at num
    cases hv : fn.body with
    | some b => exact ⟨b, rfl⟩
    | none =>
      rw [hv] at num
      have none_ : body.nodes = [] := List.isEmpty_iff.1 num
      rw [none_] at hn
      cases hn
  have view : viewAt (R.functions src) (R.nodeStates src) w.views i j =
      some (fn, b, w.views.node i j, R.nodeStates src (w.views.name i) (w.views.node i j)) := by
    unfold viewAt
    rw [hf, Option.bind_some, hv]
    rfl
  have at_ := ViewsProof.node_at views hb hn view
  have site := h.runs.site f.point i j point
  have sig := ViewsProof.functionsAll_at cl.signatures hb hf
  have params : body.params = fn.boundary.bodyParams :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp sig).1).2
  have eff2 : eff2Check (R.functions src) fn.boundary b = none :=
    (ViewsProof.accepted_function h.accepts.calls (ViewsProof.fn_name hf).1 hv).2.2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, lawful⟩ := h.source.1
  have parted := apart.apart s st f _ _ fn running site hf
  have ranges := apart.ranges s st f _ _ fn running site hf
  have entries := apart.own s st f _ _ fn running site hf
  rw [Others.read_ready h.toLandsAt ready] at parted ranges entries
  exact ⟨i, j, body, fn, b, _, _, point, hb, view, at_.cells, lawful, parted, ranges, entries, params, eff2, at_.bound,
    h.paths.projection _ fn b _ hf hv m f site⟩

/-- A reference parameter of chapter 7's body is one of chapter 9's boundary. -/
theorem refParam_of {T K : Type} {b : Boundary T K} {y : String} {t : T} (h : (y, t, BindMode.ref) ∈ b.bodyParams) :
    y ∈ b.refParams := by
  unfold Boundary.bodyParams at h
  obtain ⟨p, hp, eq⟩ := List.mem_map.1 h
  simp only [Prod.mk.injEq] at eq
  unfold Boundary.refParams
  refine List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, ?_⟩, eq.1⟩
  obtain ⟨_, _, mode⟩ := eq
  cases own : (p.mode == .owned) with
  | false => simp [bne, own]
  | true =>
    simp [own] at mode

/-! ## What the state has of a parameter -/

/-- The premises, what the runs of the program are known to have, the node of the
frame's row, and what the views say of the storage its parameters lead to. -/
structure RowFacts (R : Reader) (w : Witness R) (permits : HostPermits) (src : SourceProgram) (env : Env)
    (start : EntryStart) (received : start.Formed)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt) (i j : Nat)
    (body : Body R.BodyTy) (fn : Fn R.BodyTy R.Clause) (b : BodyView R.BodyTy) (n : Nat) (o : OverlapAt R.BodyTy)
    (rt : Root → Option R.BodyTy) : Prop where
  premises : RunsAt w permits src env start received m
  attempts : (w.realized src env start received).run.RowsAttemptTheirNode
  known : RunsKnown R src
  node : NodeRow R w src m f i j body fn b n o
  reach : ParametersReach R w src m prior s f body fn b n o rt

variable {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {i j : Nat}
  {body : Body R.BodyTy} {fn : Fn R.BodyTy R.Clause} {b : BodyView R.BodyTy} {n : Nat} {o : OverlapAt R.BodyTy}
  {rt : Root → Option R.BodyTy} {st : State (R.setting src)} {a a' : ArrivalAt (R.setting src)}

theorem root_get {s t : Store} {p : Place} (same : s.root? p.root = t.root? p.root) : s.get? p = t.get? p := by
  unfold Store.get?
  rw [same]

/-- What the state has of the parameter at `r`, read in a store `t` that agrees with
the arrival's at the root of the referent, is what the views of chapters 7 and 9 say
of it at the machine (`FormalAt`). -/
theorem formal_at (K : RowFacts R w permits src env start received m prior s f i j body fn b n o rt)
    {acts : List (Act (R.setting src))} {held : SValuation → Prop} (on : OnEdge R src m prior s f acts st a held)
    {v : SValuation} (cover : CoversUnder (R.setting src) st a v) (rooted : st.formalsRooted = true) {r ver : String}
    (mem : (r, ver) ∈ st.roots) {d : FormalReads} (hd : st.formal? r = some d) {t : Store}
    (same : ∀ q, a.place r = some q → t.root? q.root = a.store.root? q.root) :
    letI := R.bodyTypes src
    ∃ ty t' u c x, st.tyOf ver = some ty ∧
      FormalAt (R.setting src) (R.cells src) rt (w.callVal m f) fn.boundary o m.store f.act st
        { a with store := t } d ty t' u c x ∧
      captureContents t c = captureContents a.store c ∧
      (∀ e ∈ heldPlaces c, ∀ q, a.place r = some q → e.root = q.root) ∧
      (d.parameter, t', BindMode.ref) ∈ body.params := by
  letI := R.bodyTypes src
  obtain ⟨q, place, agree⟩ := cover.2.2.2.1 (r, ver) mem
  dsimp only at place agree
  unfold RootAgreement at agree
  rw [hd] at agree
  dsimp only at agree
  obtain ⟨c, ty, F⟩ := Iterations.formalParts_of K.premises.laws agree
  obtain ⟨cap, idx⟩ := CallWrites.formal_frame cover rooted mem hd F
  have entry := K.reach.entered acts st a held on r d c hd cap
  have read := K.reach.positions acts st a held on r d hd
  have content : captureContents t c = captureContents a.store c :=
    captureContents_same (fun z cov => root_get (by
      rw [(covers_iff.1 cov).1]
      exact same q place)) F.held
  obtain ⟨t', param, listed⟩ : ∃ t', (d.parameter, t', BindMode.ref) ∈ body.params ∧
      RegionReads.ParameterListed (R.setting src) (R.cells src) fn.boundary o d ty t' := by
    obtain ⟨st0, _, before, after, _, edge, eq, _, _⟩ := on
    subst eq
    have edge : (SPt.of f.point, some st0, before ++ (acts ++ after)) ∈
        (R.symbolic src).transfers (R.derives src) := by
      rw [← List.append_assoc]
      exact edge
    exact K.premises.regions _ st0 before _ edge f.point rfl i j K.node.node body fn b n o K.node.code K.node.view
      r ver d ty mem hd F.verTy (K.premises.ends _ st0 before _ edge r d hd)
  have mode : heldRange c = d.mode.isSome := by
    have mode := Writes.capture_mode F.held
    cases c <;> exact mode
  obtain ⟨x, sel, root⟩ : ∃ x, c.sel? = some x ∧ rootSel m.store f.act (.refParam d.parameter) = some x := by
    have held := F.held
    cases c with
    | owned => cases held
    | ref q ks => exact ⟨_, rfl, by simp only [rootSel, entry]⟩
    | range b es ks => exact ⟨_, rfl, by simp only [rootSel, entry]⟩
  obtain ⟨u, shape, places⟩ := K.reach.referents d.parameter t' param x root
  refine ⟨ty, t', u, c, x, F.verTy, ⟨refParam_of (by rw [← K.node.params]; exact param), listed, read, cap, sel, root,
    mode, ?_, ?_, fun q hq => (places q hq).2, fun q hq => ?_, fun y hy => ?_⟩, content, fun e he q' hq' => ?_, param⟩
  · cases c with
    | owned => cases sel
    | ref q ks =>
      cases sel
      rw [← mode, ite_eq_right (show ¬ heldRange (.ref q ks) = true from Bool.false_ne_true)]
      exact shape
    | range b es ks =>
      cases sel
      rw [← mode, ite_eq_left (show heldRange (.range b es ks) = true from rfl)]
      exact shape.1
  · rintro b es ks rfl
    cases sel
    exact shape.2
  · rcases (places q hq).1 with addr | leaf
    · exact Or.inl addr
    · exact Or.inr (Or.inr leaf)
  · have mem : y ∈ (observedEach st d (evalAll (R.setting src) v st) a.entry ty (captureContents a.store c)).flatten := by
      have hy : y ∈ (observedEach st d (a.inputs d) a.entry ty (captureContents t c)).flatten := hy
      unfold observedEach at hy ⊢
      rw [content, idx] at hy
      exact hy
    obtain ⟨ps, hps, hy⟩ := List.mem_flatten.1 mem
    exact F.typed ps hps y hy
  · rw [place] at hq'
    cases hq'
    exact (covers_iff.1 (held_covered F.held e he)).1

/-! ## The store a parameter is read in -/

section Stores

variable {σ : StateSetting} {S : State σ}

theorem attributed_at {a b : ArrivalAt σ} {r : String} {d : FormalReads} (hd : S.formal? r = some d) {c : Held}
    (capA : a.capture d = some c) (capB : b.capture d = some c) (inputs : b.inputs d = a.inputs d)
    (entry : b.entry = a.entry) (content : captureContents b.store c = captureContents a.store c) (p : Place) (k : Bool) :
    attributedWrite S b r p k = attributedWrite S a r p k := by
  unfold attributedWrite
  refine congrArg (!p.root.isConstant && ·) ?_
  unfold attributedRow
  rw [hd]
  dsimp only
  rw [capA, capB]
  cases (S.rootVer r).bind S.tyOf with
  | none => rfl
  | some ty =>
    dsimp only
    rw [inputs, entry, content]

theorem protected_at {a b : ArrivalAt σ} {d : FormalReads} {c : Held} (capA : a.capture d = some c)
    (capB : b.capture d = some c) (inputs : b.inputs d = a.inputs d) (entry : b.entry = a.entry)
    (content : captureContents b.store c = captureContents a.store c) (ver : String) (p : Place)
    (atCall : Bool := false) :
    protectedApart S b d ver p (atCall := atCall) = protectedApart S a d ver p (atCall := atCall) := by
  unfold protectedApart
  rw [capA, capB]
  cases S.tyOf ver with
  | none => rfl
  | some ty =>
    dsimp only
    rw [inputs, entry, content]

/-- What a reference shows lies under the roots of the places it holds. -/
theorem physical_root {c : Held} {y : ObservedPart} {z : Place} (h : physicalObservation c y = some z) :
    ∃ e ∈ heldPlaces c, z.root = e.root := by
  cases c with
  | owned => cases h
  | ref q ks =>
    have h : some (⟨q.root, q.path ++ y.path⟩ : Place) = some z := h
    cases h
    exact ⟨q, List.mem_singleton.2 rfl, rfl⟩
  | range b es ks =>
    cases path : y.path with
    | nil => simp [physicalObservation, path] at h
    | cons i rest =>
      simp only [physicalObservation, path] at h
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨e, List.mem_of_getElem? he, rfl⟩

end Stores

/-! ## Where a write goes -/

section Goes

variable {σ : StateSetting} {S : State σ} {a : ArrivalAt σ}

/-- The root an act of the function's own writes at. -/
def WritesInto (S : State σ) (v : SValuation) (r : String) : Act σ → Prop
  | .write root _ _ _ => r = root
  | .through ref _ _ _ =>
    ∃ t, (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) = [t] ∧ r = t.root
  | _ => False

/-- The root a formed write goes into is no constant's. -/
theorem into_plain {S : State σ} {v : SValuation} {r : String} {act : Act σ} (formed : act.formedIn S = true)
    (into : WritesInto S v r act) : constantOfRoot r = none := by
  cases act with
  | write root path wk ver =>
    have into : r = root := into
    subst into
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    obtain ⟨⟨_, _, kept⟩, _⟩ := formed
    exact State.writtenKept_plain kept
  | through ref path wk ver =>
    obtain ⟨t, only, rfl⟩ := into
    have among : t ∈ (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) := by
      rw [only]
      exact List.mem_singleton.2 rfl
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    obtain ⟨⟨⟨⟨_, each⟩, _⟩, _⟩, _⟩ := formed
    exact Writes.written_target each (List.mem_filter.1 among).1
  | _ => cases into

/-- A write lands under the root of the place its root has. -/
theorem wrote_root (laws : StateLaws σ) {T : State σ} {u : SValuation} {root old : String}
    {ty : σ.Ty} {p0 p : Place} {q : Path} {c : Option Held} (W : Writes.Wrote S T a u root old ty p0 p q c)
    (cover : CoversUnder σ S a u) : p.root = p0.root := by
  have lands := W.lands
  unfold Writes.Lands at lands
  cases hq : S.projectionOf root with
  | none =>
    rw [hq] at lands
    dsimp only at lands
    rw [lands]
  | some x =>
    rw [hq] at lands
    dsimp only at lands
    obtain ⟨b, es, ks, i, e, tail, held, at_, _, eq⟩ := lands
    obtain ⟨p1, hp1, agree⟩ := cover.2.2.2.1 (root, old) (mem_of_lookup _ W.rootVer)
    dsimp only at hp1 agree
    rw [W.place] at hp1
    cases hp1
    cases hf : S.formal? root with
    | none =>
      unfold State.projectionOf at hq
      rw [hf] at hq
      cases hq
    | some d =>
      have hx : d.capture = x := by
        unfold State.projectionOf at hq
        rw [hf] at hq
        cases hm : d.mode with
        | none => simp [hm, guard, option_failure] at hq
        | some _ => simpa [hm, guard] using hq
      unfold RootAgreement at agree
      rw [hf] at agree
      dsimp only at agree
      obtain ⟨c', _, F⟩ := Iterations.formalParts_of laws agree
      have capture := F.capture
      rw [hx, held] at capture
      cases capture
      rw [eq]
      exact (covers_iff.1 (held_covered F.held e (List.mem_of_getElem? at_))).1

/-- What a write of the function's own makes of the state it is taken in (`Writes.Wrote`),
at the root it goes to. -/
theorem written_wrote (laws : StateLaws σ) (wf : S.WellFormed = true) {v : SValuation} (cover : CoversUnder σ S a v)
    {act : Act σ} (formed : act.formedIn S = true) {p : Place} {c : Option Held} (at_ : WrittenAt S v a p c act)
    {r : String} (into : WritesInto S v r act) {t : Store} (put : a.store.put p c = some t) :
    ∃ u old ty p0 q, u.place = v.place ∧ evalAll σ u S = evalAll σ v S ∧ CoversUnder σ S a u ∧
      Writes.Wrote S (S.perform act) a u r old ty p0 p q c := by
  cases act with
  | write root place wk ver =>
    have into : r = root := into
    subst into
    have formed' := formed
    simp only [Act.formedIn, Bool.and_eq_true] at formed'
    have hn := (fresh_name formed'.1.1.1.1.1).new
    have same := evalAll_supply (σ := σ) v S [(ver, c)] (Writes.supply_fresh hn c)
    have cover' := coversUnder_supply [(ver, c)] (Writes.supply_fresh hn c) cover
    obtain ⟨old, ty, p0, q, W⟩ := Writes.write_wrote laws wf cover' formed same rfl at_.1 at_.2
      (fun _ => Writes.supply_own v ver c) put
    exact ⟨v.supply [(ver, c)], old, ty, p0, q, rfl, same, cover', W⟩
  | through ref place wk ver =>
    obtain ⟨⟨x, one, goes⟩, gives⟩ := at_
    obtain ⟨y, one', eq⟩ := into
    rw [one] at one'
    have eq : r = x.root := by rw [eq, ← (List.cons.inj one').1]
    subst eq
    have only : x ∈ (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) := by
      rw [one]
      exact List.mem_singleton.2 rfl
    have sel : x.selected v (evalAll σ v S) = true := (List.mem_filter.1 only).2
    obtain ⟨pre, post, listed, no⟩ := Writes.selected_split one
    have lt : pre.length < (S.targetsOf S.nodes.length ref).length := by
      rw [listed, List.length_append, List.length_cons]
      omega
    have hn := ((Writes.through_formed (wellFormed_iff.1 wf) formed).names pre.length lt).1.new
    have same := evalAll_supply (σ := σ) v S [(State.writtenVersion ver pre.length, c)] (Writes.supply_fresh hn c)
    have cover' := coversUnder_supply [(State.writtenVersion ver pre.length, c)] (Writes.supply_fresh hn c) cover
    obtain ⟨old, ty, p0, q, W⟩ := Writes.through_wrote wf cover' formed listed sel no same rfl rfl goes gives
      (fun _ => Writes.supply_own v (State.writtenVersion ver pre.length) c) put
    exact ⟨v.supply [(State.writtenVersion ver pre.length, c)], old, ty, p0, q, rfl, same, cover', W⟩
  | _ => exact False.elim into

/-- A write of the function's own goes to a root of the state, under the root of the
store that root's place has. -/
theorem written_root (laws : StateLaws σ) (wf : S.WellFormed = true) {v : SValuation} (cover : CoversUnder σ S a v)
    {act : Act σ} (formed : act.formedIn S = true) {p : Place} {c : Option Held} (at_ : WrittenAt S v a p c act)
    {r : String} (into : WritesInto S v r act) {t : Store} (put : a.store.put p c = some t) :
    ∃ ver p0, (r, ver) ∈ S.roots ∧ S.rootVer r = some ver ∧ a.place r = some p0 ∧ p.root = p0.root := by
  obtain ⟨u, old, _, p0, _, _, _, cover', W⟩ := written_wrote laws wf cover formed at_ into put
  exact ⟨old, p0, mem_of_lookup _ W.rootVer, W.rootVer, W.place, wrote_root laws W cover'⟩

/-- A write that a run takes with inputs of its own: the place and the content are
those the valuation before them gives, and the write is attributed to the row. -/
theorem taken_write {v : SValuation} {batch : List (String × Option Held)}
    (fresh : ∀ x ∈ S.nodes, batch.lookup x.name = none) {act : Act σ} {b : ArrivalAt σ}
    (own : act.writes = true)
    (one : ActTaken σ S (v.supply batch) a b act) :
    ∃ r p c, WritesInto S v r act ∧ WrittenAt S v a p c act ∧ a.store.put p c = some b.store ∧
      attributedWrite S a r p true = true := by
  have same := evalAll_supply (σ := σ) v S batch fresh
  cases act with
  | write root place wk ver =>
    obtain ⟨p, c, _, goes, gives, put, _, attributed, _⟩ := one
    rw [same] at gives
    have goes' := (Writes.placeAtPath_val (u := v) (v := v.supply batch) rfl same.symm root _).trans goes
    exact ⟨root, p, c, rfl, ⟨goes', gives⟩, put, attributed⟩
  | through ref place wk ver =>
    obtain ⟨t, p, c, _, _, only, _, goes, gives, put, _, attributed, _⟩ := one
    rw [same] at gives only
    have alike : RefTarget.selected (v.supply batch) (evalAll σ v S) = RefTarget.selected v (evalAll σ v S) :=
      funext (Writes.selected_val rfl _)
    rw [alike] at only
    rw [Writes.throughPlace_val (u := v.supply batch) (v := v) rfl rfl same] at goes
    exact ⟨t.root, p, c, ⟨t, only, rfl⟩, ⟨⟨t, only, goes⟩, gives⟩, put, attributed⟩
  | _ => cases own

/-- The roots after an act that it does not place were there before it, with the same
parameter observed. -/
theorem older (laws : StateLaws σ) (wf : S.WellFormed = true) {act : Act σ} (formed : act.formedIn S = true) {r : String}
    {d : FormalReads} (has : HasRoot (S.perform act) r) (hd : (S.perform act).formal? r = some d) :
    FormsProof.placed act ≠ some r ∧ HasRoot S r ∧ S.formal? r = some d := by
  have wf' := (Identities.perform_ok laws wf formed).2
  rw [Iterations.formal?_known wf'] at hd
  rw [Iterations.formal?_known wf]
  by_cases keeps : keepsRoots act = true
  · have from_ := act_from laws wf formed keeps
    rw [from_.known] at hd
    refine ⟨fun e => (by rw [placed_none keeps] at e; cases e), ?_, hd⟩
    rcases from_.roots r has with old | ⟨_, none_⟩
    · exact old
    · rw [none_] at hd
      cases hd
  cases act with
  | declare x root y ver =>
    obtain ⟨_, _, _, hroots, _, _, hknown, hnames⟩ := declare_state formed
    have none_ : (S.perform (.declare x root y ver)).known.lookup root = none := by
      rw [← Iterations.formal?_known wf']
      unfold State.formal?
      rw [hnames]
      simp
    have ne : r ≠ root := by
      intro eq
      rw [eq, none_] at hd
      cases hd
    rw [hknown] at hd
    refine ⟨fun e => ne (Option.some.inj (show some root = some r from e)).symm, ?_, hd⟩
    obtain ⟨u, mem⟩ := has
    rw [hroots] at mem
    rcases List.mem_cons.1 mem with eq | old
    · cases eq
      exact absurd rfl ne
    · exact ⟨u, (List.mem_filter.1 old).1⟩
  | atomic root ver ty site =>
    obtain ⟨hknown, hroots, _⟩ := atomic_from S root ver ty site
    have gone : (S.known.filter (·.1 != root)).lookup root = none :=
      lookup_off _ fun e mem => by simpa using (List.mem_filter.1 mem).2
    have ne : r ≠ root := by
      intro eq
      rw [hknown, eq, gone] at hd
      cases hd
    refine ⟨fun e => ne (Option.some.inj (show some root = some r from e)).symm, ?_, ?_⟩
    · rcases hroots r has with eq | old | ⟨_, none_⟩
      · exact absurd eq ne
      · exact old
      · rw [none_] at hd
        cases hd
    · rw [hknown, StateProof.lookup_filter_ne root r ne] at hd
      exact hd
  | leave root =>
    obtain ⟨u, mem⟩ := has
    have mem : (r, u) ∈ S.roots.filter (·.1 != root) := mem
    have ne : r ≠ root := by simpa using (List.mem_filter.1 mem).2
    have hd : (S.known.filter (·.1 != root)).lookup r = some d := hd
    rw [StateProof.lookup_filter_ne root r ne] at hd
    exact ⟨fun e => (by cases e), ⟨u, (List.mem_filter.1 mem).1⟩, hd⟩
  | _ => exact (keeps rfl).elim

/-- A root an act places is apart from every parameter's referent in the state before it. -/
theorem placed_off {v : SValuation} {act : Act σ} {b : ArrivalAt σ} (taken : ActTaken σ S v a b act) {root : String}
    (put : FormsProof.placed act = some root) :
    ∃ p, b.place root = some p ∧ (∀ q, q ≠ p.root → b.store.root? q = a.store.root? q) ∧
      ∀ z, HasRoot S z → (S.formal? z).isSome = true → ∀ q, a.place z = some q → q.root ≠ p.root := by
  cases act with
  | declare x r y ver =>
    cases put
    obtain ⟨p, place, stored, _, _, _, _, fresh, _, _, whole, _⟩ := taken
    refine ⟨p, place, fun q ne => ?_, fun z ⟨u, mem⟩ _ q hq same => ?_⟩
    · obtain ⟨g, eq, _⟩ := SerialJoins.put_like rfl stored
      rw [eq, Store.root?_setRoot_other _ _ ne]
    · have under : p.covers q = true := covers_iff.2 ⟨same, by rw [whole]; exact List.nil_prefix⟩
      have apart := fresh (z, u) mem q hq
      rw [overlaps_comm] at apart
      exact Bool.false_ne_true ((Bool.or_eq_false_iff.1 apart).1.symm.trans under)
  | atomic r ver ty site =>
    cases put
    obtain ⟨p, ⟨place, apart, _⟩, _, _, _, _, kept, _⟩ := taken
    exact ⟨p, place, fun q ne => kept ⟨q, []⟩ ne, fun _ has formal _ hq => referent_off apart has formal hq⟩
  | _ => cases put

end Goes

/-! ## The writes of a row so far -/

/-- The writes a row made so far, by the arrival `a` in the state `st`. The store `t` is
the machine's after the writes at the places `D` alone, each of which lies under what
a written entry of a parameter selects in the machine's store. The arrival's store
agrees with it but at the roots `O`, where no referent the state observes is. -/
structure Trail (R : Reader) (w : Witness R) (src : SourceProgram) (m : Machine SourcePt) (f : Frame SourcePt)
    (own : Boundary R.BodyTy R.Clause) (o : OverlapAt R.BodyTy) (rt : Root → Option R.BodyTy)
    (st : State (R.setting src)) (a : ArrivalAt (R.setting src)) (t : Store) (D : List Place) (O : Root → Prop) :
    Prop where
  wrote : TypedPath.Wrote (R.cells src) rt m.store D t
  same : ∀ r, ¬ O r → a.store.root? r = t.root? r
  since : letI := R.bodyTypes src; ∀ e ∈ D, ∃ z, UnderRow.Placed own o (w.callVal m f) m.store f.act z e
  off : ∀ r d q, HasRoot st r → st.formal? r = some d → a.place r = some q → ¬ O q.root

variable {t : Store} {D : List Place} {O : Root → Prop}

/-- An act that changes the store at most at the root `ρ`, under which no referent is,
keeps the trail. -/
theorem Trail.beside (T : Trail R w src m f fn.boundary o rt st a t D O) (laws : StateLaws (R.setting src))
    (wf : st.WellFormed = true) {act : Act (R.setting src)} (formed : act.formedIn st = true)
    (place : ∀ r, FormsProof.placed act ≠ some r → a'.place r = a.place r) (N : Root → Prop)
    (store : ∀ r, ¬ N r → a'.store.root? r = a.store.root? r)
    (apart : ∀ r d q, HasRoot st r → st.formal? r = some d → a.place r = some q → ¬ N q.root) :
    Trail R w src m f fn.boundary o rt (st.perform act) a' t D fun r => O r ∨ N r := by
  refine ⟨T.wrote, fun r no => (store r fun h => no (Or.inr h)).trans (T.same r fun h => no (Or.inl h)), T.since,
    fun r d q has hd hq => ?_⟩
  obtain ⟨off, old, hd⟩ := older laws wf formed has hd
  rw [place r off] at hq
  rintro (h | h)
  · exact T.off r d q old hd hq h
  · exact apart r d q old hd hq h

/-- A state with the roots and the observed referents of this one keeps the trail, at an
arrival with the same store and places. -/
theorem Trail.along (T : Trail R w src m f fn.boundary o rt st a t D O) {st' : State (R.setting src)}
    (from_ : RootsFrom st st') (wf : st.WellFormed = true) (wf' : st'.WellFormed = true) (store : a'.store = a.store)
    (place : a'.place = a.place) : Trail R w src m f fn.boundary o rt st' a' t D O := by
  refine ⟨T.wrote, fun r no => (congrArg (·.root? r) store).trans (T.same r no), T.since, fun r d q has hd hq => ?_⟩
  rw [Iterations.formal?_known wf' r, from_.known] at hd
  rw [place] at hq
  rcases from_.roots r has with old | ⟨_, off⟩
  · exact T.off r d q old ((Iterations.formal?_known wf r).trans hd) hq
  · rw [off] at hd
    cases hd

/-- The store of the trail agrees with the arrival's at each referent. -/
theorem Trail.at_ (T : Trail R w src m f fn.boundary o rt st a t D O) {r ver : String} (mem : (r, ver) ∈ st.roots)
    {d : FormalReads} (hd : st.formal? r = some d) :
    ∀ q, a.place r = some q → t.root? q.root = a.store.root? q.root :=
  fun q hq => (T.same _ (T.off r d q ⟨ver, mem⟩ hd hq)).symm

theorem formed_rooted {act : Act (R.setting src)} (formed : act.formedIn st = true)
    (own : act.writes = true) : st.formalsRooted = true := by
  cases act with
  | write =>
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact formed.2
  | through =>
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact formed.1.2
  | _ => cases own

/-- A write through a parameter that is attributed to the row lies under a written
entry of the parameter, where the machine's store has it. -/
theorem written_placed (K : RowFacts R w permits src env start received m prior s f i j body fn b n o rt)
    {act : Act (R.setting src)} {held : SValuation → Prop} (on : OnEdge R src m prior s f [act] st a held)
    {v : SValuation} (hv : held v) (cover : CoversUnder (R.setting src) st a v) (rooted : st.formalsRooted = true)
    (T : Trail R w src m f fn.boundary o rt st a t D O) {p p0 : Place} {c : Option Held}
    (at_ : WrittenAt st v a p c act) {r ver : String} (mem : (r, ver) ∈ st.roots) (hver : st.rootVer r = some ver)
    (place : a.place r = some p0) (root : p.root = p0.root) {d : FormalReads} (hd : st.formal? r = some d)
    (attributed : attributedWrite st a r p true = true) :
    letI := R.bodyTypes src
    (RowEdit.addressTy (R.cells src) t rt p).isSome = true ∧
      UnderRow.Placed fn.boundary o (w.callVal m f) m.store f.act d.parameter p := by
  letI := R.bodyTypes src
  have same := T.at_ mem hd
  obtain ⟨ty, _, _, c0, _, hty, F, content, _⟩ := formal_at K on cover rooted mem hd same
  have typed : (RowEdit.addressTy (R.cells src) t rt p).isSome = true := by
    have alike : RowEdit.addressTy (R.cells src) t rt p = RowEdit.addressTy (R.cells src) a.store rt p :=
      RowOperands.addressTy_congr (by rw [root]; exact same p0 place) rfl
    rw [alike]
    exact K.reach.placed act st a held on v hv cover p c at_
  refine ⟨typed, placed_of_attributed (step := true) K.node.lawful K.node.cells T.wrote F K.node.whole K.node.below T.since hd hver
    hty ?_⟩
  rw [attributed_at (a := a) (b := { a with store := t }) hd F.held F.held rfl rfl content]
  exact attributed

/-- An act of the row keeps the trail. -/
theorem trail_act (K : RowFacts R w permits src env start received m prior s f i j body fn b n o rt)
    {act : Act (R.setting src)} {held : SValuation → Prop} (on : OnEdge R src m prior s f [act] st a held)
    {v : SValuation} {batch : List (String × Option Held)} (hv : held v) (cover : CoversUnder (R.setting src) st a v)
    (fresh : ∀ x ∈ st.nodes, batch.lookup x.name = none)
    (one : ActTaken (R.setting src) st (v.supply batch) a a' act) (wf : st.WellFormed = true)
    (formed : act.formedIn st = true) (sep : Separate st a) (T : Trail R w src m f fn.boundary o rt st a t D O) :
    ∃ t D O, Trail R w src m f fn.boundary o rt (st.perform act) a' t D O := by
  have laws := K.premises.laws
  obtain ⟨_, _, place⟩ := FormsProof.act_keeps one
  have quiet : a'.store = a.store → ∃ t D O, Trail R w src m f fn.boundary o rt (st.perform act) a' t D O :=
    fun same => ⟨_, _, _, T.beside laws wf formed place (fun _ => False) (fun _ _ => by rw [same])
      fun _ _ _ _ _ _ h => h⟩
  have putting : ∀ root, FormsProof.placed act = some root →
      ∃ t D O, Trail R w src m f fn.boundary o rt (st.perform act) a' t D O := by
    intro root put
    obtain ⟨p, _, store, off⟩ := placed_off one put
    exact ⟨_, _, _, T.beside laws wf formed place (· = p.root) (fun r ne => store r ne)
      fun r d q has hd hq => off r has (by rw [hd]; rfl) q hq⟩
  have writing : act.writes = true →
      ∃ t D O, Trail R w src m f fn.boundary o rt (st.perform act) a' t D O := by
    intro own
    have rooted := formed_rooted formed own
    obtain ⟨r, p, c, into, at_, put, attributed⟩ := taken_write fresh own one
    obtain ⟨ver, p0, mem, hver, hp0, root⟩ := written_root laws wf cover formed at_ into put
    cases hd : st.formal? r with
    | none =>
      have unknown := (Iterations.formal?_known wf r).symm.trans hd
      refine ⟨_, _, _, T.beside laws wf formed place (· = p.root) (fun q ne => ?_) fun x d q has hd' hq => ?_⟩
      · obtain ⟨g, eq, _⟩ := SerialJoins.put_like rfl put
        rw [eq, Store.root?_setRoot_other _ _ ne]
      · show q.root ≠ p.root
        rw [root]
        exact (sep.roots r ⟨ver, mem⟩ unknown (into_plain formed into) p0 hp0 x has (by rw [← Iterations.formal?_known wf, hd']; rfl) q hq).symm
    | some d =>
      obtain ⟨typed, under⟩ := written_placed K on hv cover rooted T at_ mem hver hp0 root hd attributed
      obtain ⟨g, eq, put'⟩ := SerialJoins.put_like (b := t) (by rw [root]; exact T.at_ mem hd p0 hp0) put
      refine ⟨_, p :: D, O, T.wrote.put put' typed, fun q no => ?_, fun e he => ?_, fun x d' q has hd' hq => ?_⟩
      · rw [eq]
        by_cases same : q = p.root
        · rw [same, Store.root?_setRoot_self, Store.root?_setRoot_self]
        · rw [Store.root?_setRoot_other _ _ same, Store.root?_setRoot_other _ _ same]
          exact T.same q no
      · rcases List.mem_cons.1 he with rfl | he
        · exact ⟨_, under⟩
        · exact T.since e he
      · obtain ⟨off, old, hd'⟩ := older laws wf formed has hd'
        rw [place x off] at hq
        exact T.off x d' q old hd' hq
  cases act with
  | write => exact writing rfl
  | through => exact writing rfl
  | declare => exact putting _ rfl
  | atomic => exact putting _ rfl
  | branch => exact quiet (congrArg (·.store) one.2.2)
  | leave => exact quiet (congrArg (·.store) one.1)
  | _ => exact quiet (congrArg (·.store) one.1)

/-- The acts of an edge keep the roots apart and the trail. -/
theorem trail_along (K : RowFacts R w permits src env start received m prior s f i j body fn b n o rt)
    {st0 : State (R.setting src)} {a0 : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
    (from_ : EdgeFrom R src m prior s f st0 a0 inputs)
    {S : State (R.setting src)} {acts : List (Act (R.setting src))} {a c : ArrivalAt (R.setting src)}
    {before out : SValuation → Prop} (taken : ActsTaken (R.setting src) S acts a c before out) :
    ∀ done post, S = st0.applyAll done →
      (SPt.of f.point, some st0, done ++ acts ++ post) ∈ (R.symbolic src).transfers (R.derives src) →
      ActsTaken (R.setting src) st0 done a0 a inputs before →
      S.WellFormed = true → S.actsFormed acts = true → (∃ v, out v) → Separate S a →
      (∃ t D O, Trail R w src m f fn.boundary o rt S a t D O) →
      Separate (S.applyAll acts) c ∧ ∃ t D O, Trail R w src m f fn.boundary o rt (S.applyAll acts) c t D O := by
  have laws := K.premises.laws
  induction acts generalizing S a before with
  | nil =>
    cases taken
    exact fun _ _ _ _ _ _ _ _ sep trail => ⟨sep, trail⟩
  | cons act acts ih =>
    obtain ⟨_, _, head, rest⟩ := FormsProof.taken_split [act] taken
    intro done post eq edge came wf formed ⟨v, hv⟩ sep ⟨t, D, O, T⟩
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    have wf' := (Identities.perform_ok laws wf formed.1).2
    obtain ⟨u', admitted, _⟩ := Identities.acts_keep laws rest wf' formed.2 v hv
    obtain ⟨u, batch, hu, cover, fresh, one, _⟩ := FormsProof.from_one head u' admitted
    have on : OnEdge R src m prior s f [act] S a before :=
      ⟨st0, a0, done, acts ++ post, inputs, by simpa using edge, eq, from_, came⟩
    have grown : S.perform act = st0.applyAll (done ++ [act]) := by
      rw [State.applyAll_append, ← eq]
      rfl
    refine ih rest (done ++ [act]) post grown (by simpa using edge) (came.append ?_) wf' formed.2 ⟨v, hv⟩
      (act_apart laws wf formed.1 one sep) (trail_act K on hu cover fresh one wf formed.1 sep T)
    rw [← eq]
    exact head

/-- The trail where the acts of an edge begin (`EdgeFrom`). After a call that the row
makes in place it is that of the acts that evaluate the call's arguments: the arrival
after the call has the same store. -/
theorem trail_from (K : RowFacts R w permits src env start received m prior s f i j body fn b n o rt)
    (outside : EntryRecords.OutsideRefs (R.reading src m prior s f).entry f.readAct)
    {st0 : State (R.setting src)} {a0 : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
    (from_ : EdgeFrom R src m prior s f st0 a0 inputs) (some_ : ∃ v, inputs v) :
    ∃ t D O, Trail R w src m f fn.boundary o rt st0 a0 t D O := by
  have start : ∀ S, Trail R w src m f fn.boundary o rt S (R.reading src m prior s f) m.store [] fun _ => False :=
    fun _ => ⟨.none, fun _ _ => rfl, fun _ h => (by cases h), fun _ _ _ _ _ _ h => h⟩
  cases from_ with
  | point => exact ⟨_, _, _, start _⟩
  | called q before after info S inputs args a1 targs own r into state stands taken =>
    obtain ⟨edge, formed, grown, called, roots⟩ := call_continues K.known K.premises.accepts into state
    obtain ⟨_, ⟨v, hv, _⟩, _⟩ := some_
    obtain ⟨_, t, D, O, T⟩ := trail_along K (.point S inputs state stands) taken [] [] rfl (by simpa using edge)
      (.nil _ _ _) (K.known.states _ _ state) formed ⟨v, hv⟩ (standing_apart K.known stands outside state)
      ⟨_, _, _, start _⟩
    exact ⟨t, D, O, T.along roots grown called rfl rfl⟩

/-- The trail of an arrival part of the way along an edge, where the run admits a
valuation. -/
theorem trail_on (K : RowFacts R w permits src env start received m prior s f i j body fn b n o rt)
    (outside : EntryRecords.OutsideRefs (R.reading src m prior s f).entry f.readAct)
    {acts : List (Act (R.setting src))} {held : SValuation → Prop} (on : OnEdge R src m prior s f acts st a held)
    (some_ : ∃ v, held v) :
    st.WellFormed = true ∧ st.actsFormed acts = true ∧ Separate st a ∧
      ∃ t D O, Trail R w src m f fn.boundary o rt st a t D O := by
  have laws := K.premises.laws
  obtain ⟨st0, a0, before, after, inputs, edge, rfl, from_, came⟩ := on
  have formed := transfers_formed R src K.premises.accepts K.premises.reads _ _ _ edge
  rw [FormsProof.actsFormed_append, FormsProof.actsFormed_append, Bool.and_eq_true, Bool.and_eq_true] at formed
  obtain ⟨wf0, apart⟩ := begins_apart K.known K.premises.accepts outside from_
  obtain ⟨w, hw⟩ := some_
  obtain ⟨u, hu, _⟩ := Identities.acts_keep laws came wf0 formed.1.1 w hw
  exact ⟨FormsProof.acts_wellFormed laws wf0 formed.1.1, formed.1.2,
    trail_along K from_ came [] (acts ++ after) rfl (by simpa using edge) (.nil _ _ _) wf0 formed.1.1 ⟨w, hw⟩
      (apart ⟨u, hu⟩) (trail_from K outside from_ ⟨u, hu⟩)⟩

/-! ## The places of the function's own roots -/

/-- A root that stands for no referent is at the activation's binding of its name. -/
theorem value_place (placed : RootsPlaced R src m prior s f a) {r : String} (none_ : referentBinding r = none) :
    a.place r = some (Place.binding f.readAct r) := by
  rcases placed r with eq | ⟨some_, _⟩
  · exact eq.trans (FormsProof.reading_place none_)
  · exact absurd none_ some_

/-- A constant's root is at the constant's own storage. -/
theorem constant_place (placed : RootsPlaced R src m prior s f a) {r c : String} (constant : constantOfRoot r = some c) :
    a.place r = some ⟨.constant c, []⟩ := by
  cases constantOfRoot_some constant
  rcases placed (State.constRootName c) with eq | ⟨_, plain, _⟩
  · exact eq.trans (FormsProof.reading_constant c)
  · rw [constantOfRoot_name] at plain
    cases plain

/-- A root that stands for a referent is at an object's state, at the activation's
binding of its own name, or outside the activation, as a constant's is. -/
theorem state_place (reach : ParametersReach R w src m prior s f body fn b n o rt)
    (outside : EntryRecords.OutsideRefs (R.reading src m prior s f).entry f.readAct)
    (placed : RootsPlaced R src m prior s f a) {r x : String} (some_ : referentBinding r = some x) {q : Place}
    (hq : a.place r = some q) :
    (∃ o, q.root = .state o) ∨ q = Place.binding f.readAct r ∨ outsideAct f.readAct q = true := by
  rcases placed r with eq | ⟨_, _, o, eq⟩
  · rw [eq] at hq
    have hq : placesAt (R.reading src m prior s f).entry
        ((((R.recordsOf src (m :: prior)).bind fun w => w.get (recordKey s f)).map (·.opened)).getD []) f.readAct
        referentBinding r = some q := hq
    unfold placesAt at hq
    rw [some_] at hq
    dsimp only at hq
    split at hq
    · next constant =>
      cases hq
      rw [rootPlace_of _ constant]
      exact .inr (.inr rfl)
    split at hq
    · rename_i p found
      cases hq
      cases hw : R.recordsOf src (m :: prior) with
      | none => simp [hw] at found
      | some records =>
        cases hr : records.get (recordKey s f) with
        | none => simp [hw, hr] at found
        | some record =>
          simp only [hw, hr, Option.bind_some, Option.map_some, Option.getD_some] at found
          obtain ⟨o, eq⟩ := reach.opened records hw record hr r q found
          exact .inl ⟨o, by rw [eq]⟩
    · split at hq
      · cases hq
        exact .inr (.inl rfl)
      · refine .inr (.inr ?_)
        unfold referredPlace at hq
        split at hq
        · rename_i q0 ks get
          cases hq
          exact List.all_eq_true.1 (outside x _ [q] get rfl).1 q List.mem_cons_self
        · rename_i c es ks get
          cases hq
          exact List.all_eq_true.1 (outside x _ es get rfl).2 c.toPlace
            (by simp [Held.support, RefSupport.places, Held.base])
        · cases hq
  · rw [eq] at hq
    cases hq
    exact .inl ⟨o, rfl⟩

theorem value_state (reach : ParametersReach R w src m prior s f body fn b n o rt)
    (outside : EntryRecords.OutsideRefs (R.reading src m prior s f).entry f.readAct)
    (placed : RootsPlaced R src m prior s f a) {r r' x : String} (none_ : referentBinding r = none)
    (some_ : referentBinding r' = some x) {q q' : Place} (hq : a.place r = some q) (hq' : a.place r' = some q') :
    q.root ≠ q'.root := by
  rw [value_place placed none_] at hq
  cases hq
  rcases state_place reach outside placed some_ hq' with ⟨o, eq⟩ | eq | out
  · intro same
    rw [eq] at same
    cases same
  · intro same
    rw [eq] at same
    have same : r = r' := (Root.binding.inj same).2
    rw [same, some_] at none_
    cases none_
  · exact own_apart out

/-- Two roots of the function's own, at neither of which the state observes a
referent, are apart where no two opened states are at the second's place. -/
theorem ordinary_apart (reach : ParametersReach R w src m prior s f body fn b n o rt)
    (outside : EntryRecords.OutsideRefs (R.reading src m prior s f).entry f.readAct)
    (placed : RootsPlaced R src m prior s f a) {r r' : String} (has : HasRoot st r)
    (has' : HasRoot st r') (none_ : st.formal? r = none) (none' : st.formal? r' = none) (ne : r ≠ r')
    {q q' : Place} (once : OpenedOnce st a q'.root) (hq : a.place r = some q) (hq' : a.place r' = some q') : q.root ≠ q'.root := by
  cases ref : referentBinding r with
  | none =>
    cases ref' : referentBinding r' with
    | none =>
      rw [value_place placed ref] at hq
      rw [value_place placed ref'] at hq'
      cases hq
      cases hq'
      exact fun same => ne (Root.binding.inj same).2
    | some x' => exact value_state reach outside placed ref ref' hq hq'
  | some x =>
    cases ref' : referentBinding r' with
    | none => exact (value_state reach outside placed ref' ref hq' hq).symm
    | some x' =>
      obtain ⟨u, mem⟩ := has
      obtain ⟨u', mem'⟩ := has'
      exact fun same => ne (once (r, u) mem (r', u') mem' none_ none' (by rw [ref]; simp) (by rw [ref']; simp) q q'
        hq hq' same rfl)

/-! ## The write -/

/-- A write of the function's own that is attributed to the row is apart from what every
other root of the state reads. -/
theorem write_apart (K : RowFacts R w permits src env start received m prior s f i j body fn b n o rt)
    (outside : EntryRecords.OutsideRefs (R.reading src m prior s f).entry f.readAct)
    {act : Act (R.setting src)} {held : SValuation → Prop} (on : OnEdge R src m prior s f [act] st a held)
    (placed : RootsPlaced R src m prior s f a) {v : SValuation} (hv : held v)
    (cover : CoversUnder (R.setting src) st a v)
    (own : act.writes = true) {p : Place} {c : Option Held}
    (at_ : WrittenAt st v a p c act) {r0 : String} (into : WritesInto st v r0 act) {store : Store}
    (put : a.store.put p c = some store) (attributed : attributedWrite st a r0 p true = true) :
    PlaceApart st a r0 p := by
  letI := R.bodyTypes src
  have laws := K.premises.laws
  obtain ⟨wf, formed, sep, t, D, O, T⟩ := trail_on K outside on ⟨v, hv⟩
  simp only [State.actsFormed, Bool.and_true] at formed
  have rooted := formed_rooted formed own
  obtain ⟨ver0, p0, mem0, hver0, hp0, root⟩ := written_root laws wf cover formed at_ into put
  refine List.all_eq_true.2 fun ⟨r, ver⟩ mem => ?_
  show (r == r0 || match st.formal? r with
    | none => (a.place r).all fun q => !q.overlaps p
    | some d => protectedApart st a d ver p) = true
  by_cases same : r = r0
  · rw [same]
    simp
  rw [beq_eq_false_iff_ne.2 same, Bool.false_or]
  cases hd : st.formal? r with
  | none =>
    dsimp only
    cases hq : a.place r with
    | none => rfl
    | some q =>
      have unknown := (Iterations.formal?_known wf r).symm.trans hd
      have ne : q.root ≠ p.root := by
        rw [root]
        cases hd0 : st.formal? r0 with
        | none =>
          have once := K.reach.writtenOnce act st a held on v hv cover p c at_
          rw [root] at once
          exact ordinary_apart K.reach outside placed ⟨ver, mem⟩ ⟨ver0, mem0⟩ hd hd0 same once hq hp0
        | some d0 =>
          cases constant : constantOfRoot r with
          | none =>
            exact sep.roots r ⟨ver, mem⟩ unknown constant q hq r0 ⟨ver0, mem0⟩
              (by rw [← Iterations.formal?_known wf, hd0]; rfl) p0 hp0
          | some name =>
            rw [constant_place placed constant] at hq
            cases hq
            rw [← root]
            exact (K.reach.writtenPlain act st a held on v hv cover p c at_ name).symm
      show (!q.overlaps p) = true
      rw [FormalsApart.apart_of_root ne]
      rfl
  | some d =>
    dsimp only
    cases hd0 : st.formal? r0 with
    | none =>
      obtain ⟨ty, _, _, h, _, hty, F, _, under, _⟩ := formal_at K on cover rooted mem hd (t := a.store) fun _ _ => rfl
      obtain ⟨q, hq, _⟩ := cover.2.2.2.1 (r, ver) mem
      have hq : a.place r = some q := hq
      have ne : p0.root ≠ q.root := sep.roots r0 ⟨ver0, mem0⟩ ((Iterations.formal?_known wf r0).symm.trans hd0)
        (into_plain formed into) p0 hp0 r
        ⟨ver, mem⟩ (by rw [← Iterations.formal?_known wf, hd]; rfl) q hq
      refine protectedApart_of F.held hty F.typed fun y _ _ z hz => .of_apart (FormalsApart.apart_of_root ?_)
      obtain ⟨e, he, eq⟩ := physical_root hz
      rw [root, eq, under e he q hq]
      exact ne
    | some d0 =>
      obtain ⟨typed, source⟩ := written_placed K on hv cover rooted T at_ mem0 hver0 hp0 root hd0 attributed
      obtain ⟨ty, _, _, h, _, hty, F, content, _⟩ := formal_at K on cover rooted mem hd (T.at_ mem hd)
      have ne : d0.parameter ≠ d.parameter := by
        intro eq
        refine same ?_
        rw [sep.named r d (by rw [← Iterations.formal?_known wf]; exact hd),
          sep.named r0 d0 (by rw [← Iterations.formal?_known wf]; exact hd0), eq]
      rw [← protected_at (a := a) (b := { a with store := t }) F.held F.held rfl rfl content]
      exact formal_spared K.node.lawful K.node.cells T.wrote F K.node.whole K.node.below T.since hty typed ne source

/-- A write through a reference is attributed to the function's row. -/
theorem attributed_through (K : RowFacts R w permits src env start received m prior s f i j body fn b n o rt) {ref ver : String}
    {path : SPath} {wk : WriteKind} {held : SValuation → Prop}
    (on : OnEdge R src m prior s f [.through ref path wk ver] st a held) {v : SValuation} (hv : held v)
    (cover : CoversUnder (R.setting src) st a v) (wf : st.WellFormed = true)
    (formed : (Act.through ref path wk ver).formedIn st = true) {p : Place} {c : Option Held}
    (at_ : WrittenAt st v a p c (.through ref path wk ver)) {r : String}
    (into : WritesInto st v r (Act.through ref path wk ver)) {store : Store} (put : a.store.put p c = some store) :
    attributedWrite st a r p true = true := by
  have plain := Root.plain_of (K.reach.writtenPlain _ st a held on v hv cover p c at_)
  letI := R.bodyTypes src
  have laws := K.premises.laws
  have rooted : st.formalsRooted = true := formed_rooted formed rfl
  obtain ⟨u, p0, mem, hver, _, _⟩ := written_root laws wf cover formed at_ into put
  cases hd : st.formal? r with
  | none =>
    exact attributed_own plain hd
  | some d =>
    obtain ⟨⟨t, only, goes⟩, _⟩ := at_
    obtain ⟨t', only', eq⟩ := into
    rw [only] at only'
    have eq : r = t.root := by rw [eq, ← (List.cons.inj only').1]
    subst eq
    have among : t ∈ (st.targetsOf st.nodes.length ref).filter
        (RefTarget.selected v (evalAll (R.setting src) v st)) := by
      rw [only]
      exact List.mem_singleton.2 rfl
    obtain ⟨listed, selected⟩ := List.mem_filter.1 among
    obtain ⟨y, hy, writes, param, steps, l, x, X, res, sel, straight, stands, variants, fits, z, hz, under⟩ :=
      K.reach.reached ref path wk ver st a held on v hv cover t listed selected d hd p goes
    obtain ⟨ty, _, _, h, x', hty, F, _, _⟩ := formal_at K on cover rooted mem hd (t := a.store) fun _ _ => rfl
    rw [F.root] at sel
    cases sel
    obtain ⟨e, k, us, entry, res', sh, vals⟩ := OwnEntry.written_entry K.node.eff2 K.node.bound hy writes param
      steps res (w.callVal m f) (K.node.projection y hy _ param)
    have direct := (ViewsProof.stepwise_at steps res).2.1
    refine attributed_intro plain (OwnEntry.written_attributed (k := k) F.listed F.read entry res' sh vals hd F.held hver hty F.mode F.typed F.sel stands
      variants fits ?_ straight hz under fun e' l' ne above => ?_)
    · exact CallProof.deref_of.1 direct
    · obtain ⟨more, eq⟩ : ∃ more, p = e'.below (l' ++ more) := by
        obtain ⟨hr, more, hp⟩ := covers_iff.1 above
        refine ⟨more, ?_⟩
        cases p
        cases e'
        simp only [Place.below] at hr hp ⊢
        rw [hr, ← hp, List.append_assoc]
      rw [eq] at put
      obtain ⟨v0, _, _, at0, _, _⟩ := FitEdit.put_below (by simp [ne]) put
      simp only [ownedAt, at0, Option.isSome_some]

end DescribeProof.OwnWriteApart
end Kernel

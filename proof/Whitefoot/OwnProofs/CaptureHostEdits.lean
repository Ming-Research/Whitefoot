module

public import Whitefoot.OwnProofs.CaptureDelivery
public import Whitefoot.OwnProofs.HostWaits

/-! # Preserve each caller's choice through the host's individual writes -/

@[expose] public section


namespace Kernel.CaptureArrival

open HostSites HostWrites Strands

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]
  {R : SeqRun C P Ty} {T : Frames P Ty} {m n N M : Machine P} {s : StrandId} {hs : List ObjId}

/-- The proof follows the actual writes in order. Each caller can replay
the same edits with its own path history and target map. -/
inductive HostEdits (R : SeqRun C P Ty) (T : Frames P Ty) : Store → Store → Prop where
  | done {u} : HostEdits R T u u
  | more {N M : Machine P} {s hs L q ty v u}
      (level : Level R T N L) (place : Lands R T N.store q ty)
      (fit : fitsTy R.tc ty v = true) (one : lifecycleWrite N s hs q (.owned v) = .ok M)
      (tail : HostEdits R T M.store u) : HostEdits R T N.store u

theorem HostEdits.paths {v : Valuation} {u w : Store} {g : Frame P} {b : Body Ty} {a : AState Ty}
    {tracks : Holder Ty → Loc Ty → Prop} {G : TargetMap}
    (edits : HostEdits R T u w) (reach : R.Reached m) (static : T.Static R)
    (here : T.At R g b a)
    (prior : Paths tracks R.tc v u (R.rootTy T.all u) g.act G b a) :
    Paths tracks R.tc v w (R.rootTy T.all w) g.act G b a := by
  induction edits with
  | done => exact prior
  | more level place fit one _ ih =>
    have write := written (law_of reach) level place fit one
    apply ih
    rw [wrote_types reach static write (gs := T.all) (fun _ h => h)]
    exact prior.put write.closed (law_of reach) level.rests.ranges write.put write.fixed write.unfrozen write.typed
      (place.site _ _ _ here).clear (free_of reach static write here (level.rests.names _ _ _ here))

theorem HostEdits.delivery {d : RowDone C P Ty} {u w : Store}
    {entry : Holder Ty → Loc Ty → Prop} {G : TargetMap}
    {chosen : Holder Ty → Option (RowSelection Ty)}
    (edits : HostEdits d.R T u w) (static : T.Static d.R)
    (here : T.At d.R d.f d.b d.output)
    (prior : Delivery d entry G chosen u (d.R.rootTy T.all u)) :
    Delivery d entry G chosen w (d.R.rootTy T.all w) := by
  induction edits with
  | done => exact prior
  | more level place fit one _ ih =>
    have write := written (law_of d.reached) level place fit one
    apply ih
    rw [wrote_types d.reached static write (gs := T.all) (fun _ h => h)]
    exact prior.put write.closed (law_of d.reached) level.rests.ranges write.put write.fixed write.unfrozen write.typed
      (place.site _ _ _ here).clear (free_of d.reached static write here (level.rests.names _ _ _ here))

private theorem pairs (reach : R.Reached m) (static : T.Static R) {dest : Place} :
    ∀ (ps : List (Place × Ty)) (xs : List (Place × Held)) {N : Machine P},
      Gives R.tc ps xs → Level R T N [dest] → (∀ p ∈ ps, Lands R T N.store p.1 p.2) →
      ps.Pairwise (fun p p' => UpdateReturn.Aside R.tc p.2 p.1 p'.1) →
      (∀ p ∈ ps, UpdateReturn.Aside R.tc p.2 p.1 dest) →
      writePairs N s hs xs = .ok M → HostEdits R T N.store M.store
  | _, [], _, _, _, _, _, _, ok => by
    simp only [writePairs, Except.ok.injEq] at ok
    rw [ok]
    exact .done
  | [], _ :: _, _, given, _, _, _, _, _ => given.elim
  | (q, t) :: ps, (q', x) :: xs, _, given, level, lands, apart, aside, ok => by
    obtain ⟨rfl, ⟨v, rfl, fit⟩, given⟩ := given
    simp only [writePairs] at ok
    split at ok
    · rename_i mid one
      obtain ⟨first, rest⟩ := List.pairwise_cons.mp apart
      have away := aside _ List.mem_cons_self
      obtain ⟨next, kept⟩ := write_one (L := [dest]) reach static level (lands _ List.mem_cons_self) fit one
        (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h)
        (fun p h => by rw [List.mem_singleton.mp h]; exact away)
      exact .more level (lands _ List.mem_cons_self) fit one (pairs reach static ps xs given next
        (fun p h => kept p.1 p.2 (lands p (List.mem_cons_of_mem _ h)) (first p h)) rest
        (fun p h => aside p (List.mem_cons_of_mem _ h)) ok)
    · cases ok

theorem host_pairs {dest : Place} {writes : List Place} {gives : List Held} {outcome : Held}
    (reach : R.Reached m) (static : T.Static R) (ready : HostSites.Ready R T N.store dest writes gives outcome)
    (level : Level R T N [dest]) (ok : writePairs N s hs (writes.zip gives) = .ok M) :
    HostEdits R T N.store M.store := by
  obtain ⟨_, _, _, _, _, ps, _, given, lands, apart, aside⟩ := ready.last
  exact pairs reach static ps _ given level lands apart aside ok

variable {x : Strand P} {k : Nat} {dest : Place} {writes : List Place} {p : P}
  {f : Frame P} {rest : List (Frame P)} {b : Body Ty} {a : AState Ty}

theorem host_production (reach : R.Reached m) (run : R.AgreedRun m)
    (mem : x ∈ m.strands) (mode : x.mode = .host k dest writes p none)
    (stands : Stands R x f rest b a) (step : stepAt R.code R.env m (.host x.id) = some n) :
    HostEdits R (framesAt R m x f rest b a) m.store n.store := by
  obtain ⟨_, _, _, _, _, live, _⟩ := HostCalls.produced_strands step
  have ready := (awaits_waiting reach run mem mode f rest b a stands).2 rfl
  have level := level_waiting reach run live mem mode stands
  obtain ⟨vs, u, wrote, eq⟩ := OtherRoots.produced_event reach mem mode step
  rw [eq]
  have emit := Level.emit level x.id
    (k := .hostProduce k (R.env.inputs.hostOutcome x.origin k) vs) trivial
  have edits := host_pairs (outcome := R.env.inputs.hostOutcome x.origin k) reach (stands.static reach mem)
    (by rw [Machine.emit_store]; exact ready) emit wrote
  rw [Machine.emit_store] at edits
  exact edits

theorem host_resume {produced : Option Held} (reach : R.Reached m) (run : R.AgreedRun m)
    (found : m.strand? s = some x) (empty : x.pending = [])
    (mode : x.mode = .host k dest writes p produced) (stands : Stands R x f rest b a)
    (step : stepBy R.code R.env m s = some n) :
    HostEdits R (framesAt R m x f rest b a) m.store n.store := by
  obtain ⟨u, e, taken, rfl⟩ := ConsumeKeeps.stepBy_commit step
  obtain ⟨live, ⟨y, look, going⟩, more⟩ := stepStrand_next_shape taken
  have eq := Option.some.inj (found.symm.trans look)
  subst y
  have mem : x ∈ m.strands := List.mem_of_find?_eq_some found
  obtain ⟨v, mid, given, wrote, rfl⟩ := HostCalls.resume_step live found going more empty mode taken
  have red : x.redirect = [] := ((reached_inv1 reach.1 reach.2.2.1).1.2.2 x mem).redirect
  rw [Strand.reached_nil red] at wrote
  obtain ⟨td, w, out, fit, lands⟩ := (awaits_waiting reach run mem mode f rest b a stands).1
  have value : v = .owned w := by
    rcases (HostCalls.supplied_waiting reach.1 reach.2.2.1 mem mode).2 with absent | supplied
    · cases absent.symm.trans given
    · rw [Option.some.inj (given.symm.trans supplied)]
      exact out
  rw [value] at wrote
  have level := Level.emit (level_waiting reach run live mem mode stands) s (k := .hostResume k) trivial
  have edits := HostEdits.more (u := mid.store) level (by rw [Machine.emit_store]; exact lands) fit wrote .done
  rw [Machine.emit_store] at edits
  exact edits

end Kernel.CaptureArrival

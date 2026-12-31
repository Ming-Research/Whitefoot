module

public import Whitefoot.LaunchTargets
public import Whitefoot.LaunchPrefix
public import Whitefoot.DescribeProof.RootTypes.Roots
public import Whitefoot.SafetyPremises.Common

/-! # Loop targets shared between the two readings [REF-1, OWN-7]

A site uses a printed source position, while a body uses a numbered
node. Keep both keys, including when the body node is zero. -/

@[expose] public section


namespace Kernel.LaunchTarget

open DescribeProof.RootTypes

private theorem noLetter (p : SPos) : 't' ∉ (toString p).toList := by
  intro h
  rcases position_chars p 't' h with h | h | h | h | h <;> exact absurd h (by decide)

private theorem chars (p : SPos) (x : String) :
    (targetName p x).toList = (x.toList ++ [' ', 'a']) ++ 't' :: ' ' :: (toString p).toList := by
  simp [targetName]
  change x.toList ++ (" at ".toList ++ (toString p).toList) = _
  simp only [show " at ".toList = [' ', 'a', 't', ' '] by decide, List.cons_append, List.nil_append]

theorem sameName {p q : SPos} {x y : String} (eq : targetName p x = targetName q y) :
    p = q ∧ x = y := by
  have h := congrArg String.toList eq
  rw [chars, chars] at h
  have same := split_last (by simp [noLetter p]) (by simp [noLetter q]) h
  have name := String.toList_injective (List.append_cancel_right same)
  rw [same] at h
  exact ⟨position_text (String.toList_injective (List.cons.inj (List.cons.inj
    (List.append_cancel_left h)).2).2), name⟩

private theorem different {r s : List Char} (hr : 't' ∉ r) (hs : '@' ∉ s) :
    ∀ a b : List Char, a ++ '@' :: r ≠ b ++ 't' :: s
  | [], [], eq => by cases eq
  | [], _ :: b, eq => by
    apply hr
    rw [(List.cons.inj eq).2]
    exact List.mem_append_right b List.mem_cons_self
  | _ :: a, [], eq => by
    apply hs
    rw [← (List.cons.inj eq).2]
    exact List.mem_append_right a List.mem_cons_self
  | _ :: a, _ :: b, eq => different hr hs a b (List.cons.inj eq).2

theorem binderDistinct (x y : String) (p q : SPos) : binderName x p ≠ targetName q y := by
  intro eq
  have h := congrArg String.toList eq
  rw [binder_chars, chars] at h
  exact different (noLetter p) (by simp [position_free q]) _ _ h

/-- Only the source keys are supplied by the ledger. -/
noncomputable def shared (native site : TargetMap) : TargetMap := by
  classical
  exact fun k => if ∃ p x, k = (0, targetName p x) then site k else native k

theorem sharedHeader (native site : TargetMap) (p : SPos) (x : String) :
    shared native site (0, targetName p x) = site (0, targetName p x) := by
  unfold shared
  exact ite_eq_left ⟨p, x, rfl⟩

theorem sharedNative (native site : TargetMap) (k : Nat × String)
    (away : ∀ p x, k ≠ (0, targetName p x)) : shared native site k = native k := by
  unfold shared
  exact ite_eq_right (by rintro ⟨p, x, eq⟩; exact away p x eq)

theorem sharedBinder (native site : TargetMap) (k : Nat) (x : String) (p : SPos) :
    shared native site (k, binderName x p) = native (k, binderName x p) :=
  sharedNative native site _ fun q y eq => binderDistinct x y p q (congrArg Prod.snd eq)

theorem sharedParameter (native site : TargetMap) (k : Nat) (x : String) (plain : ' ' ∉ x.toList) :
    shared native site (k, x) = native (k, x) := by
  apply sharedNative
  intro p y eq
  have name : x = targetName p y := congrArg Prod.snd eq
  apply plain
  rw [name, chars]
  simp

/-- The only target lookup performed by a location. -/
def Agrees (a b : TargetMap) : Loc String → Prop
  | .path _ => True
  | .cover _ t _ _ => a t = b t

theorem siteKey (native site : TargetMap) (p : SitePlace) :
    Agrees (shared native site) site p.loc := by
  unfold SitePlace.loc
  split
  · trivial
  · split
    · trivial
    · exact sharedHeader ..

variable {a b : TargetMap} {l : Loc String}

theorem Agrees.mapped (h : Agrees a b l) (g : Sym → Sym) : Agrees a b (l.mapSyms g) := by
  cases l <;> exact h

theorem Agrees.during (h : Agrees a b l) : Agrees a b l.duringCall := by
  cases l <;> exact h

theorem Agrees.position (h : Agrees a b l) {z : Loc String} (mem : z ∈ l.positionReads siteCells) :
    Agrees a b z := by
  cases l with
  | path =>
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    trivial
  | cover =>
    rcases List.mem_append.mp mem with anchor | suffix
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp anchor
      trivial
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp suffix
      exact h

theorem Agrees.select (h : Agrees a b l) (v : Valuation) (s : Store) (act : ActId) :
    l.select siteCells v s act a = l.select siteCells v s act b := by
  cases l with
  | path => rfl
  | cover p t ss m =>
    change a t = b t at h
    simp only [Loc.select, h]

noncomputable def sharedReading (native : Machine SourcePt → Frame SourcePt → TargetMap)
    (r : LaunchReading SourcePt SitePlace String) : LaunchReading SourcePt SitePlace String :=
  { r with targets := fun m f => shared (native m f) (r.targets m f) }

variable {c : Started SiteCode} {env : Env} {history : Machine SourcePt → Ledger}
    {m : Machine SourcePt} {f : Frame SourcePt}

private theorem literals (ns : List Nat) (L : Ledger) (a : ActId) :
    ((ns.map SiteOffset.lit).map (launchOffset L a)).mapM id = some ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.map_cons, List.mapM_cons, ih]
    rfl

/-- A lookup by source key fixes both names at the actual arrival. The
whole path reads the same numbers in every activation, even after transfer. -/
theorem namedOrigin {ms : Nat → Machine SourcePt} {src : Nat → StepSource} {n : Nat}
    (h : Ledger.OnPrefix c env ms src n history) (loop : SPos) (r : String)
    {e : LastBound} {q : TargetPlace}
    (entry : (launchLedger c env (ms n) f history).headers f.act (targetName loop r) = some e)
    (path : e.whole = some q) :
    ∃ i ≤ n, ∃ g w rs,
      ((i < n ∧ rowFrame? (ms i) (src i) = some g) ∨ (i = n ∧ g = f)) ∧
      flowOf c.code.base.params c.code.base.source g.point = some w ∧
      (w.reads.stepAt w.names (w.nodeAt g.point)).header = some (loop, rs) ∧
      r ∈ rs ∧ e.target.loop ≠ some loop ∧ (history (ms i)).now w.reads g.act r = e ∧
      q.current = none ∧ q.place.steps.all isKept = true ∧
      ∃ v, ∀ L a, offsetValues (q.offsets.map (launchOffset L a)) = some v := by
  obtain ⟨i, le, g, w, p, rs, x, row, flow, header, find, fresh, incoming⟩ :=
    h.headerOrigin f (targetName loop r) e entry
  have eq : targetName p x = targetName loop r := by simpa using List.find?_some find
  obtain ⟨rfl, rfl⟩ := sameName eq
  rw [← incoming] at path
  obtain ⟨current, kept⟩ := (h.cut le).wholePath path
  obtain ⟨ns, numbers⟩ := ((h.cut le).wholeOrigin path).1
  refine ⟨i, le, g, w, rs, row, flow, header, List.mem_of_find?_eq_some find, fresh,
    incoming, current, kept, ?_⟩
  refine ⟨fun s => match s with
    | .at j => ns[j]?.getD 0
    | _ => 0, ?_⟩
  intro L a
  rw [numbers, offsetValues, literals]
  rfl

private theorem stands (native : Machine SourcePt → Frame SourcePt → TargetMap)
    (p : SitePlace) (v : Valuation)
    (h : (sharedReading native (siteReading c env history)).Stands m f v p.loc.duringCall) :
    (siteReading c env history).Stands m f v p.loc.duringCall := by
  have same := (siteKey (native m f) ((siteReading c env history).targets m f) p).during
  generalize p.loc.duringCall = u at same h ⊢
  obtain ⟨held, target⟩ := h
  cases u with
  | path => exact ⟨held, target⟩
  | cover _ t _ _ =>
    dsimp only [Agrees] at same
    dsimp only [sharedReading, Loc.heldAt, Loc.targetHeld] at held target
    rw [same] at held target
    exact ⟨held, target⟩

theorem sharedFacts (native : Machine SourcePt → Frame SourcePt → TargetMap)
    (facts : LaunchFactsHoldAt c.code.judges (siteReading c env history) m f) :
    LaunchFactsHoldAt c.code.judges (sharedReading native (siteReading c env history)) m f := by
  have compared : ∀ p q ask l l' v w,
      (sharedReading native (siteReading c env history)).Compared c.code.judges m f p q ask l l' v w →
      (siteReading c env history).Compared c.code.judges m f p q ask l l' v w := by
    rintro p q ask l l' v w ⟨k, j, pair, first, second⟩
    exact ⟨k, j, ⟨pair.different, pair.first, pair.second, by cases ask <;> exact pair.asked,
      pair.firstLoc, pair.secondLoc⟩, first, second⟩
  refine ⟨facts.cells, ?_, ?_, ?_, ?_, facts.references⟩
  · intro p q ask l l' v w pair
    exact facts.joins p q ask l l' v w (compared _ _ _ _ _ _ _ pair)
  · intro p q ask l l' v w pair
    exact facts.answers p q ask l l' v w (compared _ _ _ _ _ _ _ pair)
  · intro p q ask l l' v w pair
    exact facts.made p q ask l l' v w (compared _ _ _ _ _ _ _ pair)
  · intro p q ask l l' v w pair
    have orig := compared _ _ _ _ _ _ _ pair
    obtain ⟨_, _, named, _, _⟩ := orig
    have left : p.loc = l := Option.some.inj named.firstLoc
    have right : q.loc = l' := Option.some.inj named.secondLoc
    subst l l'
    intro _ _ apart first second
    exact facts.apart p q ask _ _ v w (compared _ _ _ _ _ _ _ pair) apart
      (stands native p v first) (stands native q w second)

/-- Install the selected source keys without changing the valuation,
the realization layout or any native binder lookup. -/
noncomputable def withHeaders {R : Reader} (w : Witness R)
    (src : SourceProgram) (start : EntryStart) (received : start.Formed)
    (env : Env) (history : Machine SourcePt → Ledger) : Witness R :=
  let site := siteReading (R.started src start received) env history
  { w with targets := fun u g => shared (w.targets u g) (site.targets u g) }

theorem witnessHeader {R : Reader} (w : Witness R)
    (src : SourceProgram) (start : EntryStart) (received : start.Formed)
    (env : Env) (history : Machine SourcePt → Ledger) (m : Machine SourcePt) (f : Frame SourcePt)
    (p : SPos) (x : String) :
    ((withHeaders w src start received env history).launchReading src).targets m f (0, targetName p x) =
      (siteReading (R.started src start received) env history).targets m f (0, targetName p x) :=
  sharedHeader (w.targets m f) _ p x

noncomputable def sourceAs {Q T : Type} (places : Q = SitePlace) (types : T = String)
    (c : Started SiteCode) (env : Env) (history : Machine SourcePt → Ledger) :
    LaunchReading SourcePt Q T := by
  subst Q T
  exact siteReading c env history

/-- Use the given history in the offset reading as well as the shared
targets. The reader still supplies its own views and judgments. -/
noncomputable def install {R : Reader} (w : Witness R)
    (src : SourceProgram) (start : EntryStart) (received : start.Formed)
    (env : Env) (history : Machine SourcePt → Ledger)
    (places : R.OverlapPlace = SitePlace) (types : R.BodyTy = String) : Witness R :=
  { withHeaders w src start received env history with
    atLaunch := sourceAs places types (R.started src start received) env history }

private theorem sourceFacts {Q T : Type} [dec : DecidableEq T] (places : Q = SitePlace) (types : T = String)
    (native : Machine SourcePt → Frame SourcePt → TargetMap)
    (view : SourcePt → SiteView Q) (judge : Judges Q)
    (views : HEq view c.code.launchView) (judges : HEq judge c.code.judges)
    (facts : LaunchFactsHoldAt c.code.judges (siteReading c env history) m f) :
    LaunchFactsHoldAt judge
      { sourceAs places types c env history with
        views := view
        targets := fun u g => shared (native u g) ((siteReading c env history).targets u g) } m f := by
  let canonical : DecidableEq String := inferInstance
  have transported := sharedFacts native facts
  subst Q T
  have same : dec = canonical := Subsingleton.elim _ _
  subst dec
  have hv := eq_of_heq views
  have hj := eq_of_heq judges
  subst view judge
  exact transported

theorem witnessFacts {R : Reader} (w : Witness R)
    (src : SourceProgram) (start : EntryStart) (received : start.Formed)
    (env : Env) (history : Machine SourcePt → Ledger)
    (places : R.OverlapPlace = SitePlace) (types : R.BodyTy = String)
    (views : HEq (R.views src) (R.started src start received).code.launchView)
    (judges : HEq (R.judges src) (R.started src start received).code.judges)
    (facts : LaunchFactsHoldAt (R.started src start received).code.judges
      (siteReading (R.started src start received) env history) m f) :
    LaunchFactsHoldAt (R.judges src)
      ((install w src start received env history places types).launchReading src) m f :=
  sourceFacts (c := R.started src start received) (env := env) (history := history)
    places types w.targets (R.views src) (R.judges src) views judges facts

/-- At a pending launch use the selected steps for the run. A stopped
machine has no member observations and needs only the frame evidence. -/
theorem prefixFacts {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    {prog : Prog T K} {r : Realization T SourcePt}
    {ms : Nat → Machine SourcePt} {steps : Nat → StepSource} {n : Nat}
    (path : Ledger.OnPrefix c env ms steps n history)
    (order : NoneTaken (ms n)) (launch : LaunchingAt c env (ms n) f)
    (frames : FramesHoldReferencesAt (ms n)) (owners : LaunchFrame.Owners (ms n) f)
    (active : (ms n).ended = none →
      StateLaws (siteStateSetting c.code.base.source) ∧
      LaunchFrame.Reading c env prog r ms n f history ∧
      ∀ j ≤ n, NoneTaken (ms j) → KeptRowApartAt c env prog r (ms j)) :
    LaunchFactsHoldAt c.code.judges (siteReading c env history) (ms n) f := by
  by_cases done : (ms n).ended = none
  · obtain ⟨laws, reading, rows⟩ := active done
    exact LaunchFrame.facts (ms := ms) (n := n) (prog := prog) (r := r) order launch
      ⟨laws, frames, reading, ⟨path.start, fun i lt => ⟨steps i, path.taken i lt⟩⟩, rows⟩
  · exact LaunchFrame.ended launch done frames owners history

#print axioms prefixFacts
#print axioms witnessFacts
#print axioms namedOrigin
#print axioms sharedFacts
#print axioms witnessHeader

end Kernel.LaunchTarget

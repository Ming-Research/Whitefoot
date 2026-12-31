import Fixtures.RowsRealized
import Whitefoot.Literal
import Whitefoot.LaunchViewsProof
import Fixtures.FormedReferences
import Whitefoot.LaunchKeys
import Whitefoot.LaunchFormations
import Whitefoot.LaunchPrefix
import Whitefoot.LaunchObservations
import Whitefoot.LaunchAccessKeys
import Whitefoot.LaunchHistory
import Whitefoot.LaunchQuotients

/-! # Reading a saved target at a launch [REF-1]

Compare the actual binding on arrival with the ledger's reconstruction.
The second walk needs the same root and captured offsets, and the shapes
of the storage it visits. -/

namespace FormedReferences.LaunchTargets

open Kernel DerivedSites

/-- Specialization cannot change a failed route into a selected one. -/
example {σ : RelSetting} {fr : RelFrame σ} {f : Fact} (miss : ¬ f.Selected fr)
    (c : RangeClause) (x : String) (j : Nat) :
    ¬ (quotientInstance f c x j).Selected fr := miss

example : LaunchQuotient.InRange (2 ^ 64 - 1) ∧ ¬ LaunchQuotient.InRange (2 ^ 64) := by
  unfold LaunchQuotient.InRange
  decide

example {σ : StateSetting} {s : State σ}
    (plain : ∀ f ∈ s.facts, rowFamily f = none) (o : Obligation) :
    rowProblem s o = some s :=
  LaunchQuotient.unchanged plain o

/-- Both rounds take the family from the original state. No selected
fact or post-selection model is supplied by the caller. -/
example {σ : StateSetting} {s u : State σ} {o : Obligation}
    {fr : RelFrame σ.toRelSetting} {v : SValuation}
    (model : ModelsUnder σ s fr v) (formed : LaunchQuotient.Families s.facts)
    (chosen : rowProblem s o = some u) :
    ModelsUnder σ u fr v :=
  LaunchQuotient.problemModel model formed chosen

/-- Both projections of the reading must use the ledger for this turn. -/
example {c : Started SiteCode} {e : Env} {ms : Nat → Machine SourcePt} {src : Nat → StepSource}
    {n : Nat} {history : Machine SourcePt → Ledger} (h : Ledger.OnPrefix c e ms src n history)
    (f : Frame SourcePt) (t : Nat × String) (k : Nat) (p : SitePlace) (v : Valuation)
    (value : (siteReading c e (history := history)).value (ms n) f k p v) :
    let L := (Ledger.along c ms src n).atLaunch c.code.base.params c.code.base.source f
    (siteReading c e (history := history)).targets (ms n) f t =
      headerTarget L (siteStore c.code.base.source L (ms n) f) f.act t.2 ∧
    ∀ i o, p.offsets[i]? = some o → p.localOffset o = false → launchOffset L f.act o = some (v (.at i)) := by
  dsimp only
  rw [← h.recorded n (Nat.le_refl _)]
  exact ⟨rfl, value.1⟩

/-- A saved entry, including one inherited by a member, must come from
a header in this prefix. The current row may itself pass that header. -/
example {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt} {src : Nat → StepSource}
    {n : Nat} {history : Machine SourcePt → Ledger} (h : Ledger.OnPrefix c env ms src n history)
    (f : Frame SourcePt) (key : String) (e : LastBound)
    (entry : (launchLedger c env (ms n) f history).headers f.act key = some e) :
    ∃ i ≤ n, ∃ g w loop rs r,
      ((i < n ∧ rowFrame? (ms i) (src i) = some g) ∨ (i = n ∧ g = f)) ∧
      flowOf c.code.base.params c.code.base.source g.point = some w ∧
      (w.reads.stepAt w.names (w.nodeAt g.point)).header = some (loop, rs) ∧
      (rs.find? fun x => targetName loop x == key) = some r ∧
      e.target.loop ≠ some loop ∧ (history (ms i)).now w.reads g.act r = e := by
  exact h.headerOrigin f key e entry

/-- After transfer the original whole path reads the same numbers,
even if the member has its own binding for the index. -/
example {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt} {src : Nat → StepSource}
    {n : Nat} {history : Machine SourcePt → Ledger} (h : Ledger.OnPrefix c env ms src n history)
    (f : Frame SourcePt) (loop : SPos) (r : String) (e : LastBound) (q : TargetPlace)
    (entry : (launchLedger c env (ms n) f history).headers f.act (targetName loop r) = some e)
    (path : e.whole = some q) :
    ∃ i ≤ n, ∃ g : Frame SourcePt, ∃ w : RefFlow,
      (history (ms i)).now w.reads g.act r = e ∧
      ∃ v, offsetValues (q.offsets.map (launchOffset (history (ms i)) g.act)) = some v ∧
        offsetValues (q.offsets.map (launchOffset (launchLedger c env (ms n) f history) f.act)) = some v := by
  obtain ⟨i, le, g, w, _, _, _, _, _, _, incoming, _, _, v, numbers⟩ :=
    LaunchTarget.namedOrigin h loop r entry path
  exact ⟨i, le, g, w, incoming, v, numbers _ _, numbers _ _⟩

/-- The whole path predates the header. Even if the visible description
was shortened, every offset in the whole path is a formation literal. -/
example {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt} {src : Nat → StepSource}
    {n : Nat} {history : Machine SourcePt → Ledger} (h : Ledger.OnPrefix c env ms src n history)
    (f : Frame SourcePt) (key : String) (e : LastBound) (q : TargetPlace)
    (entry : (launchLedger c env (ms n) f history).headers f.act key = some e)
    (path : e.whole = some q) :
    (∃ ns : List Nat, q.offsets = ns.map SiteOffset.lit) ∧
    ((∃ r, q = { place := ⟨.refParam r, []⟩ }) ∨
      ∃ i < n, ∃ g w r t,
        rowFrame? (ms i) (src i) = some g ∧
        flowOf c.code.base.params c.code.base.source g.point = some w ∧
        (w.reads.stepAt w.names (w.nodeAt g.point)).forms.lookup r = some t ∧
        (w.binds (w.nodeAt g.point) (ms i).store g ((history (ms i)).now w.reads g.act) r).whole =
          some q) := by
  obtain ⟨j, le, g, w, _, _, r, _, _, _, _, _, incoming⟩ := h.headerOrigin f key e entry
  rw [← incoming] at path
  obtain ⟨numbers, origin⟩ := (h.cut le).wholeOrigin path
  refine ⟨numbers, ?_⟩
  rcases origin with param | ⟨i, lt, frame, flow, tree, formed⟩
  · exact .inl ⟨r, param⟩
  · exact .inr ⟨i, Nat.lt_of_lt_of_le lt le, frame, flow, r, tree, formed⟩

/-- A whole path always retains its complete selectors through copies,
even when the visible target is a cover. -/
example {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt} {src : Nat → StepSource}
    {n : Nat} {history : Machine SourcePt → Ledger} (h : Ledger.OnPrefix c env ms src n history)
    {d : FnReads} {a : ActId} {r : String} {q : TargetPlace}
    (path : ((history (ms n)).now d a r).whole = some q) :
    q.current = none ∧ q.place.steps.all isKept = true :=
  h.wholePath path

private def element (steps : List (StepR String)) (ns : List Nat) : TargetPlace :=
  { place := ⟨.refParam "p", steps⟩, offsets := ns.map SiteOffset.lit }

/-- A projection below `p^[4]` keeps 4 for the old step. The new step
reads 7 from the selection which the earlier reference has. -/
example (st : Store) (act : ActId) :
    concretize siteCells (LaunchTarget.numbersAs [4, 7]) st act
        (element [.index "array" 0, .index "array" 1] [4, 7]).place =
      (concretize siteCells (LaunchTarget.numbersAs [4]) st act (element [.index "array" 0] [4]).place).bind
        fun x => selStep siteCells (LaunchTarget.numbersAs [4, 7]) st x (.index "array" 1) :=
  LaunchTarget.wholeSelects (start := element [.index "array" 0] [4])
    (q := element [.index "array" 0, .index "array" 1] [4, 7]) (added := [.index "array" 1])
    [7] st act rfl rfl rfl

/-- The two ends of a range are numbered in source order. Exchanging
them, or reusing the old number for the new step, breaks the order. -/
example : LaunchTarget.InOrder (element [.range "array" 0 1] [2, 2]) ∧
    ¬ LaunchTarget.InOrder (element [.range "array" 1 0] [2, 2]) ∧
    ¬ LaunchTarget.InOrder (element [.index "array" 0, .index "array" 0] [4, 7]) := by
  unfold LaunchTarget.InOrder
  decide

example {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt} {src : Nat → StepSource}
    {n : Nat} {history : Machine SourcePt → Ledger} (h : Ledger.OnPrefix c env ms src n history)
    {d : FnReads} {a : ActId} {r : String} {q : TargetPlace}
    (path : ((history (ms n)).now d a r).whole = some q) : LaunchTarget.InOrder q :=
  h.wholeOrder path

/-- A live empty range has no element to use as a storage witness. -/
example {C P T : Type} [Code C P] [DecidableEq T] {d : RowRun C P T} {event : RowAccess d}
    {h : Holder T} {w : RowSelection T} {b : RunBase} {before : Store}
    {tc : TypeCells T} {rt : Root → Option T}
    (held : w.held.sel? = some (.elems b [])) (targets : w.held.targets = some w.targets)
    (keep : event.Keeps h w)
    (binding : RowEdit.bindingsKept d.f.act h.name w.loc.root event.access)
    (saved : LaunchTarget.Preserved tc rt before event.before d.f.act w.loc.root (.elems b [])) :
    LaunchTarget.Preserved tc rt before event.after d.f.act w.loc.root (.elems b []) :=
  saved.keeps held targets keep binding

/-- An old index survives a write to its binding. The new range uses
the two numbers read at this row, in source order. -/
example (w : RefFlow) (n : FlowNode) (st : Store) (f : Frame SourcePt)
    (now : String → LastBound) (r base : String) (t : Formation) (q : ResolvedPlace)
    (o : SiteOffset) (x y : String) (a b k : Nat)
    (forms : (w.reads.stepAt w.names n).forms.lookup r = some t)
    (through : t.base?.bind (through? w.reads.f n.1) = some base)
    (old : (w.leaves n now base).values = [some k])
    (read : w.reads.selection n.1 r t (w.leaves n now base).target.place = some q)
    (offsets : q.offsets = [o, .value x n.1, .value y n.1])
    (lo : countIn st f x = some a) (hi : countIn st f y = some b) :
    (w.binds n st f now r).values = [some k, some a, some b] := by
  apply LaunchTarget.formationNumbers (q := q) (prior := [k]) (suffix := [a, b]) forms
  · rw [through]
    exact old
  · rw [through]
    exact read
  · simp [offsets, lo, hi]

/-- Only accesses between the two cuts need to protect the live range. -/
example {C P T : Type} [Code C P] [DecidableEq T] (d : RowRun C P T)
    {p q : List (Ev T)} {s u : Store} {left right : List RowEvent}
    (start : d.boundary p s left) (finish : d.boundary q u right)
    (ordered : (RowEvent.accesses left).length ≤ (RowEvent.accesses right).length)
    (r : SRoot) (x : Sel) (tc : TypeCells T) (rt : Root → Option T)
    (between : ∀ e : RowAccess d, (RowEvent.accesses left).length ≤ (RowEvent.accesses e.prior).length →
      (RowEvent.accesses e.prior).length < (RowEvent.accesses right).length →
      ∃ (h : Holder T) (w : RowSelection T), w.loc.root = r ∧ w.held.sel? = some x ∧ w.held.targets = some w.targets ∧
        e.Keeps h w ∧ RowEdit.bindingsKept d.f.act h.name r e.access) :
    LaunchTarget.Preserved tc rt s u d.f.act r x :=
  LaunchTarget.preservedBetween d start finish ordered between

/-- Compare the actual site key with the owner's native node key.
The old walk uses the incoming ledger, before launch or any transfer. -/
example {T : Type} {tc : TypeCells T} {rt : Root → Option T} {holes : List Place}
    {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt} {src : Nat → StepSource}
    {n i : Nat} {history : Machine SourcePt → Ledger} (h : Ledger.OnPrefix c env ms src n history)
    (le : i ≤ n) (g f : Frame SourcePt) (w : RefFlow) (loop : SPos) (r : String)
    (e : LastBound) (q : TargetPlace) (v : Valuation) (x : Sel)
    (incoming : (history (ms i)).now w.reads g.act r = e)
    (owner : homeIn f.point.inside f.act r = g.act)
    (entry : (launchLedger c env (ms n) f history).headers f.act (targetName loop r) = some e)
    (path : e.whole = some q)
    (numbers : offsetValues (q.offsets.map (launchOffset (history (ms i)) g.act)) = some v)
    (held : ((ms i).store.root? (.binding g.act r)).bind Held.sel? = some x)
    (formed : shapedAlong siteCells v (launchStore (ms i) f) f.act q.place = true)
    (first : concretize siteCells v (launchStore (ms i) f) f.act q.place =
      some (LaunchTarget.named (LaunchFrame.rename f) x))
    (live : LaunchTarget.Live tc rt holes v (launchStore (ms i) f) (siteLaunchStore c env (ms n) f history)
      f.act q.place (LaunchTarget.named (LaunchFrame.rename f) x))
    (saved : LaunchTarget.Preserved tc rt (launchStore (ms i) f) (siteLaunchStore c env (ms n) f history)
      f.act q.place.root (LaunchTarget.named (LaunchFrame.rename f) x))
    (k : Nat) (G : TargetMap) :
    (siteReading c env history).targets (ms n) f (0, targetName loop r) =
      (TargetIdentities.renew k (ms i).store g.act G (k, r)).map (LaunchTarget.named (LaunchFrame.rename f)) :=
  LaunchTarget.liveTarget h le g f w loop r e q v x incoming owner entry path numbers held formed
    first live saved k G

/-- Neither a second loop of the same holder nor a second holder of the
same loop can replace the incoming record. -/
example {a b : SPos} {x y : String} (wrong : a ≠ b ∨ x ≠ y) :
    targetName a x ≠ targetName b y := by
  intro eq
  obtain ⟨rfl, rfl⟩ := LaunchTarget.sameName eq
  exact wrong.elim (fun h => h rfl) (fun h => h rfl)

/-- The node number zero is valid in both views. -/
example (native site : TargetMap) (p : SPos) (x : String) :
    LaunchTarget.shared native site (0, binderName x p) = native (0, binderName x p) ∧
    LaunchTarget.shared native site (0, targetName p x) = site (0, targetName p x) :=
  ⟨LaunchTarget.sharedBinder .., LaunchTarget.sharedHeader ..⟩

example {c : Started SiteCode} {env : Env} {history : Machine SourcePt → Ledger}
    {m : Machine SourcePt} {f : Frame SourcePt} (native : Machine SourcePt → Frame SourcePt → TargetMap)
    (facts : LaunchFactsHoldAt c.code.judges (siteReading c env history) m f) :
    LaunchFactsHoldAt c.code.judges
      (LaunchTarget.sharedReading native (siteReading c env history)) m f :=
  LaunchTarget.sharedFacts native facts

example (p : SitePlace) (native site : TargetMap) (v : Valuation) (store : Store) (a : ActId)
    (side : Sym → Sym) (l : Loc String)
    (read : l ∈ ((p.loc.mapSyms side).duringCall.positionReads siteCells)) :
    l.select siteCells v store a (LaunchTarget.shared native site) = l.select siteCells v store a site :=
  ((((LaunchTarget.siteKey native site p).mapped side).during.position read).select v store a)

/-- The source reading replaces an arbitrary previous launch reading.
Both the lookup and the six judgments must use this same witness. -/
example {R : Reader} (w : Witness R) (src : SourceProgram) (start : EntryStart)
    (received : start.Formed) (env : Env) (history : Machine SourcePt → Ledger)
    (places : R.OverlapPlace = SitePlace) (types : R.BodyTy = String)
    (views : HEq (R.views src) (R.started src start received).code.launchView)
    (judges : HEq (R.judges src) (R.started src start received).code.judges)
    (m : Machine SourcePt) (f : Frame SourcePt) (loop : SPos) (r : String)
    (facts : LaunchFactsHoldAt (R.started src start received).code.judges
      (siteReading (R.started src start received) env history) m f) :
    let u := LaunchTarget.install w src start received env history places types
    LaunchFactsHoldAt (R.judges src) (u.launchReading src) m f ∧
      u.targets m f (0, targetName loop r) =
        (siteReading (R.started src start received) env history).targets m f (0, targetName loop r) :=
  ⟨LaunchTarget.witnessFacts w src start received env history places types views judges facts,
    LaunchTarget.witnessHeader w src start received env history m f loop r⟩

/-- The launch prefix can satisfy NoneTaken. The solo observation
starts at a machine which cannot satisfy that same condition. -/
theorem soloTaken {c : Started SiteCode} {env : Env} {m start : Machine SourcePt}
    {f : Frame SourcePt} {k : Nat} {y : StrandId}
    (began : MemberStarts c env m f k y start) : ¬ NoneTaken start := by
  obtain ⟨key, listed, _, taken, _⟩ := began.member
  intro none
  have no : key.taken = false := none (y, key) listed
  rw [taken] at no
  cases no

#print axioms soloTaken

/-- The lower member fixes the state order. A certified comparison
cannot choose the reverse order, even if the state is absent. -/
example {c : Started SiteCode} {env : Env} {history : Machine SourcePt → Ledger}
    {f : Frame SourcePt} {k j : Nat} {p q : SitePlace} {ask : Option (List Stated)}
    {l r : Loc String}
    (pair : (siteReading c env history).Pair c.code.judges f.point k j p q ask l r) :
    (decide (j < k)) ∈ ordersOf ask :=
  LaunchFrame.actualOrder pair

/-- Two different iterations can see different values at the same
source offset. A literal comes from the launch. -/
example (c : Started SiteCode) (L : Ledger) (m : Machine SourcePt) (y : StrandId)
    (a : ActId) (r : String) (pos : SPos) :
    memberOffset c.code.base.params c.code.base.source m L y [some 2] 0 (.value r pos) = some 2 ∧
    memberOffset c.code.base.params c.code.base.source m L y [some 5] 0 (.value r pos) = some 5 ∧
    launchOffset L a (.lit 3) = some 3 :=
  ⟨rfl, rfl, rfl⟩

/-- A different prefix cannot make an unreachable outer statement
reachable. The child may have reached it on a different strand. -/
example {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {f : Frame SourcePt}
    {k : Nat} {p : SitePlace} (unreachable : ¬ Nonempty (SoloOffset.Visit c env m f k p (ledgerAt c env m)))
    (history : Machine SourcePt → Ledger) (v : Valuation) :
    ¬ SiteValue c env m f k p v history :=
  LaunchFrame.noVisit unreachable history v

/-- Missing state evidence cannot prove either a relational answer
or a claim that the two accesses are never both made. -/
example {src : Source} {R : SoloReader src} {p q : SitePlace} {ask : Option (List Stated)}
    (absent : pairMerged R ask.isSome p q = none) (x : Query String) (rel : x.isApart = false) :
    siteAnswers R ask p q x = false ∧ siteNever R ask p q = false :=
  LaunchFrame.missingMerge absent x rel

example {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {f : Frame SourcePt}
    {before L : Ledger} {p : SitePlace} {v : Valuation} {i k : Nat}
    {a : SoloOffset.Visit c env m f k p before} {r : String} {pos : SPos}
    (required : p.offsets[i]? = some (.value r pos)) (missing : a.seen[i]?.join = none) :
    ¬ LaunchFrame.Complete L a v := by
  intro read
  have got : a.seen[i]?.join = some (v (.at i)) := read i _ required
  rw [missing] at got
  cases got

example {src : Source} {p q : SitePlace} {s : SitePair} (found : sitePairOf src p q = some s)
    (outer : p.path.take p.depth = q.path.take q.depth) (held : p.withheld = q.withheld) :
    s.key false = p.key ∧ s.key true = q.key :=
  LaunchFrame.actualKeys found outer held

/-- For a source view the callers need no equality of the two keys. -/
example {base : SourceCodeK} {pt : SourcePt} {site : SourceSite} {k j : Nat}
    {p q : SitePlace} {s : SitePair} (here : (siteCodeOf base).siteAt pt = some site)
    (inner : ∀ path ∈ site.inner, path.take site.outer.length = site.outer)
    (first : ((siteCodeOf base).launchView pt).Lists k p)
    (second : ((siteCodeOf base).launchView pt).Lists j q)
    (found : sitePairOf base.source p q = some s) :
    s.key false = p.key ∧ s.key true = q.key :=
  LaunchFrame.sourceKeys here inner first second found

example : true ∉ ordersOf (some []) ∧ true ∈ ordersOf none ∧ false ∈ ordersOf none := by
  decide

private def memberFrame : Frame SourcePt :=
  let outer : ActId := ([], 0)
  let member : MemberAt := ⟨"main", [1], outer, [], [], [("a", outer)], []⟩
  { point := { fn := "main", pos := [1], caller := some (.member member) }, act := ([1], 0), origin := [] }

/-- Swapping owners must move the keyed base and both slots in order. -/
example :
    let a := Place.binding ([], 0) "a"
    let b := Place.binding memberFrame.act "a"
    LaunchTarget.named (LaunchFrame.rename memberFrame)
      (.elems ⟨a, true⟩ [a.below (Layout.slotPath 3), a.below (Layout.slotPath 1)]) =
      .elems ⟨b, true⟩ [b.below (Layout.slotPath 3), b.below (Layout.slotPath 1)] := by
  rfl

/-- Requiring a statement view at a pending counted launch rules out both
forms of iteration view, even before its first member has started. -/
theorem pendingLoop {T K C P Q : Type} [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P]
    {c : C} {env : Env} {prog : Prog T K} {r : Realization T P} {R : RunReading P Q T}
    {m : Machine P} {s : StrandId} {st : Strand P} {g : Frame P}
    {members : List (P × List (String × Held))} {cells : List Cell} {next : P}
    {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T}
    (running : RunningFrame c env m s st g) (site : AtSite c m st g members cells next)
    (choice : env.overlap g.origin (m.counts g.origin).sites = true) (node : AtNode prog r g.point fn i f b)
    (view : (∃ it, R.views g.point = .loop it) ∨ (∃ cert, R.views g.point = .certified cert)) :
    ¬ RunsViewedAt c env prog r R m := by
  intro viewed
  obtain ⟨xs, eq, _⟩ := (viewed s st g members cells next fn i f b running site choice node).1
  rw [eq] at view
  rcases view with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

/-- Equal empty selections need not give equal captured endpoints. -/
def emptyEntry (n : Nat) : LastBound :=
  let q : TargetPlace := { place := ⟨.binding "a", [.range arrayCell (.at 0) (.at 1)]⟩,
                           offsets := [.lit n, .lit n] }
  { target := { place := some q }, values := [some n, some n], whole := some q }

def empty (n : Nat) : Ledger :=
  { headers := fun _ key => if key == targetName [0] "r" then some (emptyEntry n) else none }

/-- Use the equations of the selected arrival for both endpoints. -/
example (n : Nat) (w : Valuation)
    (agree : Joins.HeaderAgree w (fun _ => n) 2 "r" (.binding "a") []
      [.range arrayCell (.at 0) (.at 1)]) :
    ∀ i, i < 2 → launchOffset (empty n) ([], 0) (.header [0] "r" (.binding "a") i) =
      some (w (.header 2 "r" (.binding "a") [.range] i)) := by
  intro i hi
  refine LaunchTarget.headerOffset (e := emptyEntry n) (j := 2) rfl rfl ⟨[], rfl⟩ agree ?_
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl <;> rfl

def emptyAt (n : Nat) : Bool :=
  let a := Place.binding ([], 0) "a"
  let s : Store := { roots := [(a.root, .owned (.fullArray [.int 64 false 0]))] }
  let L := empty n
  let x := headerTarget L s ([], 0) (targetName [0] "r")
  (x.map (·.capture [])) == some (.range a.run []) &&
    [0, 1].all fun i => launchOffset L ([], 0) (.header [0] "r" (.binding "a") i) == some n

#guard emptyAt 0 && emptyAt 1
#guard (headerTarget (empty 0) {} ([], 0) (targetName [0] "r")).isNone
#guard (headerTarget (empty 0) { roots := [(.binding ([], 0) "a", .owned (.fullArray []))] }
  ([], 0) (targetName [0] "other")).isNone

/-- Even the empty result of a slice needs the descriptor at its base. -/
example (act : ActId) (v : Valuation) (s : Store) (b : RunBase) :
    let p : RPlace String := ⟨.binding "a", [.range arrayCell (.at 0) (.at 1)]⟩
    let a := Place.binding act "a"
    concretize siteCells v s act p = some (.elems b []) →
    a.covers b.toPlace = true := by
  intro p a selected
  exact LaunchTarget.storageAncestor (p := p) (n := 0) (q := a) (by rfl) selected rfl
#guard launchOffset (empty 0) ([], 0) (.header [0] "r" (.binding "a") 1) !=
  launchOffset (empty 1) ([], 0) (.header [0] "r" (.binding "a") 1)
#guard (launchOffset (empty 1) ([], 0) (.header [0] "r" (.binding "b") 1)).isNone

/-- A field takes no offset. Shortening the path after the range drops
the element index but retains the second endpoint at position one. -/
example (w old : Valuation) (e : LastBound) (L : Ledger)
    (entry : L.headers ([], 0) (targetName [0] "r") = some e)
    (root : e.target.place.map (·.place.root) = some (.binding "a"))
    (numbers : e.values = [some (old (.at 0)), some (old (.at 1)), some (old (.at 2))])
    (agree : Joins.HeaderAgree w old 2 "r" (.binding "a") []
      [.field 0, .range arrayCell (.at 0) (.at 1), .index arrayCell (.at 2)]) :
    launchOffset L ([], 0) (.header [0] "r" (.binding "a") 1) =
      some (w (.header 2 "r" (.binding "a") [.field 0, .range] 1)) := by
  refine LaunchTarget.retainedOffset (p := ⟨.binding "a",
    [.field 0, .range arrayCell (.at 0) (.at 1), .index arrayCell (.at 2)]⟩)
    (n := 2) entry root ?_ agree rfl
  rw [numbers]
  exact ⟨[], rfl⟩

/-- Follow the root strand to the first launch it takes. Observe the holder
before the header row, separately from the offsets the ledger takes along. -/
def check (c : Case) (w : RefFlow) (loop : SPos) (r : String) :
    Nat → Machine SourcePt → Ledger → Option Sel → String
  | 0, _, _, _ => "no launch"
  | n + 1, m, L, saved =>
    match rowFrame? m (.strand []), stepBy c.code env m [] with
    | some f, some next =>
      let h := (w.reads.stepAt w.names (w.nodeAt f.point)).header
      let here := if h.any (fun pair => pair.1 == loop && pair.2.contains r) then
          TargetIdentities.renew 0 m.store f.act (fun _ => none) (0, r)
        else saved
      if next.members.any (·.2.taken) then
        let A := L.atLaunch params c.source f
        let S := siteStore c.source A m f
        let fromHead := here.map (·.capture [])
        let fromSite := (headerTarget A S f.act (targetName loop r)).map (·.capture [])
        let a := Place.binding f.act (binderName c.array.1 c.array.2)
        let changed := (S.root? (.binding f.act r)).bind Held.sel?
        let named := (c.code.outerReferences c.site).any fun (_, qs) => qs.any fun q =>
            q.any fun p => p.current.any fun t => t.loop == loop && t.holder == r
        let view := c.code.launchView f.point
        let listed := match view with
          | .loop it => it.accesses.any fun u => u.place.any fun p =>
              p.offsets.any SiteOffset.isRead && p.current.any fun t => t.loop == loop && t.holder == r
          | _ => false
        let tests := [("iteration", listed), ("permission", view.permits c.code.judges),
          ("first", !m.members.any (·.2.taken)), ("position", f.point.pos == c.site.first),
          ("header", fromHead == some (.range a.run (c.places c.slots))), ("ledger", fromSite == fromHead),
          ("rebound", changed.map (·.capture []) != fromHead), ("listed", named)]
        let failed := (tests.filter fun x => !x.2).map Prod.fst
        if failed.isEmpty then "" else
          let targets := (c.code.outerReferences c.site).map fun z =>
            (z.1, z.2.map fun (q : Option ResolvedPlace) => q.bind (·.current))
          s!"failed {failed} at {f.point.pos}, targets {reprStr targets}, names {w.names}"
      else check c w loop r n next (L.stepIn (flowAt c.code (some w)) m (.strand []) next) here
    | none, some next => check c w loop r n next (L.stepIn (flowAt c.code (some w)) m (.strand []) next) saved
    | _, none => s!"no step with {n} remaining"

#eval show IO Unit from do
  let some c := cases[5]? | throw <| IO.userError "missing alias case"
  let some w := flowOf params c.source c.source.entryPt | throw <| IO.userError "missing flow"
  let why := check c w [4] (binderName "r" [3]) 100 (Machine.start c.code) {} none
  unless why.isEmpty do throw <| IO.userError why

namespace AliasRun

open Lean Elab Term in
elab "alias_source%" : term => return Probe.RowsRealized.sourceExpr FormedReferences.alias

/-- The same single-site code as the executable comparison, started with
an empty entry. -/
def code : Started SiteCode :=
  ⟨⟨{ source := alias_source%, params := DerivedSites.params }, [loop [4, 0, 2, 0, 0]]⟩,
    {}, EntryStart.formed_empty⟩

def run : Nat → Option (Machine SourcePt)
  | 0 => some (Machine.start code)
  | n + 1 => (run n).bind fun m => stepBy code env m []

def ms (i : Nat) := (run i).getD (Machine.start code)

def turn : Nat := lit% ((List.range 100).find? fun i =>
  (run (i + 1)).any fun m => m.members.any (·.2.taken)).getD 0

private theorem steps (n : Nat) (ok : (run n).isSome = true) :
    ∀ j < n, stepAt code env (ms j) (.strand []) = some (ms (j + 1)) := by
  induction n with
  | zero => intro j lt; omega
  | succ i ih =>
    cases prev : run i with
    | none => simp [run, prev] at ok
    | some m =>
      intro j lt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with less | same
      · exact ih (by rw [prev]; rfl) j less
      · subst j
        cases next : stepBy code env m [] with
        | none => simp [run, prev, next] at ok
        | some u =>
          change stepBy code env (ms i) [] = _
          simp only [ms, run, prev, Option.bind_some, next, Option.getD_some]

theorem selected (values : Nat → Frame SourcePt → Valuation) :
    ∃ history, ∃ val : Machine SourcePt → Frame SourcePt → Valuation,
      Ledger.OnPrefix code env ms (fun _ => .strand []) turn history ∧
      ∀ j ≤ turn, val (ms j) = values j :=
  Ledger.onPrefixWithValues (by rfl) (steps turn (by decide +kernel)) values

def namesAlias : SiteView SitePlace → Bool
  | .loop it => it.accesses.any fun u => u.place.any fun p =>
      p.offsets.any SiteOffset.isRead && p.current.any fun t =>
        t.loop == [4] && t.holder == binderName "r" [3]
  | _ => false

-- Computing the full access list in the kernel exhausts the build's
-- memory. Check the actual offsets and permission on the started trace
-- here and prove the constructor and point independently below.
#guard (rowFrame? (ms turn) (.strand [])).any fun f =>
  let view := code.code.launchView f.point
  namesAlias view && view.permits code.code.judges

private def inner := loop [4, 0, 2, 0, 0]

private def iteration : SiteView SitePlace → Bool
  | .loop _ => true
  | _ => false

private theorem innerLoop :
    iteration ((inner.view code.code.base.source
      (((inner.members code.code.base.params code.code.base.source).getD []).map (·.1))).getD (.run [])) =
      true := by
  decide +kernel

private theorem loopAt {pt : SourcePt} (atSite : code.code.siteAt pt = some inner) :
    ∃ it, code.code.launchView pt = .loop it := by
  have view : iteration (code.code.launchView pt) = true := by
    unfold SiteCode.launchView
    rw [atSite]
    exact innerLoop
  cases eq : code.code.launchView pt <;> rw [eq] at view
  all_goals first | exact ⟨_, rfl⟩ | cases view

theorem boundary :
    NoneTaken (ms turn) ∧
    (∃ st f members cells next, RunningFrame code env (ms turn) st.id st f ∧
      AtSite code (ms turn) st f members cells next ∧ LaunchingAt code env (ms turn) f ∧
      env.overlap f.origin ((ms turn).counts f.origin).sites = true ∧
      f.readAct = f.act ∧ code.code.siteAt f.point = some inner ∧ ∃ it, code.code.launchView f.point = .loop it) ∧
    stepAt code env (ms turn) (.strand []) = some (ms (turn + 1)) ∧ ¬ NoneTaken (ms (turn + 1)) := by
  have ordered : NoneTaken (ms turn) := by
    have empty : (ms turn).members = [] := by decide +kernel
    intro x mem
    rw [empty] at mem
    cases mem
  have taken : ¬ NoneTaken (ms (turn + 1)) := by
    have any : (ms (turn + 1)).members.any (·.2.taken) = true := by decide +kernel
    obtain ⟨x, mem, yes⟩ := List.any_eq_true.mp any
    intro no
    exact Bool.noConfusion ((no x mem).symm.trans yes)
  have next := steps (turn + 1) (by decide +kernel) turn (Nat.lt_succ_self _)
  refine ⟨ordered, ?_, next, taken⟩
  have path : RunTo code env ms turn :=
    ⟨rfl, fun j lt => ⟨.strand [], steps turn (by decide +kernel) j lt⟩⟩
  have reach := ReadyArrivalsProof.execution_reaches (PrefixInduction.actual path) _ _
    (ReadyArrivalsProof.fromStart_last _ _)
  have clean : ¬ Race (ms turn).trace := by
    have ok : racesE (ms turn).trace.toList = false := by decide +kernel
    intro race
    rw [racesE_of_races race] at ok
    cases ok
  rcases LaunchViews.stepAt_launches next with ⟨_, _, same⟩ | ⟨st, f, members, cells, pt, source, site, _⟩
  · exact (taken fun x mem => ordered x (same ▸ mem)).elim
  · have active : (ms turn).ended = none := by decide +kernel
    have point : (rowFrame? (ms turn) (.strand [])).bind (fun g => code.code.siteAt g.point) = some inner := by
      decide +kernel
    obtain ⟨rest, frames⟩ := site.2.2.2.1
    have own : (rowFrame? (ms turn) (.strand [])).any (fun g => g.readAct == g.act) = true :=
      by decide +kernel
    rw [source] at point own
    simp only [rowFrame?, site.1, Option.bind_some, site.2.1, site.2.2.1, frames,
      List.head?_cons] at point own
    have same : f.readAct = f.act := by simpa using own
    exact ⟨st, f, members, cells, pt, ⟨reach, active, site.1, site.2.1, site.2.2.1, site.2.2.2.1⟩,
      site, ⟨reach, clean, st, members, cells, pt, site⟩, rfl, same, point, loopAt point⟩

private def slots (indices : List Nat) : Sel :=
  let a := Place.binding ([], 0) (binderName "a" [0])
  .elems a.run (indices.map fun i => a.below (Layout.slotPath i))

private def holder := binderName "r" [3]

private def isHeader (g : Frame SourcePt) : Bool :=
  (flowOf code.code.base.params code.code.base.source g.point).any fun w =>
    (w.reads.stepAt w.names (w.nodeAt g.point)).header.any fun h =>
      h.1 == [4] && h.2.contains holder

private def arrival : Nat := lit% ((List.range turn).find? fun i =>
  (rowFrame? (ms i) (.strand [])).any isHeader).getD turn

private theorem found {α : Type} (o : Option α) (ok : o.isSome = true) :
    o = some (o.get ok) := by
  cases o <;> first | rfl | contradiction

private def beforeFrame := (rowFrame? (ms arrival) (.strand [])).get (by decide +kernel)
private def launchFrame := (rowFrame? (ms turn) (.strand [])).get (by decide +kernel)

private theorem selection {s : Option Sel} {p : Sel}
    (eq : s.map (·.capture []) = some (p.capture [])) : s = some p := by
  have back (x : Option Sel) : (x.map (·.capture [])).bind Held.sel? = x := by
    cases x with
    | none => rfl
    | some y => cases y <;> rfl
  exact (back s).symm.trans ((congrArg (fun x : Option Held => x.bind Held.sel?) eq).trans
    (back (some p)))

set_option maxHeartbeats 1800000 in
theorem aliasTargets {history : Machine SourcePt → Ledger}
    (path : Ledger.OnPrefix code env ms (fun _ => .strand []) turn history) :
    ∃ i < turn, ∃ g f,
      rowFrame? (ms i) (.strand []) = some g ∧ rowFrame? (ms turn) (.strand []) = some f ∧
      (∃ w rs, flowOf code.code.base.params code.code.base.source g.point = some w ∧
        (w.reads.stepAt w.names (w.nodeAt g.point)).header = some ([4], rs) ∧ holder ∈ rs) ∧
      TargetIdentities.renew 0 (ms i).store g.act (fun _ => none) (0, holder) =
        some (slots [0, 1, 2, 3]) ∧
      (siteReading code env history).targets (ms turn) f (0, targetName [4] holder) =
        some (slots [0, 1, 2, 3]) ∧
      ((launchStore (ms turn) f).root? (.binding f.act (binderName "q" [4, 0, 0]))).bind Held.sel? =
        some (slots [0, 1, 2, 3]) ∧
      ((launchStore (ms turn) f).root? (.binding f.act holder)).bind Held.sel? =
        some (slots [1, 2, 3, 4]) := by
  refine ⟨arrival, by decide +kernel, beforeFrame, launchFrame,
    found (rowFrame? (ms arrival) (.strand [])) (by decide +kernel),
    found (rowFrame? (ms turn) (.strand [])) (by decide +kernel), ?_, ?_, ?_, ?_, ?_⟩
  · have header : isHeader beforeFrame = true := by decide +kernel
    unfold isHeader at header
    obtain ⟨w, flow, ok⟩ := (Option.any_eq_true _ _).mp header
    obtain ⟨⟨p, rs⟩, atHead, yes⟩ := (Option.any_eq_true _ _).mp ok
    have both : p = [4] ∧ holder ∈ rs := by simpa using yes
    exact ⟨w, rs, flow, both.1 ▸ atHead, both.2⟩
  · apply selection
    decide +kernel
  · refine (LaunchTarget.targetAt path launchFrame (0, targetName [4] holder)).trans ?_
    apply selection
    decide +kernel
  · apply selection
    decide +kernel
  · apply selection
    decide +kernel

#print axioms aliasTargets

/-- On any assignment for this prefix, take the old range from the header
and the two current bindings separately. -/
example (values : Nat → Frame SourcePt → Valuation) :
    ∃ history, ∃ val : Machine SourcePt → Frame SourcePt → Valuation,
      Ledger.OnPrefix code env ms (fun _ => .strand []) turn history ∧
      (∀ j ≤ turn, val (ms j) = values j) ∧
      ∃ i < turn, ∃ g f,
        rowFrame? (ms i) (.strand []) = some g ∧ rowFrame? (ms turn) (.strand []) = some f ∧
        TargetIdentities.renew 0 (ms i).store g.act (fun _ => none) (0, holder) =
          some (slots [0, 1, 2, 3]) ∧
        (siteReading code env history).targets (ms turn) f (0, targetName [4] holder) =
          some (slots [0, 1, 2, 3]) ∧
        ((launchStore (ms turn) f).root? (.binding f.act (binderName "q" [4, 0, 0]))).bind Held.sel? =
          some (slots [0, 1, 2, 3]) ∧
        ((launchStore (ms turn) f).root? (.binding f.act holder)).bind Held.sel? =
          some (slots [1, 2, 3, 4]) := by
  obtain ⟨history, val, path, assigned⟩ := selected values
  obtain ⟨i, lt, g, f, row, launch, _, old, saved, copy, changed⟩ := aliasTargets path
  exact ⟨history, val, path, assigned, i, lt, g, f, row, launch, old, saved, copy, changed⟩

set_option maxHeartbeats 1000000 in
/-- Extend the chosen history by the very transition taking permission.
The first child receives all offsets from the pending launch. -/
example {history : Machine SourcePt → Ledger}
    (path : Ledger.OnPrefix code env ms (fun _ => .strand []) turn history) :
    ∃ later, Ledger.OnPrefix code env ms (fun _ => .strand []) (turn + 1) later ∧
      (later (ms (turn + 1))).opened ([0], 0) =
        (launchLedger code env (ms turn) launchFrame history).opened launchFrame.act ∧
      ∀ o, launchOffset (later (ms (turn + 1))) ([0], 0) o =
        launchOffset (launchLedger code env (ms turn) launchFrame history) launchFrame.act o := by
  have flow : (flowOf code.code.base.params code.code.base.source launchFrame.point).isSome = true :=
    by decide +kernel
  obtain ⟨later, ext, _, refs, headers, opened⟩ :=
    LaunchTarget.childRecords path boundary.2.2.1 (f := launchFrame)
      (found (rowFrame? (ms turn) (.strand [])) (by decide +kernel))
      (found _ flow) ([0], 0) (by decide +kernel) (by decide +kernel)
  exact ⟨later, ext, opened, LaunchTarget.inheritedOffsets refs headers⟩

end AliasRun

end FormedReferences.LaunchTargets

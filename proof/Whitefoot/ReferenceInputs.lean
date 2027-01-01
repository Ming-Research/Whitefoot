module

public import Whitefoot.ReferenceEdges
public import Whitefoot.SelectedReferences

/-! # From the ledger's actual names to the requests for storage

A name can be required before crossing a header, or on its far side.
The path of a request is computed, not supplied by the caller. In
particular, a receiver cannot ask for an easier alternative of its
variable's static list.
-/

@[expose] public section


namespace Kernel.ReferenceSelection

structure Name where
  frame : Frame SourcePt
  variableName : String
  crossed : Bool
  bases : List Place

def Name.view (d : Name) (c : SiteCode) (L : Ledger) : Ledger :=
  if d.crossed then L.atLaunch c.base.params c.base.source d.frame else L

def Name.path (d : Name) (c : SiteCode) (L : Ledger) : Option (RPlace String) := do
  let w ← flowOf c.base.params c.base.source d.frame.point
  let here := d.view c L
  let q ← (here.now w.reads d.frame.act d.variableName).target.place
  capture here d.frame.act q

def Name.atPath (d : Name) (c : SiteCode) (L : Ledger) (p : RPlace String) : Request :=
  ⟨.binding (owner d.frame d.variableName) d.variableName, homesOf c.base.source (d.view c L) d.frame, p, d.bases⟩

def Name.request (d : Name) (c : SiteCode) (L : Ledger) : Option Request :=
  (d.path c L).map (d.atPath c L)

abbrev Watch := M → Ledger → Name → Prop

def needsOf (c : SiteCode) (watch : Watch) (m : M) (L : Ledger) : Needs where
  binding d := ∃ name, watch m L name ∧ name.request c L = some d
  descriptor p := ∃ name, watch m L name ∧ p ∈ name.bases

/-- The same checks apply to a single concrete edge and to the
universally quantified edge of LocalInputs. -/
def RowInputs (c : SiteCode) (m n : M) (s : StepSource) (L : Ledger)
    (before : Needs) (name : Name) : Prop :=
  (∃ d, name.request c (L.step c m s n) = some d ∧ RowChange c m n s L before.binding d) ∧
  ∀ p ∈ name.bases, Words m.store n.store before p

theorem edgeOfRows {c : SiteCode} {m n : M} {s : StepSource} {L : Ledger}
    {before : Needs} {watch : Watch}
    (rows : ∀ name, watch n (L.step c m s n) name → RowInputs c m n s L before name) :
    Edge m.store n.store before (needsOf c watch n (L.step c m s n)) := by
  constructor
  · rintro d ⟨name, seen, eq⟩
    obtain ⟨d', eq', change⟩ := (rows name seen).1
    cases Option.some.inj (eq.symm.trans eq')
    exact change.change
  · rintro p ⟨name, seen, mem⟩
    exact (rows name seen).2 p mem

/-- A finite prefix may track a different set of names at each point.
The step checks the actual ledger, even if the next instruction is
unrelated to the binding. -/
inductive Checked (c : Started SiteCode) (env : Env) : M → Ledger → Needs → Prop
  | start {needs} (entry : Initial (Machine.start c).store needs) :
      Checked c env (Machine.start c) {} needs
  | step {m n L s before} (past : Checked c env m L before) (run : stepAt c env m s = some n)
      (watch : Watch)
      (rows : ∀ name, watch n (L.step c.code m s n) name → RowInputs c.code m n s L before name) :
      Checked c env n (L.step c.code m s n) (needsOf c.code watch n (L.step c.code m s n))

/-- Each edge updates validity separately from the selection witness.
The digest is reconstructed from that edge's events, even when all
bindings of interest have become invalid. -/
def ValidAfter (c : Started SiteCode) (env : Env) (m : M) : Prop :=
  m = Machine.start c ∨ ∃ u s, Reaches c env (Machine.start c) u ∧ stepAt c env u s = some m ∧
    ∀ r, ((stepEvents u m).foldl ValidityDigest.step (ValidityDigest.ofTrace u.trace)).valid r =
      refValid m.trace r

theorem Checked.facts {c : Started SiteCode} {env : Env} {m : M} {L : Ledger} {needs : Needs}
    (checked : Checked c env m L needs) :
    Followed c env m L ∧ Available m.store needs ∧ ValidAfter c env m := by
  induction checked with
  | start entry => exact ⟨.start, entry.available, .inl rfl⟩
  | step _ run _ rows ih =>
    exact ⟨.step ih.1 run, ih.2.1.step (edgeOfRows rows),
      .inr ⟨_, _, ih.1.reached, run, validityStep ih.1.reached run⟩⟩

/-- A launch only needs the names and bases in use there. Waiting
copies can be tracked under their own frames and with their own records.
An edge may use what the induction has established of the store before it. -/
structure LocalInputs (c : Started SiteCode) (env : Env) (watch : Watch) : Prop where
  entry : ∀ name, watch (Machine.start c) {} name →
    ∃ d, name.request c.code {} = some d ∧ Argument (Machine.start c).store d
  edge : ∀ {m n L s}, Followed c env m L → stepAt c env m s = some n →
    Available m.store (needsOf c.code watch m L) →
    ∀ name, watch n (L.step c.code m s n) name →
      RowInputs c.code m n s L (needsOf c.code watch m L) name
  reference : ∀ {m L}, Followed c env m L → ∀ {f}, LaunchingAt c env m f →
    ∀ {s}, c.code.siteAt f.point = some s → ∀ x ∈ c.code.outerReferences s,
      openingKey f.act (.binding f.act x.1) = false ∧
        ∃ h y, m.store.root? (.binding (owner f x.1) x.1) = some h ∧ Holds h y
  includeName : ∀ {m L}, Followed c env m L → ∀ {f}, LaunchingAt c env m f →
    ∀ {s}, c.code.siteAt f.point = some s → ∀ x ∈ c.code.outerReferences s, none ∉ x.2 →
    ∀ {h ps}, (storeAt c.code L m f).root? (.binding f.act x.1) = some h →
    h.targets = some ps → Present (storeAt c.code L m f) ps →
    ∃ bases, watch m L ⟨f, x.1, true, bases⟩ ∧ Ordinary f bases

variable {c : Started SiteCode} {env : Env} {m : M} {L : Ledger} {watch : Watch}

theorem LocalInputs.initial (local_ : LocalInputs c env watch) :
    Initial (Machine.start c).store (needsOf c.code watch (Machine.start c) {}) := by
  constructor
  · rintro d ⟨name, seen, eq⟩
    obtain ⟨d', eq', arg⟩ := local_.entry name seen
    cases Option.some.inj (eq.symm.trans eq')
    exact arg
  · rintro p ⟨name, seen, mem⟩
    obtain ⟨d, eq, arg⟩ := local_.entry name seen
    have bases : d.bases = name.bases := by
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp eq
      rfl
    rw [← bases] at mem
    cases arg
    cases mem

theorem LocalInputs.checked (local_ : LocalInputs c env watch) (history : Followed c env m L) :
    Checked c env m L (needsOf c.code watch m L) := by
  induction history with
  | start => exact .start local_.initial
  | step past run ih => exact .step ih run watch (local_.edge past run ih.facts.2.1)

theorem LocalInputs.decoded (local_ : LocalInputs c env watch) (history : Followed c env m L)
    (name : Name) (seen : watch m L name) : ∃ d, name.request c.code L = some d := by
  cases history with
  | start =>
    obtain ⟨d, eq, _⟩ := local_.entry name seen
    exact ⟨d, eq⟩
  | step earlier step =>
    obtain ⟨d, eq, _⟩ := (local_.edge earlier step (local_.checked earlier).facts.2.1 name seen).1
    exact ⟨d, eq⟩

theorem required_of_request {f : Frame SourcePt} {r : String} {bases : List Place} {w : RefFlow}
    {q : TargetPlace} {code : SiteCode} {d : Request}
    (seen : watch m L ⟨f, r, true, bases⟩)
    (decoded : Name.request ⟨f, r, true, bases⟩ code L = some d)
    (flow : flowOf code.base.params code.base.source f.point = some w)
    (actual : ((L.atLaunch code.base.params code.base.source f).now w.reads f.act r).target.place = some q)
    (name : openingKey f.act (.binding f.act r) = false) (ordinary : Ordinary f bases) :
    Required code.base.source (L.atLaunch code.base.params code.base.source f) f r q (needsOf code watch m L) := by
  obtain ⟨p, got, rfl⟩ := Option.map_eq_some_iff.mp decoded
  simp only [Name.path, Name.view, flow, Option.bind_eq_bind, Option.bind_some, actual, ↓reduceIte] at got
  exact ⟨⟨p, bases, got, ⟨_, seen, decoded⟩, fun _ hp => ⟨_, seen, hp⟩, ordinary⟩, name⟩

theorem LocalInputs.uses (local_ : LocalInputs c env watch) : Uses c env (needsOf c.code watch) where
  reference := local_.reference
  known := by
    intro m L history f launch s site x mem known h ps read targets present w flow q actual
    obtain ⟨bases, seen, ordinary⟩ := local_.includeName history launch site x mem known read targets present
    obtain ⟨d, decoded⟩ := local_.decoded history _ seen
    exact required_of_request seen decoded flow actual (local_.reference history launch site x mem).1 ordinary

theorem launchSelection (inputs : LocalInputs c env watch)
    (listed : Listed c env) (history : Followed c env m L)
    {f : Frame SourcePt} (launch : LaunchingAt c env m f) {s : SourceSite}
    (site : c.code.siteAt f.point = some s) {x : String × List (Option ResolvedPlace)}
    (mem : x ∈ c.code.outerReferences s) (known : none ∉ x.2)
    {h : Held} {ps : List Place} (read : (storeAt c.code L m f).root? (.binding f.act x.1) = some h)
    (targets : h.targets = some ps) (present : Present (storeAt c.code L m f) ps) :
    ∃ w q, flowOf c.code.base.params c.code.base.source f.point = some w ∧ some q ∈ x.2 ∧
      ((L.atLaunch c.code.base.params c.code.base.source f).now w.reads f.act x.1).target.place =
        some q.toTargetPlace ∧
      Selected (L.atLaunch c.code.base.params c.code.base.source f) (storeAt c.code L m f) f.act x.1 q h ps := by
  obtain ⟨w, flow, choices⟩ := listed history launch site x mem
  obtain ⟨q, member, actual⟩ := choices.resolve_left known
  have use := inputs.uses.known history launch site x mem known read targets present flow actual.symm
  obtain ⟨value, slots, evidence⟩ := (inputs.checked history).facts.2.1.select (q := q) use
  have eq := Option.some.inj (read.symm.trans evidence.binding)
  subst value
  have same := Option.some.inj (targets.symm.trans evidence.targets)
  subst slots
  exact ⟨w, q, flow, member, actual.symm, evidence⟩

theorem siteReferencesFormed (inputs : LocalInputs c env watch)
    (listed : Listed c env) : SiteReferencesFormed c env := by
  intro m f launch s site x mem
  have history := ledgerAt_followed launch.reached
  obtain ⟨name, h, y, read, held⟩ := inputs.uses.reference history launch site x mem
  have binding : (storeAt c.code (ledgerAt c env m) m f).root? (.binding f.act x.1) = some (h.renamed (names f)) :=
    siteLookup name read
  have targets := (held.renamed (names f)).targets
  refine formed binding targets ?_
  intro known present
  obtain ⟨_, q, _, member, _, evidence⟩ :=
    launchSelection inputs listed history launch site mem known binding targets present
  exact ⟨q, member, evidence⟩

#print axioms siteReferencesFormed
#print axioms launchSelection

theorem LocalInputs.formed (local_ : LocalInputs c env watch) (listed : Listed c env) :
    SiteReferencesFormed c env :=
  siteReferencesFormed local_ listed

/-- Only listing can be taken from the last running prefix. The storage
induction still processes the ending edge, including its row writes. -/
theorem listedFromInputs
    (inputs : ∀ {u L}, Followed c env u L → u.ended = none → ∀ {f}, LaunchingAt c env u f →
      ∀ {s}, c.code.siteAt f.point = some s → ∀ x ∈ c.code.outerReferences s,
        f.point.Rooted ∧ ∀ w, flowOf c.code.base.params c.code.base.source f.point = some w →
          w.closed = true → (L.now w.reads f.act x.1).target ∈ w.at_ (w.nodeAt f.point) x.1) :
    Listed c env := by
  intro m L history f launch s site x mem
  obtain ⟨u, past, runs, there⟩ := history.launchPrefix launch
  obtain ⟨rooted, input⟩ := inputs past runs there site x mem
  exact Ledger.outerListed (g := f) site rooted mem input

theorem LocalInputs.ofListing (local_ : LocalInputs c env watch)
    (listed : ∀ {u L}, Followed c env u L → u.ended = none → RefersAsListed c env u L) :
    SiteReferencesFormed c env :=
  local_.formed (listedFromInputs (by
    intro u L past runs f launch site found x mem
    exact (listed past runs).launchInput launch found mem))

/-- The listing that #2238 proves of a source its checks accept. -/
theorem LocalInputs.ofListings (local_ : LocalInputs c env watch)
    (listed : ReferenceRun.Listings c.code) : SiteReferencesFormed c env :=
  local_.formed (by
    intro m L history f launch s site x mem
    exact listed.launch history launch site mem)

#print axioms LocalInputs.ofListing
#print axioms LocalInputs.ofListings

theorem listedOfReader (base : SourceCodeK)
    (accepted : ∃ ty, sourceRejections base.params base.source ty = []) (texts : ReaderTexts base.params base.source)
    {start : EntryStart} {received : start.Formed} :
    Listed ⟨siteCodeOf base, start, received⟩ env := by
  intro m L history f launch s site x mem
  exact launchBoundIsListed base accepted texts history launch site mem

#print axioms listedFromInputs
#print axioms listedOfReader
#print axioms LocalInputs.formed

end Kernel.ReferenceSelection

module

public import Whitefoot.RowActsStatements.Evaluation

/-!
# A parameter's referent at a cut of an edge

The acts for `&r^`, with `r` a copy of `p`, first read the holder `r` and
then form at the root `p^` itself. The latter needs the validity of `p`
even though the path is empty. Only a path with a step needs a content
to walk by in `ReferentsHeld`. The two requirements therefore have
different domains.

What holds of a version is said of two kinds of use:

- A parameter the function assigns no other reference to (`UsedIn`) and that is
  valid now has content of its type (`ReferentVersionsHeld`, `ReferentContentsHeld`).
  Every act that names the referent as its root is of such a parameter.
- An act through a reference finds such content below the target it selects,
  whatever became of the parameter (`TargetVersionsHeld`).

These two premises say nothing of any other parameter. `ReferentVersions.slice_version`
proves content for every parameter's version, from the entry where the row writes nothing
of it.
-/

@[expose] public section


namespace Kernel

variable {σ : StateSetting}

/-- The source fixes a binding of the function `fn` that refers to the whole of the
root `r`, such as the parameter itself or a copy of it. A binding assigned another
reference anywhere in the function fixes none (`referentWithin`), so of a parameter's
referent this says that the parameter keeps the reference it was passed. -/
def UsedIn (R : Reader) (src : SourceProgram) (fn : String) (r : String) : Prop :=
  ∃ f ∈ (R.source src).fns, fn = f.name ∧ ∃ holder pos, referentAt f pos holder = some r

/-- Each parameter's referent an act names as its root is one of `fixed`. -/
def RootsFixed (fixed : String → Prop) (st : State σ) (later : List (Act σ)) : Prop :=
  ∀ act ∈ later, ∀ r path, act.place? = some ⟨.root r, path⟩ → (st.formal? r).isSome = true → fixed r

/-- Each root named by a remaining act has a valid parameter where it is
a referent, one of `fixed`. For an ordinary root `formalValid` holds by definition. -/
structure ParametersValidAt (fixed : String → Prop) (st : State σ) (a : ArrivalAt σ) (later : List (Act σ)) : Prop where
  valid : ∀ act ∈ later, ∀ r path, act.place? = some ⟨.root r, path⟩ → formalValid st a r = true
  uses : RootsFixed fixed st later

/-- The version has content, including for an ordinary reference where
`ReadBase` alone would also allow absent content. -/
def ReferentContent (st : State σ) (v : SValuation) (r : String) : Prop :=
  ∃ ver ty V, st.rootVer r = some ver ∧ st.tyOf ver = some ty ∧
    contentValue (evalAll σ v st) ver = some V ∧ ReadBase σ ty (some V) (st.projectionOf r).isSome

/-- A transfer starts at a standing arrival or where a call evaluated
within the row leaves the row's remaining acts (`EdgeFrom.called`). -/
def VersionStart (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (p : SPt) (st : State (R.setting src)) (a : ArrivalAt (R.setting src)) (inputs : SValuation → Prop) : Prop :=
  (R.stateAt src p = some st ∧ ∃ s act, R.Standing src m prior s act p a inputs) ∨
    ∃ s, ∃ f : Frame SourcePt, SPt.of f.point = p ∧ EdgeFrom R src m prior s f st a inputs

/-- A selected target may be the only use of the range. The position
in the original capture, not an offset relative to a subrange, indexes
the version. Selecting just a slot requires no value there. The claim is made
of the targets below a root of `claimed`. -/
def ThroughElementsHeld (σ : StateSetting) (claimed : String → Prop) (st : State σ) (v : SValuation)
    (later : List (Act σ)) : Prop :=
  ∀ act ∈ later, ∀ ref path, act.place? = some ⟨.through ref, path⟩ →
    ∀ t ∈ st.targetsOf st.nodes.length ref, t.selected v (evalAll σ v st) = true → claimed t.root →
    ∀ i rest, t.capture.below ++ path = .index i :: rest → rest ≠ [] →
    ∀ d, st.formal? t.root = some d → d.mode.isSome = true →
    ∀ b es ks, contentIn (evalAll σ v st) d.capture = some (.range b es ks) →
    ∀ (j : Nat) p, es[j]? = some p →
    ∀ ver w, st.rootVer t.root = some ver → contentValue (evalAll σ v st) ver = some w →
      (w.at? [j]).isSome = true

/-- What the versions hold of the parameters of `fixed` that are valid. Walking a
direct path below one also needs a present value.

The binding of such a parameter still holds the reference it was passed, so its
validity is that of the place the version is of. The store can hold nothing, or a value
of another type, at the place of one that ended. One that was assigned another reference
can be valid again while its version stays that of the place it was passed
(`endedParameter` in `Fixtures/ReferentVersions.lean`). -/
structure ReferentVersionsAt (fixed : String → Prop) (st : State σ) (v : SValuation) (a : ArrivalAt σ)
    (later : List (Act σ)) : Prop where
  bases : ∀ r, fixed r → formalValid st a r = true → ∀ d ver ty,
    st.formal? r = some d → st.rootVer r = some ver → st.tyOf ver = some ty →
    ReadBase σ ty (contentValue (evalAll σ v st) ver) (st.projectionOf r).isSome
  direct : ∀ use ∈ later, ∀ r path, use.place? = some ⟨.root r, path⟩ → path ≠ [] →
    (st.formal? r).isSome = true → fixed r → formalValid st a r = true → ReferentContent st v r
  projected : ∀ use ∈ later, RootsFixed fixed st [use] → ProjectedElementsHeld σ st v a [use]
  through : ThroughElementsHeld σ (fun r => fixed r ∧ formalValid st a r = true) st v later

/-- What an act through a reference needs of the version below which its target lies,
for the targets below a root of `claimed`. -/
structure TargetVersionsAt (claimed : String → Prop) (st : State σ) (v : SValuation) (later : List (Act σ)) : Prop where
  contents : ∀ act ∈ later, ∀ ref path, act.place? = some ⟨.through ref, path⟩ →
    ∀ t ∈ st.targetsOf st.nodes.length ref, t.selected v (evalAll σ v st) = true → claimed t.root →
    (st.formal? t.root).isSome = true → ReferentContent st v t.root
  elements : ThroughElementsHeld σ claimed st v later

/-- What the versions of the parameters hold at any cut of a transfer, for those
the function never assigns that are valid there. -/
def ReferentVersionsHeld (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ p st a inputs, VersionStart R src m prior p st a inputs →
    ∀ acts pre post, (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) →
      acts = pre ++ post →
    ∀ b out, ActsTaken (R.setting src) st pre a b inputs out →
    ∀ v, out v → CoversUnder (R.setting src) (st.applyAll pre) b v →
      ReferentVersionsAt (UsedIn R src p.fn) (st.applyAll pre) v b post

/-- The referent of each parameter the function never assigns and that is valid at a
cut of a transfer has its content there, whether or not a later act walks below it.
Borrowing the referent itself walks no step, so `ReferentVersionsAt.direct` leaves
that use out.

A callee's row need not name a parameter it does not use, and its write through
another one may then replace what the first refers to. The store then holds
nothing at the place, or something of another type. The version of such a
parameter keeps its entry contents, since a loop's header lists only referents
the row writes (`ReferentVersions.slice_version`). -/
def ReferentContentsHeld (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ p st a inputs, VersionStart R src m prior p st a inputs →
    ∀ acts pre post, (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) →
      acts = pre ++ post →
    ∀ b out, ActsTaken (R.setting src) st pre a b inputs out →
    ∀ v, out v → CoversUnder (R.setting src) (st.applyAll pre) b v →
      ∀ r, UsedIn R src p.fn r → ((st.applyAll pre).formal? r).isSome = true →
        formalValid (st.applyAll pre) b r = true → ReferentContent (st.applyAll pre) v r

/-- Where an act to come goes through a reference to a target below a parameter's
referent, the referent's version has content of its type, and each element walked
through is there. Nothing is said of the parameter: a copy made before it was
assigned another reference still leads below what it was passed, also where the
new reference has ended (`copiedThenEnded`). -/
def TargetVersionsThere (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ p st a inputs, VersionStart R src m prior p st a inputs →
    ∀ acts pre post, (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) →
      acts = pre ++ post →
    ∀ b out, ActsTaken (R.setting src) st pre a b inputs out →
    ∀ v, out v → CoversUnder (R.setting src) (st.applyAll pre) b v →
      TargetVersionsAt (fun _ => True) (st.applyAll pre) v post

/-- #2263. `ReferentVersions.targetVersionsHeld` proves it from `LoopsPassTheirEntry` and
`WrittenReferentsThere`, which are open. It follows each parameter the row writes whatever
its binding holds, and the version of any other from the entry. -/
def TargetVersionsHeld : Prop :=
  RunsCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays → ReferencesSelect →
    ReferentsTyped → EveryDescribed TargetVersionsThere

/-! ## Writes through a reference

What a parameter's referent holds stays present and typed through a write only
where the write puts an owned value where one is. A temporary reference is held
by no root, so what is known of the valid references of a state says nothing of
the place it goes to. -/

/-- A write through a reference puts an owned value where one is. -/
def ThroughFilled (st : State σ) (v : SValuation) (a : ArrivalAt σ) (ref : String) (path : SPath)
    (wk : WriteKind) : Prop :=
  ∀ t p c, throughPlace σ st v a.store ref t path = some p → WriteGives st (evalAll σ v st) c wk →
    (∃ y, c = some (.owned y)) ∧ (ownedAt a.store p).isSome = true

/-- What an act of a function's own that writes needs beside being taken. A
parameter's referent is written through references alone, and an effect stands
for what a call leaves. -/
def WritesFilled (st : State σ) (v : SValuation) (a : ArrivalAt σ) : Act σ → Prop
  | .write root _ wk _ => wk ≠ .effect ∧ st.formal? root = none
  | .through ref path wk _ => wk ≠ .effect ∧ ThroughFilled st v a ref path wk
  | _ => True

/-- The arrivals from which the acts of a transfer are taken in a run that reads
the execution: where the run stands at a point, where a row leaves its remaining
acts after a call it made in place, and where a call that ended returns to. -/
inductive TransferStart (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) :
    SPt → State (R.setting src) → ArrivalAt (R.setting src) → (SValuation → Prop) → Prop
  | standing {p : SPt} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
      (s : StrandId) (act : ActId) :
      R.stateAt src p = some st → R.Standing src m prior s act p a inputs → TransferStart R src m prior p st a inputs
  | inPlace {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
      (s : StrandId) (f : Frame SourcePt) :
      EdgeFrom R src m prior s f st a inputs → TransferStart R src m prior (SPt.of f.point) st a inputs
  | returned {p q : SPt} {st : State (R.setting src)} {a a1 a2 : ArrivalAt (R.setting src)}
      {inputs args : SValuation → Prop} {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
      {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
      {view : (R.setting src).History} (s : StrandId) (act : ActId) :
      R.stateAt src p = some st → R.Traced src s act (m :: prior) p a inputs →
      R.CallEnded src s act (m :: prior) p q a a1 args a2 →
      SymCode.into (R.symbolic src) q = .continuation p pre info post →
      ActsTaken (R.setting src) st pre a a1 inputs args →
      (∀ v, args v → CoversUnder (R.setting src) (st.applyAll pre) a1 v →
        CallReturned (R.setting src) (st.applyAll pre) info v a1 { a2 with history := view } params result ∧
        ReturnArgs (R.setting src) (st.applyAll pre) info v params) →
      ResultEntry (R.setting src) info result →
      PostconditionsAtReturn (R.setting src) info
        (returnFrame (R.setting src) params result a1.store a2.store view) →
      InvariantsAtReturn (R.setting src) info
        (returnFrame (R.setting src) params result a1.store a2.store view) →
      (∃ b after, ActsTaken (R.setting src) (callContinuation (R.setting src) (st.applyAll pre) info) post a2 b
        (FromCall (st.applyAll pre) info a1 a2 result.held args) after) →
      TransferStart R src m prior p (callContinuation (R.setting src) (st.applyAll pre) info) a2
        (FromCall (st.applyAll pre) info a1 a2 result.held args)

/-- Each write through a reference that a transfer takes puts an owned value
where one is. The act being taken gives that the reference is valid, and that
one held by no root still resolves. -/
def ThroughWritesFilled (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ p st a inputs, TransferStart R src m prior p st a inputs →
    ∀ pre ref path wk ver post,
      (p, some st, pre ++ .through ref path wk ver :: post) ∈ (R.symbolic src).transfers (R.derives src) →
    ∀ b out, ActsTaken (R.setting src) st pre a b inputs out →
    ∀ x batch, out x → (∀ n ∈ (st.applyAll pre).nodes, batch.lookup n.name = none) →
      CoversUnder (R.setting src) (st.applyAll pre) b (x.supply batch) →
    ∀ c, ActTaken (R.setting src) (st.applyAll pre) (x.supply batch) b c (.through ref path wk ver) →
      ThroughFilled (st.applyAll pre) (x.supply batch) b ref path wk

/-- The versions need it (#2199). Like `WritesLed` it follows a reference made
along a transfer, but at the earlier points of a run and after its returns too. -/
def WrittenReferentsThere : Prop :=
  RunsCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays → ReferencesSelect →
    ReferentsTyped → EveryDescribed ThroughWritesFilled

/-- Validity of each parameter whose referent an act to come names, which the
function never assigns, where the row stands, including before reading a copy and
before forming at the referent itself. No execution of the later act is
required. -/
def ParametersValid (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → ∀ acc later st a held, InRow R src m prior s f acc later st a held →
    ∀ v, held v → CoversUnder (R.setting src) st a v → ParametersValidAt (UsedIn R src f.point.fn) st a later

/-- What is needed of this frame by a walker. Each cut uses only the
events that have happened by then. -/
def FrameParametersValid (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt) : Prop :=
  ∀ acc later st a held, InRow R src m prior s f acc later st a held →
    ∀ v, held v → CoversUnder (R.setting src) st a v → ParametersValidAt (UsedIn R src f.point.fn) st a later

/-- A frame may be evaluating its ordinary row or waiting for an atomic
statement. Checking its handle does not require exclusive access to the object. -/
def EvaluatingFrame (m : Machine SourcePt) (s : StrandId) (f : Frame SourcePt) : Prop :=
  Ready m s f ∨ (m.ended = none ∧ ∃ strand callers o header seen next,
    m.strand? s = some strand ∧ strand.pending = [] ∧ strand.mode = .atomic o header seen next ∧
    strand.frames = f :: callers)

def EvaluatingParametersValid (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, EvaluatingFrame m s f → FrameParametersValid R src m prior s f

section Evaluation

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {m : Machine SourcePt}
  {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}

theorem EvaluatingParametersValid.ready (all : EvaluatingParametersValid R src env start m prior) :
    ParametersValid R src env start m prior :=
  fun s f ready => all s f (.inl ready)

theorem EvaluatingParametersValid.waiting (all : EvaluatingParametersValid R src env start m prior)
    {strand : Strand SourcePt} {callers : List (Frame SourcePt)} {o : ObjId} {header : Atomic}
    {seen : List (Held × Nat)} {next : SourcePt} (live : m.ended = none) (found : m.strand? s = some strand)
    (idle : strand.pending = []) (mode : strand.mode = .atomic o header seen next) (frames : strand.frames = f :: callers) :
    FrameParametersValid R src m prior s f :=
  all s f (.inr ⟨live, strand, callers, o, header, seen, next, found, idle, mode, frames⟩)

theorem FrameParametersValid.atCut (valid : FrameParametersValid R src m prior s f)
    {acc later st a held v} (row : InRow R src m prior s f acc later st a held)
    (given : held v) (covers : CoversUnder (R.setting src) st a v) :
    ParametersValidAt (UsedIn R src f.point.fn) st a later :=
  valid acc later st a held row v given covers

end Evaluation

variable {fixed : String → Prop} {st : State σ} {a : ArrivalAt σ} {v : SValuation} {later : List (Act σ)}

/-- Validity for a formation at any path, including `[]`. Membership is
enough both before the holder read and after it. -/
theorem ParametersValidAt.form (valid : ParametersValidAt fixed st a later)
    {name r : String} {path : SPath} {ty : σ.Ty} {extent : Option Term}
    (mem : Act.form name r path ty extent ∈ later) : formalValid st a r = true :=
  valid.valid _ mem r path rfl

/-- The validity field a direct read needs. -/
theorem ParametersValidAt.read (valid : ParametersValidAt fixed st a later)
    {name r : String} {path : SPath} (mem : Act.read name r path ∈ later) :
    formalValid st a r = true :=
  valid.valid _ mem r path rfl

/-- The `ReadBase` judgment at this version, as used by measures. -/
theorem ReferentContent.typed {r ver : String} {ty : σ.Ty} (content : ReferentContent st v r)
    (root : st.rootVer r = some ver) (type : st.tyOf ver = some ty) :
    ReadBase σ ty (contentValue (evalAll σ v st) ver) (st.projectionOf r).isSome := by
  obtain ⟨x, t, V, hx, ht, value, fits⟩ := content
  have ex := Option.some.inj (hx.symm.trans root)
  subst x
  have et := Option.some.inj (ht.symm.trans type)
  subst t
  rw [value]
  exact fits

/-- Restriction keeps the selected element at the same cut, with the
same capture and evaluated offset. -/
theorem ReferentVersionsAt.restrict {part : List (Act σ)} (all : ReferentVersionsAt fixed st v a later)
    (mem : ∀ act ∈ part, act ∈ later) : ReferentVersionsAt fixed st v a part :=
  ⟨all.bases, fun act h => all.direct act (mem act h), fun act h => all.projected act (mem act h),
    fun act h => all.through act (mem act h)⟩

/-- The elements the acts to come walk through directly. -/
theorem ReferentVersionsAt.elements (all : ReferentVersionsAt fixed st v a later) (uses : RootsFixed fixed st later) :
    ProjectedElementsHeld σ st v a later := by
  intro act mem
  have one : RootsFixed fixed st [act] := by
    intro x h
    rw [List.mem_singleton.mp h]
    exact uses act mem
  exact all.projected act mem one act List.mem_cons_self

/-- The part of `TargetVersionsHeld` for the parameters of `fixed` that are valid. -/
theorem ReferentVersionsAt.targets (all : ReferentVersionsAt fixed st v a later)
    (contents : ∀ r, fixed r → (st.formal? r).isSome = true → formalValid st a r = true → ReferentContent st v r) :
    TargetVersionsAt (fun r => fixed r ∧ formalValid st a r = true) st v later :=
  ⟨fun _ _ _ _ _ t _ _ claimed formal => contents t.root claimed.1 formal claimed.2, all.through⟩

/-- An act to come goes below the root of the target it selects, whose version has
its type. A measure read there needs no more. -/
theorem TargetVersionsAt.typed {claimed : String → Prop} (all : TargetVersionsAt claimed st v later) {act : Act σ}
    (mem : act ∈ later) {ref : String} {path : SPath} (place : act.place? = some ⟨.through ref, path⟩) {t : RefTarget}
    (target : t ∈ st.targetsOf st.nodes.length ref) (selected : t.selected v (evalAll σ v st) = true)
    (below : claimed t.root) {d : FormalReads} (formal : st.formal? t.root = some d) {ver : String} {ty : σ.Ty}
    (root : st.rootVer t.root = some ver) (type : st.tyOf ver = some ty) :
    ReadBase σ ty (contentValue (evalAll σ v st) ver) (st.projectionOf t.root).isSome :=
  (all.contents act mem ref path place t target selected below (by rw [formal]; rfl)).typed root type

/-- A row may use only an initial segment of the remaining acts.
In particular a call within the row starts this segment at its continuation. -/
theorem OnEdge.versionsAt {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {acts : List (Act (R.setting src))} {state : State (R.setting src)}
    {b : ArrivalAt (R.setting src)} {held : SValuation → Prop}
    (edge : OnEdge R src m prior s f acts state b held)
    (versions : ReferentVersionsHeld R src env start m prior)
    (given : held v) (covers : CoversUnder (R.setting src) state b v) :
    ReferentVersionsAt (UsedIn R src f.point.fn) state v b acts := by
  obtain ⟨initial, first, before, after, inputs, transfer, eq, from_, taken⟩ := edge
  subst state
  have all := versions (SPt.of f.point) initial first inputs (.inr ⟨s, f, rfl, from_⟩) _ before
    (acts ++ after) transfer (List.append_assoc _ _ _) b held taken v given covers
  exact all.restrict fun _ mem => List.mem_append_left _ mem

/-- The content of the referent an act of the row names, whose parameter is valid. -/
theorem OnEdge.contentAt {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {acts : List (Act (R.setting src))} {state : State (R.setting src)}
    {b : ArrivalAt (R.setting src)} {held : SValuation → Prop}
    (edge : OnEdge R src m prior s f acts state b held)
    (contents : ReferentContentsHeld R src env start m prior)
    (given : held v) (covers : CoversUnder (R.setting src) state b v)
    (valid : ParametersValidAt (UsedIn R src f.point.fn) state b acts)
    {act : Act (R.setting src)} (mem : act ∈ acts) {r : String} {path : SPath}
    (place : act.place? = some ⟨.root r, path⟩) (known : (state.formal? r).isSome = true) :
    ReferentContent state v r := by
  obtain ⟨initial, first, before, after, inputs, transfer, eq, from_, taken⟩ := edge
  subst state
  exact contents (SPt.of f.point) initial first inputs (.inr ⟨s, f, rfl, from_⟩) _ before
    (acts ++ after) transfer (List.append_assoc _ _ _) b held taken v given covers r
    (valid.uses act mem r path place known) known (valid.valid act mem r path place)

/-- The part of `LeadsAlike` needed by a row. Its remaining acts may
be just a prefix of the transfer's remaining acts. -/
theorem FrameParametersValid.referentsHeld {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {acc : List RowEvent} {acts : List (Act (R.setting src))} {state : State (R.setting src)}
    {b : ArrivalAt (R.setting src)} {held : SValuation → Prop}
    (parameters : FrameParametersValid R src m prior s f)
    (row : InRow R src m prior s f acc acts state b held)
    (versions : ReferentVersionsHeld R src env start m prior)
    (given : held v) (covers : CoversUnder (R.setting src) state b v) :
    ReferentsHeld (R.setting src) state v b acts := by
  have valid := parameters.atCut row given covers
  have atCut := row.1.versionsAt versions given covers
  intro act mem r path place steps formal
  have ok := valid.valid act mem r path place
  exact ⟨ok, atCut.direct act mem r path place steps formal (valid.uses act mem r path place formal) ok⟩

/-- The elements a row's acts walk through directly. -/
theorem FrameParametersValid.elementsHeld {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {acc : List RowEvent} {acts : List (Act (R.setting src))} {state : State (R.setting src)}
    {b : ArrivalAt (R.setting src)} {held : SValuation → Prop}
    (parameters : FrameParametersValid R src m prior s f)
    (row : InRow R src m prior s f acc acts state b held)
    (versions : ReferentVersionsHeld R src env start m prior)
    (given : held v) (covers : CoversUnder (R.setting src) state b v) :
    ProjectedElementsHeld (R.setting src) state v b acts :=
  (row.1.versionsAt versions given covers).elements (parameters.atCut row given covers).uses

/-- Ordinary rows get the same result from the ready-frame statement. -/
theorem InRow.referentsHeld {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {acc : List RowEvent} {acts : List (Act (R.setting src))} {state : State (R.setting src)}
    {b : ArrivalAt (R.setting src)} {held : SValuation → Prop}
    (row : InRow R src m prior s f acc acts state b held) (ready : Ready m s f)
    (versions : ReferentVersionsHeld R src env start m prior)
    (parameters : ParametersValid R src env start m prior)
    (given : held v) (covers : CoversUnder (R.setting src) state b v) :
    ReferentsHeld (R.setting src) state v b acts :=
  FrameParametersValid.referentsHeld (parameters s f ready) row versions given covers

end Kernel

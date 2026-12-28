import Whitefoot.RowActsStatements

/-!
# A parameter's referent at a cut of an edge

The acts for `&r^`, with `r` a copy of `p`, first read the holder `r` and
then form at the root `p^` itself. The latter needs the validity of `p`
even though the path is empty. Only a path with a step needs a content
to walk by in `ReferentsHeld`. The two requirements therefore have
different domains.
-/

namespace Kernel

variable {σ : StateSetting}

/-- Each root named by a remaining act has a valid parameter where it is
a referent. For an ordinary root `formalValid` holds by definition. -/
def ParametersValidAt (st : State σ) (a : ArrivalAt σ) (later : List (Act σ)) : Prop :=
  ∀ act ∈ later, ∀ r path, act.place? = some ⟨.root r, path⟩ → formalValid st a r = true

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
the version. Selecting just a slot requires no value there. The target's
parameter must still be valid: one that ended can lack the element. -/
def ThroughElementsHeld (σ : StateSetting) (st : State σ) (v : SValuation) (a : ArrivalAt σ)
    (later : List (Act σ)) : Prop :=
  ∀ act ∈ later, ∀ ref path, act.place? = some ⟨.through ref, path⟩ →
    ∀ t ∈ st.targetsOf st.nodes.length ref, t.selected v (evalAll σ v st) = true →
    ∀ i rest, t.capture.below ++ path = .index i :: rest → rest ≠ [] →
    ∀ d, st.formal? t.root = some d → d.mode.isSome = true → formalValid st a t.root = true →
    ∀ b es ks, contentIn (evalAll σ v st) d.capture = some (.range b es ks) →
    ∀ (j : Nat) p, es[j]? = some p →
    ∀ ver w, st.rootVer t.root = some ver → contentValue (evalAll σ v st) ver = some w →
      (w.at? [j]).isSome = true

/-- An indirect read can select a target whose root no later act
names explicitly. It only needs `ReadBase`. Walking a direct path below
a valid parameter also needs a present value. -/
structure ReferentVersionsAt (st : State σ) (v : SValuation) (a : ArrivalAt σ)
    (later : List (Act σ)) : Prop where
  bases : ∀ r d ver ty, st.formal? r = some d → st.rootVer r = some ver → st.tyOf ver = some ty →
    ReadBase σ ty (contentValue (evalAll σ v st) ver) (st.projectionOf r).isSome
  direct : ∀ use ∈ later, ∀ r path, use.place? = some ⟨.root r, path⟩ → path ≠ [] →
    (st.formal? r).isSome = true → formalValid st a r = true → ReferentContent st v r
  projected : ProjectedElementsHeld σ st v a later
  through : ThroughElementsHeld σ st v a later

/-- The content required to walk below a valid parameter at any cut of
a transfer. -/
def ReferentVersionsHeld (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ p st a inputs, VersionStart R src m prior p st a inputs →
    ∀ acts pre post, (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) →
      acts = pre ++ post →
    ∀ b out, ActsTaken (R.setting src) st pre a b inputs out →
    ∀ v, out v → CoversUnder (R.setting src) (st.applyAll pre) b v →
      ReferentVersionsAt (st.applyAll pre) v b post

/-- The referent of each parameter that is valid at a cut of a transfer has its
content there, whether or not a later act walks below it. Borrowing the referent
itself walks no step, so `ReferentVersionsAt.direct` leaves that use out.

A parameter that ended can have none. A callee's row need not name a parameter
it does not use, and its write through another one may then replace what the
first refers to. A loop that writes through a reference it does not know the
place of lists every referent in scope, and its header takes the content of
such a version from the store, which holds nothing there
(`endedParameter` in `Fixtures/ReferentVersions.lean`). -/
def ReferentContentsHeld (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ p st a inputs, VersionStart R src m prior p st a inputs →
    ∀ acts pre post, (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) →
      acts = pre ++ post →
    ∀ b out, ActsTaken (R.setting src) st pre a b inputs out →
    ∀ v, out v → CoversUnder (R.setting src) (st.applyAll pre) b v →
      ∀ r, ((st.applyAll pre).formal? r).isSome = true → formalValid (st.applyAll pre) b r = true →
        ReferentContent (st.applyAll pre) v r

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
      (s : StrandId) (act : ActId) :
      R.stateAt src p = some st → R.Traced src s act (m :: prior) p a inputs →
      R.CallEnded src s act (m :: prior) p q a a1 args a2 →
      SymCode.into (R.symbolic src) q = .continuation p pre info post →
      ActsTaken (R.setting src) st pre a a1 inputs args →
      (∀ v, args v → CoversUnder (R.setting src) (st.applyAll pre) a1 v →
        CallReturned (R.setting src) (st.applyAll pre) info v a1 a2 params result ∧
        ReturnArgs (R.setting src) (st.applyAll pre) info v params) →
      ResultEntry (R.setting src) info result →
      PostconditionsAtReturn (R.setting src) info
        (returnFrame (R.setting src) params result a1.store a2.store a2.history) →
      InvariantsAtReturn (R.setting src) info
        (returnFrame (R.setting src) params result a1.store a2.store a2.history) →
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
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays → ReferencesSelect →
    ReferentsTyped → EveryDescribed ThroughWritesFilled

/-- Validity where the row stands, including before reading a copy and
before forming at the referent itself. No execution of the later act is
required. -/
def ParametersValid (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → ∀ acc later st a held, InRow R src m prior s f acc later st a held →
    ∀ v, held v → CoversUnder (R.setting src) st a v → ParametersValidAt st a later

/-- What is needed of this frame by a walker. Each cut uses only the
events that have happened by then. -/
def FrameParametersValid (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt) : Prop :=
  ∀ acc later st a held, InRow R src m prior s f acc later st a held →
    ∀ v, held v → CoversUnder (R.setting src) st a v → ParametersValidAt st a later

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
    (given : held v) (covers : CoversUnder (R.setting src) st a v) : ParametersValidAt st a later :=
  valid acc later st a held row v given covers

end Evaluation

variable {st : State σ} {a : ArrivalAt σ} {v : SValuation} {later : List (Act σ)}

/-- Validity for a formation at any path, including `[]`. Membership is
enough both before the holder read and after it. -/
theorem ParametersValidAt.form (valid : ParametersValidAt st a later)
    {name r : String} {path : SPath} {ty : σ.Ty} {extent : Option Term}
    (mem : Act.form name r path ty extent ∈ later) : formalValid st a r = true :=
  valid _ mem r path rfl

/-- The validity field a direct read needs. -/
theorem ParametersValidAt.read (valid : ParametersValidAt st a later)
    {name r : String} {path : SPath} (mem : Act.read name r path ∈ later) :
    formalValid st a r = true :=
  valid _ mem r path rfl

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
theorem ReferentVersionsAt.restrict {part : List (Act σ)} (all : ReferentVersionsAt st v a later)
    (mem : ∀ act ∈ part, act ∈ later) : ReferentVersionsAt st v a part :=
  ⟨all.bases, fun act h => all.direct act (mem act h), fun act h => all.projected act (mem act h),
    fun act h => all.through act (mem act h)⟩

/-- A row may use only an initial segment of the remaining acts.
In particular a call within the row starts this segment at its continuation. -/
theorem OnEdge.versionsAt {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {acts : List (Act (R.setting src))} {state : State (R.setting src)}
    {b : ArrivalAt (R.setting src)} {held : SValuation → Prop}
    (edge : OnEdge R src m prior s f acts state b held)
    (versions : ReferentVersionsHeld R src env start m prior)
    (given : held v) (covers : CoversUnder (R.setting src) state b v) :
    ReferentVersionsAt state v b acts := by
  obtain ⟨initial, first, before, after, inputs, transfer, eq, from_, taken⟩ := edge
  subst state
  have all := versions (SPt.of f.point) initial first inputs (.inr ⟨s, f, rfl, from_⟩) _ before
    (acts ++ after) transfer (List.append_assoc _ _ _) b held taken v given covers
  exact all.restrict fun _ mem => List.mem_append_left _ mem

/-- The content of each valid parameter's referent along a row's edge. -/
theorem OnEdge.contentAt {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {acts : List (Act (R.setting src))} {state : State (R.setting src)}
    {b : ArrivalAt (R.setting src)} {held : SValuation → Prop}
    (edge : OnEdge R src m prior s f acts state b held)
    (contents : ReferentContentsHeld R src env start m prior)
    (given : held v) (covers : CoversUnder (R.setting src) state b v)
    {r : String} (known : (state.formal? r).isSome = true) (valid : formalValid state b r = true) :
    ReferentContent state v r := by
  obtain ⟨initial, first, before, after, inputs, transfer, eq, from_, taken⟩ := edge
  subst state
  exact contents (SPt.of f.point) initial first inputs (.inr ⟨s, f, rfl, from_⟩) _ before
    (acts ++ after) transfer (List.append_assoc _ _ _) b held taken v given covers r known valid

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
  have ok := valid act mem r path place
  exact ⟨ok, atCut.direct act mem r path place steps formal ok⟩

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

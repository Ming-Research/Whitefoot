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

/-- The content required to walk below a valid parameter at any cut of
a transfer from a standing arrival. -/
def ReferentVersionsHeld (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s act p a inputs, R.Standing src m prior s act p a inputs →
    ∀ st acts pre post, (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) →
      R.stateAt src p = some st → acts = pre ++ post →
    ∀ b out, ActsTaken (R.setting src) st pre a b inputs out →
    ∀ v, out v → CoversUnder (R.setting src) (st.applyAll pre) b v →
    ∀ use ∈ post, ∀ r path, use.place? = some ⟨.root r, path⟩ → path ≠ [] →
      ((st.applyAll pre).formal? r).isSome = true → formalValid (st.applyAll pre) b r = true →
      ReferentContent (st.applyAll pre) v r

/-- Validity where the row stands, including before reading a copy and
before forming at the referent itself. No execution of the later act is
required. -/
def ParametersValid (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → ∀ acc later st a held, InRow R src m prior s f acc later st a held →
    ∀ v, held v → CoversUnder (R.setting src) st a v → ParametersValidAt st a later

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

/-- The part of `LeadsAlike` needed by a row. Its remaining acts may
be just a prefix of the transfer's remaining acts. -/
theorem InRow.referentsHeld {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {acc : List RowEvent} {acts : List (Act (R.setting src))} {state : State (R.setting src)}
    {b : ArrivalAt (R.setting src)} {held : SValuation → Prop}
    (row : InRow R src m prior s f acc acts state b held) (ready : Ready m s f)
    (versions : ReferentVersionsHeld R src env start m prior)
    (parameters : ParametersValid R src env start m prior)
    (given : held v) (covers : CoversUnder (R.setting src) state b v) :
    ReferentsHeld (R.setting src) state v b acts := by
  have valid := parameters s f ready acc acts state b held row v given covers
  obtain ⟨initial, before, after, inputs, transfer, source, eq, stood, taken⟩ := row.1
  subst state
  intro act mem r path place steps formal
  have ok := valid act mem r path place
  exact ⟨ok, versions _ _ _ _ _ stood initial _ before (acts ++ after) transfer source
    (List.append_assoc _ _ _) b held taken v given covers act (List.mem_append_left _ mem) r path place steps formal ok⟩

end Kernel

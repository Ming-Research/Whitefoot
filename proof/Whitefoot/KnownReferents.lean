module

public import Whitefoot.SourceRootTypes

/-!
# What the states say of a reference whose referent the source fixes (part L8)

Where each way to a point gives a reference binding one and the same whole root, the
acts name that root for the places below the reference (`referentAt`): they read, write
and form there without the reference. The machine gets there by what the binding holds.
`ReferentsKnown` says that the two meet: the version the state has of such a binding
refers to that root and to nothing else, and where the root is a parameter's referent
the parameter still has what it was passed.

It is static, of the symbolic code alone, as `SourceRootsTyped` is.
`Fixtures/KnownReferents.lean` compares whole programs with it.
-/

@[expose] public section


namespace Kernel

variable {σ : StateSetting}

/-- The version `ver` is a reference to the whole of `root` on every way to the point:
its one target is the root, under no condition and no choice, and what it captured
there is the run the root is of, where the root is of one. -/
def State.refersWhole (st : State σ) (ver root : String) : Bool :=
  match st.targetsOf st.nodes.length ver with
  | [t] => t.root == root && t.path.isEmpty && t.cond.isEmpty && t.choice.isNone &&
      t.capture == (((st.formal? root).bind (·.mode)).map Capture.formal).getD .plain
  | _ => false

/-- Each reference binding whose referent the source fixes at `pos` has a version that
refers to it (`State.refersWhole`), and a parameter whose referent it is has its version
at entry (`State.passedKept`). -/
def KnownThere (f : SourceFn) (pos : SPos) (st : State σ) : Prop :=
  ∀ r root ver, referentAt f pos r = some root → st.rootVer r = some ver →
    st.refersWhole ver root = true ∧ st.passedKept root = true

/-- #2193. At each point of an accepted program read truly, and after some of the acts of each
of its edges. A binding with a known referent is assigned no other reference
(`rebindsRoot`), and the source read truly only copies it (`ReferencesRead`), so its
version is the one it was declared with or, for a parameter, the one at entry. -/
def ReferentsKnown : Prop :=
  ∀ (R : Reader) (src : SourceProgram), R.Accepts src →
    StateReading (R.source src) (R.params src) (R.stateParams src) (Code.consts (P := SourcePt) (R.code src)) →
    StateLaws (R.setting src) →
  ∀ f ∈ (R.source src).fns, ∀ p st acts pre post, (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) →
    p.fn = f.name → acts = pre ++ post → KnownThere f p.pos (st.applyAll pre)

end Kernel

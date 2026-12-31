module

public import Whitefoot.DescribeProof.CalleeEnds.Expression
public import Whitefoot.DescribeProof.CalleeEnds.RecordedExit
public import Whitefoot.DescribeProof.Forms.Taken

/-!
# The value of a single-expression return (part L8, #2189)

A direct call or object creation gives the result its own name. Only a
constructor can restrict the set of variants at this exit. Check that the
acts for that expression actually created the node that fixes the tag.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open RootTypes StateProof.Extend FormsProof LedAlike

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {f : SourceFn} {pos : SPos} {s e : Tree} {m : PartMove}
  {rd : ActReads σ} {rootTy : String → Option σ.Ty} {pageTy : σ.Ty → Option σ.Ty}
  {st : State σ} {ty : σ.Ty} {a b : ArrivalAt σ} {prior out : SValuation → Prop}
  {ex : SymExit} {acts : List (Act σ)}

/-- The phase-zero name shared by the producing and ending edges. -/
def exitName (pos : SPos) (tag : String) : String := s!"{pos}.0 {tag}"

def Constructs (prm : RowParams) (src : Source) (e : Tree) (k : Nat) : Prop :=
  ∃ ck fields, e.kids = [.node "call" ck] ∧ resolveCall prm src (.node "call" ck) = .construction k fields

theorem Constructs.unnamed {k : Nat} (h : Constructs prm src e k) :
    declaredCall? prm sp src f.name e = none ∧ objectOf prm src e = none ∧ tailArgs prm src f e = none := by
  obtain ⟨ck, fields, kids, resolved⟩ := h
  simp [declaredCall?, callOf, instanceOf?, objectOf, tailArgs, kids, resolved]

/-- An expression whose value the acts of its row make transfers to no body. -/
theorem evaluated_stays {rd : ActReads σ} {truth : σ.Ty} {fuel : Nat} {name : String} {x : List (Act σ) × String}
    (eval : exprActs prm sp src rd truth fuel name e = some x) : tailArgs prm src f e = none := by
  cases passed : tailArgs prm src f e with
  | none => rfl
  | some as =>
    exfalso
    unfold tailArgs at passed
    split at passed
    · next ck kids =>
      split at passed
      · split at passed
        · next resolved => simp [exprActs, kids, resolved] at eval
        · cases passed
      · cases passed
    · cases passed

theorem single_exit (kind : s.prod = "return_stmt") (one : s.kids.filter (·.prod == "expr") = [e])
    (record : statementExit prm sp src f pos s = some ex) :
    ex.value = (if (declaredCall? prm sp src f.name e).isSome || (objectOf prm src e).isSome ||
        (tailArgs prm src f e).isSome then
      (exitName pos "result") else (exitName pos "value")) ∧
    ∀ ns, ex.info.mayHold = some ns → ∃ k ∈ ns, Constructs prm src e k := by
  simp only [statementExit, kind, beq_self_eq_true, ↓reduceIte, one, Option.some.injEq] at record
  subst ex
  constructor
  · split <;> rfl
  · intro ns selected
    dsimp only at selected
    split at selected
    · next ck kids =>
      split at selected
      · next k fields resolved =>
        cases selected
        exact ⟨k, List.mem_cons_self, ck, fields, kids, resolved⟩
      · cases selected
    · cases selected

theorem named_exit (kind : s.prod = "return_stmt") (one : s.kids.filter (·.prod == "expr") = [e])
    (record : statementExit prm sp src f pos s = some ex)
    (named : ((declaredCall? prm sp src f.name e).isSome || (objectOf prm src e).isSome ||
      (tailArgs prm src f e).isSome) = true)
    (made : Produced st prior (exitName pos "result") ty) : ExitValue st prior ex ty := by
  obtain ⟨name, tags⟩ := single_exit kind one record
  rw [ite_eq_left named] at name
  refine ⟨by rw [name]; exact made, ?_⟩
  intro ns selected
  obtain ⟨k, _, tag⟩ := tags ns selected
  obtain ⟨noCall, noObj, noTail⟩ := tag.unnamed (sp := sp) (f := f)
  rw [noCall, noObj, noTail] at named
  cases named

theorem expression_exit (reads : StateReading src prm sp bound) (laws : StateLaws σ)
    (counts : CountsFit σ) (hf : f ∈ src.fns) (map : MapRead prm sp src f rootTy pageTy)
    (kind : s.prod = "return_stmt") (one : s.kids.filter (·.prod == "expr") = [e])
    (record : statementExit prm sp src f pos s = some ex)
    (plain : declaredCall? prm sp src f.name e = none) (ordinary : objectOf prm src e = none)
    (walk : WalkReads prm sp src f pos m rd) (mem : (pos, m.written e) ∈ typedExprs f)
    (result : rd.exprTy e = some ty) (wf : WF st) (roots : Rooted rd (nameTy sp f pos m rootTy) st)
    {fuel : Nat} {v : String} (eval : exprActs prm sp src rd σ.truth fuel (exitName pos "value") e = some (acts, v))
    {rest : List (Act σ)} (formed : st.actsFormed (acts ++ rest) = true)
    (taken : ActsTaken σ st (acts ++ rest) a b prior out) :
    ExitValue (st.applyAll (acts ++ rest)) out ex ty := by
  obtain ⟨name, tags⟩ := single_exit kind one record
  simp only [plain, ordinary, evaluated_stays (f := f) eval, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at name
  obtain ⟨first, last⟩ := formed_append formed
  obtain ⟨_, _, evaluated, tail⟩ := taken_split acts taken
  rw [State.applyAll_append]
  refine ExitValue.kept laws (applyAll_wf laws wf first) last tail ⟨?_, ?_⟩
  · rw [name]
    exact returned_expression reads laws counts hf map walk mem result wf roots eval first evaluated
  · intro ns selected
    obtain ⟨k, listed, ck, fields, call, resolved⟩ := tags ns selected
    obtain ⟨act, inside, makes⟩ := construction_makes call resolved eval
    rw [name]
    exact ⟨k, listed, makes_in laws wf first inside makes⟩

/-- Both forms of list packing use the declared result type and tag zero.
The name is independent of the phase at which packing occurs. -/
theorem packed_exit (kind : s.prod = "return_stmt")
    (many : ∀ t, s.kids.filter (·.prod == "expr") ≠ [t])
    (record : statementExit prm sp src f pos s = some ex)
    (result : (sp.declared f.name).map (·.resultTy) = some ty)
    (laws : StateLaws σ) (wf : WF st) (formed : st.actsFormed acts = true)
    (taken : ActsTaken σ st acts a b prior out) {fs : List (SStep × String)}
    (mem : Act.construct (exitName pos "values") 0 fs ty ∈ acts) :
    ExitValue (st.applyAll acts) out ex ty := by
  simp only [statementExit, kind, beq_self_eq_true, ↓reduceIte, result] at record
  cases record
  exact ExitValue.construct laws wf formed taken mem (fun _ eq => by cases eq)

/-- The failure branch constructs the Err alternative numbered in the
function's own result type. -/
theorem propagated_exit (kind : s.prod ≠ "return_stmt") (passed : (propagated? s).isSome = true)
    (record : statementExit prm sp src f pos s = some ex)
    (result : (sp.declared f.name).map (·.resultTy) = some ty) :
    ∃ k, (σ.variants ty).bind (indexIn "Err") = some k ∧
      ex = ⟨(exitName pos "failed"), .propagated k⟩ := by
  simp only [statementExit, beq_false_of_ne kind, Bool.false_eq_true, ↓reduceIte, passed,
    result, Option.bind_eq_bind, Option.bind_some, Option.map_eq_some_iff] at record
  obtain ⟨⟨t, k⟩, hk, rfl⟩ := record
  obtain ⟨variants, found, hk⟩ := Option.bind_eq_some_iff.1 hk
  obtain ⟨i, number, eq⟩ := Option.bind_eq_some_iff.1 hk
  cases eq
  exact ⟨_, Option.bind_eq_some_iff.2 ⟨variants, found, number⟩, rfl⟩

end Kernel.DescribeProof.CalleeEnds

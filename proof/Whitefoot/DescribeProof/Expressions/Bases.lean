module

public import Whitefoot.DescribeProof.ClauseReads.Entry
public import Whitefoot.DescribeProof.Expressions.Operands
public import Whitefoot.DescribeProof.Expressions.PlaceRows
public import Whitefoot.StateProof.RunConstants

/-!
# Where the name of a place starts

A place starts at the binding its name has in scope, or else at the storage of the
constant of that name (`ActReads.base`). Both the acts and the row resolve it so
(`Based.starts`). No parameter's referent is such a root (`OnEdge.based`), the arrival has
the root where `rootPlace` has it (`NamesPlaced.base`), and where the root is a binding
that holds a reference the walk gives its validity, while a constant holds none
(`OperandPremises.base_valid`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open FormsProof StateProof RootsMade

/-! ## What a reading resolves -/

/-- The names of a reading are bindings of the activation, and the constants it names are
known to the setting and to the rows. -/
structure Based (σ : StateSetting) (prm : RowParams) (source : Source) (rd : ActReads σ) : Prop where
  own : ∀ x r, List.lookup x rd.names = some r → referentBinding r = none
  known : ∀ x, rd.constant x = true → (σ.constant x).isSome = true ∧ (prm.constant source x).isSome = true

theorem Based.root {σ : StateSetting} {prm : RowParams} {source : Source} {rd : ActReads σ}
    (based : Based σ prm source rd) {x r : String} (base : rd.base x = some r) : PlainRoot r := by
  rcases ActReads.base_cases base with scope | ⟨_, _, rfl⟩
  · exact .inl (based.own x r scope)
  · exact .inr ⟨x, rfl⟩

theorem Based.starts {σ : StateSetting} {prm : RowParams} {source : Source} {rd : ActReads σ}
    (based : Based σ prm source rd) {x r : String} (base : rd.base x = some r) (act : ActId) :
    Starts prm source act rd.names x (rootPlace act r) := by
  rcases ActReads.base_cases base with scope | ⟨free, known, rfl⟩
  · exact .inl ⟨r, scope, rootPlace_binding act (constantOfRoot_own (based.own x r scope))⟩
  · exact .inr ⟨free, (based.known x known).2, rootPlace_constant act x⟩

theorem NamesPlaced.base {σ : StateSetting} {prm : RowParams} {source : Source} {rd : ActReads σ} {act : ActId}
    {st : State σ} {a : ArrivalAt σ} {held : SValuation → Prop} (placed : NamesPlaced rd.names act st a held)
    (based : Based σ prm source rd) {v : SValuation} (holds : held v) (covers : CoversUnder σ st a v)
    {x r : String} (base : rd.base x = some r) : a.place r = some (rootPlace act r) := by
  rcases ActReads.base_cases base with scope | ⟨_, _, rfl⟩
  · rw [rootPlace_binding act (constantOfRoot_own (based.own x r scope))]
    exact (placed v holds covers).1 x r scope
  · rw [rootPlace_constant]
    exact (placed v holds covers).2 x

/-- Every reading of a statement names constants by the same check. -/
theorem reading_constants {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {source : Source}
    {fn : SourceFn} {pt : SourcePt} {tree : Tree} {rd : ActReads σ} {fuel : Nat} {q : SPos} {written : Tree → Tree}
    (listed : (tree, rd, fuel, q, written) ∈ rowReads prm sp source fn pt) :
    rd.constant = usesConstant σ prm source fn := by
  unfold rowReads at listed
  split at listed
  · cases listed
  · dsimp only at listed
    rcases List.mem_cons.1 listed with is | listed
    · cases is
      rfl
    · rcases List.mem_append.1 listed with listed | listed
      · obtain ⟨mv, _, is⟩ := List.mem_map.1 listed
        cases is
        rfl
      · split at listed
        · cases List.mem_singleton.1 listed
          rfl
        · cases listed

theorem reading_based {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {source : Source}
    {bound : List (String × Owned)} (reads : StateReading source prm sp bound) {fn : SourceFn} (hf : fn ∈ source.fns)
    {pt : SourcePt} {tree : Tree} {rd : ActReads σ} {fuel : Nat} {q : SPos} {written : Tree → Tree}
    (listed : (tree, rd, fuel, q, written) ∈ rowReads prm sp source fn pt) : Based σ prm source rd where
  own _ _ scope := (reading_root reads hf listed scope).own reads hf
  known x known := by
    rw [reading_constants listed] at known
    obtain ⟨known, _, there⟩ := usesConstant_known known
    exact ⟨known, there⟩

/-! ## On an edge -/

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

theorem OperandPremises.based (given : OperandPremises env start received m prior s f K fn rd q written) :
    Based (R.setting src) (R.params src) (R.source src) rd := by
  obtain ⟨_, _, h⟩ := given.premises
  obtain ⟨_, _, listed⟩ := given.reads
  exact reading_based h.reads (List.mem_of_find?_eq_some given.fn_) listed

/-- At any prefix of an edge, the root a name stands for is no parameter's referent. -/
theorem _root_.Kernel.OnEdge.based (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    {acts : List (Act (R.setting src))} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)}
    {held : SValuation → Prop} (edge : OnEdge R src m prior s f acts st a held)
    (based : Based (R.setting src) (R.params src) (R.source src) rd) {x r : String} (base : rd.base x = some r) :
    st.formal? r = none ∧ PlainRoot r :=
  ⟨edge.plain accepts reads laws (based.root base), based.root base⟩

/-- An arrival on an edge holds each constant's own value at its storage. -/
theorem _root_.Kernel.OnEdge.constant_stored (reads : R.Reads src)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    {acts : List (Act (R.setting src))} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)}
    {held : SValuation → Prop} (edge : OnEdge R src m prior s f acts st a held) {v : SValuation} (holds : held v)
    {c : String} (known : ((R.setting src).constant c).isSome = true) :
    ∃ w, a.store.get? ⟨.constant c, []⟩ = some (.owned w) := by
  obtain ⟨⟨ty, k⟩, hk⟩ := Option.isSome_iff_exists.1 known
  obtain ⟨-, w, hw, -, -⟩ := reads.constants c ty k hk
  have there : m.store.get? ⟨.constant c, []⟩ = some (.owned w) := ClauseReads.constants_stand reach hw
  obtain ⟨st0, a0, before, after, inputs, _, _, origin, taken⟩ := edge
  obtain ⟨⟨v0, initial⟩, _, kept⟩ := acts_keepConstants taken holds
  have first : m.store.root? (.constant c) = a0.store.root? (.constant c) := by
    cases origin with
    | point _ _ _ _ => rfl
    | called _ _ _ _ _ _ _ _ _ _ _ _ _ _ taken' _ _ _ =>
      obtain ⟨⟨u, args, _⟩, _⟩ := initial
      exact (acts_keepConstants taken' args).2.2 c ty k hk
  exact ⟨w, ((first.trans (kept c ty k hk)).symm).trans there⟩

/-- The root a name stands for holds no reference that the arrival counts as ended, where
the walk says so of a binding. -/
theorem OperandPremises.base_valid (given : OperandPremises env start received m prior s f K fn rd q written)
    {acts : List (Act (R.setting src))} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)}
    {held : SValuation → Prop} (edge : OnEdge R src m prior s f acts st a held) {v : SValuation} (holds : held v)
    {x r : String} (base : rd.base x = some r) (placed : a.place r = some (rootPlace f.readAct r))
    (valid : ∀ below, rootPlace f.readAct r = ⟨.binding f.readAct r, below⟩ →
      a.place r = some (Place.binding f.readAct r) → holderValid a r = true) : holderValid a r = true := by
  obtain ⟨_, _, h⟩ := given.premises
  rcases ActReads.base_cases base with scope | ⟨_, known, rfl⟩
  · have own := rootPlace_binding f.readAct (constantOfRoot_own (given.based.own x r scope))
    exact valid [] own (placed.trans (congrArg some own))
  · obtain ⟨w, stored⟩ := edge.constant_stored h.reads
      (ClauseReads.reaches_of_mem given.so.execution List.mem_cons_self) holds (given.based.known x known).1
    rw [rootPlace_constant] at placed
    unfold holderValid
    rw [placed, Option.all_some, stored]
    rfl

end DescribeProof
end Kernel

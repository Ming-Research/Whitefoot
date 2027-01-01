module

public import Whitefoot.DescribeProof.Expressions.RunForms
public import Whitefoot.DescribeProof.Expressions.RunParts
public import Whitefoot.DescribeProof.Expressions.EdgeTypes
public import Whitefoot.DescribeProof.Expressions.Operands
public import Whitefoot.DescribeProof.Expressions.PlaceOffsets

/-!
# Where a run is not formed (part L8, #2200)

The row stops where a run's lower endpoint is past its upper one, or its upper one past
the elements of the run it is taken of. The act that names the run is undefined there:
the endpoints' names hold the values the row found, of the types the state gives the
names (`ends_hold`), and what the forming acts do before that act keeps them
(`asks_stop`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs RootTypes StateProof.Extend

/-! ## Types after a part of an edge -/

section Edge

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId}
  {f : Frame SourcePt} {fn : SourceFn} {pre acts later : List (Act (R.setting src))} {st : State (R.setting src)}
  {a : ArrivalAt (R.setting src)} {held : SValuation → Prop}

/-- An expression the reading types, evaluated on an edge after the acts `pre`, has the
type the reading gives it there. -/
theorem _root_.Kernel.OnEdge.given_after (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) (found : (R.source src).fn? f.point.fn = some fn)
    (edge : OnEdge R src m prior s f (pre ++ (acts ++ later)) st a held)
    {tree : Tree} {rd : ActReads (R.setting src)} {fuel : Nat} {q : SPos} {written : Tree → Tree}
    (listed : (tree, rd, fuel, q, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point) {e : Tree}
    (typed : (q, written e) ∈ typedExprs fn) {fuel' : Nat} {name x : String}
    (gives : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel' name e =
      some (acts, x)) :
    ∃ t, rd.exprTy e = some t ∧
      ((st.applyAll pre).applyAll acts).tyOf (((st.applyAll pre).applyAll acts).canon x) = some t := by
  have formed := (edge.formed accepts reads laws).2
  rw [FormsProof.actsFormed_append, FormsProof.actsFormed_append, Bool.and_eq_true, Bool.and_eq_true] at formed
  obtain ⟨st0, _, before, after, _, transfer, rfl, _⟩ := edge
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some found
  have named : (SPt.of f.point).fn = fn.name := (eq_of_beq (by have is := List.find?_some found; exact is)).symm
  obtain ⟨wf, wanted⟩ := (coded R src accepts reads laws hf).along _ st0 _ (before ++ pre) (acts ++ (later ++ after))
    transfer named (by simp only [List.append_assoc])
  rw [State.applyAll_append] at wf wanted
  obtain ⟨_, _, map⟩ := RootTypes.map_read reads hf
  exact row_typed reads laws hf map listed (fun _ mem => held_at reads hf map wf wanted mem)
    (roots_typed reads hf map.toMapGiven wf wanted) wf typed gives formed.2.1

end Edge

/-! ## The endpoints -/

section Walk

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

/-- The endpoints' names have the types the reading gives the endpoints, after the acts of
both. -/
theorem ends_types (given : OperandPremises env start received m prior s f K fn rd q written) {e : Tree}
    {run : RunBorrow} (is : e.prod = "expr") (borrowed : borrowedRun e = some run) (mem : (q, written e) ∈ typedExprs fn)
    {nlo nhi lo hi : String} {fl fu : Nat} {bs ls us more : List (Act (R.setting src))}
    (one : atomActs rd nlo fl run.lo = some (ls, lo)) (two : atomActs rd nhi fu run.hi = some (us, hi))
    {st : State (R.setting src)} {b : ArrivalAt (R.setting src)} {held : SValuation → Prop}
    (edge : Kernel.OnEdge R src m prior s f (bs ++ ((ls ++ us) ++ more)) st b held) :
    ∃ tl tu, rd.exprTy (atomExpr run.lo) = some tl ∧ rd.exprTy (atomExpr run.hi) = some tu ∧
      ((st.applyAll bs).applyAll (ls ++ us)).tyOf (((st.applyAll bs).applyAll (ls ++ us)).canon lo) = some tl ∧
      ((st.applyAll bs).applyAll (ls ++ us)).tyOf (((st.applyAll bs).applyAll (ls ++ us)).canon hi) = some tu := by
  obtain ⟨w, permits, h⟩ := given.premises
  obtain ⟨tree, top, listed⟩ := given.reads
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.fn_
  obtain ⟨mv, held_, back, _, _⟩ := reading_written h.reads hf listed
  rw [back] at mem
  obtain ⟨⟨loAtom, loTyped, _⟩, hiAtom, hiTyped, _⟩ := run_ends h.reads hf held_ is borrowed mem
  rw [← back] at loTyped hiTyped
  obtain ⟨lk, isLo⟩ := node_of loAtom (by decide)
  obtain ⟨uk, isHi⟩ := node_of hiAtom (by decide)
  obtain ⟨wf, formed⟩ := edge.formed h.accepts h.reads h.laws
  rw [FormsProof.actsFormed_append, FormsProof.actsFormed_append, FormsProof.actsFormed_append] at formed
  simp only [Bool.and_eq_true] at formed
  obtain ⟨formedBs, ⟨formedLs, formedUs⟩, _⟩ := formed
  have wf1 := acts_wellFormed h.laws wf formedBs
  have wf2 := acts_wellFormed h.laws wf1 formedLs
  have givesLo : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fl nlo
      (atomExpr run.lo) = some (ls, lo) := by
    rw [isLo] at one ⊢
    exact exprActs_atom.trans one
  have givesHi : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fu nhi
      (atomExpr run.hi) = some (us, hi) := by
    rw [isHi] at two ⊢
    exact exprActs_atom.trans two
  obtain ⟨tl, exprLo, typeLo⟩ := OnEdge.given_after (pre := bs) (acts := ls) (later := us ++ more) h.accepts h.reads h.laws
    given.fn_ (by simpa only [List.append_assoc] using edge) listed loTyped givesLo
  obtain ⟨tu, exprHi, typeHi⟩ := OnEdge.given_after (pre := bs ++ ls) (acts := us) (later := more) h.accepts h.reads h.laws
    given.fn_ (by simpa only [List.append_assoc] using edge) listed hiTyped givesHi
  refine ⟨tl, tu, exprLo, exprHi, ?_, ?_⟩
  · rw [State.applyAll_append]
    exact type_kept h.laws wf2 formedUs ((Formed.walks_rootless rd fu).atom _ _ _ two) typeLo
  · rw [State.applyAll_append]
    rw [State.applyAll_append] at typeHi
    exact typeHi

/-- The types and words are fixed before an optional projection.
Only the values depend on the covered valuation. -/
structure RunEnds {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (out : SValuation → Prop)
    (lo hi : String) (z u : Int) (tl tu : σ.Ty) : Prop where
  lower : st.tyOf (st.canon lo) = some tl
  upper : st.tyOf (st.canon hi) = some tu
  values : ∀ v, out v → CoversUnder σ st a v →
    (contentIn (evalAll σ v st) (st.canon lo) = some (.owned (.int 64 false z)) ∧
      typedHeld σ (.owned (.int 64 false z)) tl = true) ∧
    contentIn (evalAll σ v st) (st.canon hi) = some (.owned (.int 64 false u)) ∧
      typedHeld σ (.owned (.int 64 false u)) tu = true

theorem ends_at_cut (given : OperandPremises env start received m prior s f K fn rd q written)
    {e : Tree} {run : RunBorrow} (is : e.prod = "expr") (borrowed : borrowedRun e = some run)
    (mem : (q, written e) ∈ typedExprs fn) {nlo nhi lo hi : String} {fl fu : Nat}
    {bs ls us more : List (Act (R.setting src))}
    (one : atomActs rd nlo fl run.lo = some (ls, lo)) (two : atomActs rd nhi fu run.hi = some (us, hi))
    {st : State (R.setting src)} {b c : ArrivalAt (R.setting src)} {held out : SValuation → Prop}
    (edge : Kernel.OnEdge R src m prior s f (bs ++ ((ls ++ us) ++ more)) st b held) {z u : Int}
    (stand : EndsStand rd run lo hi z u ((st.applyAll bs).applyAll (ls ++ us)) c out) :
    ∃ tl tu, RunEnds ((st.applyAll bs).applyAll (ls ++ us)) c out lo hi z u tl tu := by
  obtain ⟨tl, tu, exprLo, exprHi, typeLo, typeHi⟩ := ends_types given is borrowed mem one two edge
  refine ⟨tl, tu, typeLo, typeHi, ?_⟩
  intro v holds covers
  obtain ⟨⟨x, tx⟩, y, ty⟩ := stand v holds covers
  exact ⟨⟨x, tx _ exprLo⟩, y, ty _ exprHi⟩

/-- A covered input suffices to convert the row's natural comparison
and bound the extent. No valuation after formation is needed. -/
theorem RunEnds.count (reads : R.Reads src) (laws : StateLaws (R.setting src))
    {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {out : SValuation → Prop}
    {lo hi : String} {z u : Int} {tl tu : (R.setting src).Ty}
    (ends : RunEnds st a out lo hi z u tl tu) (input : ∃ v, out v ∧ CoversUnder (R.setting src) st a v)
    {sub : Option Subscript} {base result : Held} (order : z.toNat ≤ u.toNat)
    (made : RunMade sub a.store z u base result) :
    0 ≤ z ∧ z ≤ u ∧ ∀ r es ks, result = .range r es ks →
      (R.setting src).typed (.int 64 false (Int.ofNat es.length)) ((R.setting src).int 64 false) = true := by
  obtain ⟨v, holds, covers⟩ := input
  obtain ⟨⟨_, lower⟩, _, upper⟩ := ends.values v holds covers
  have least := laws.count_words.counts z tl (typed_of_typedHeld lower)
  have high := laws.count_words.counts u tu (typed_of_typedHeld upper)
  have ordered : z ≤ u := by omega
  refine ⟨least, ordered, ?_⟩
  rintro r es ks rfl
  exact run_counted reads.lengths (typed_of_typedHeld upper) ordered least made

/-! ## The act that names the run -/

/-- The forming acts before the one that names the run are taken, and a run it is taken of
is what the reference it is formed below holds. -/
def NamedOf {σ : StateSetting} (st : State σ) (form : List (Act σ)) (lo hi : String) (a : ArrivalAt σ)
    (held : SValuation → Prop) (base : Held) : Prop :=
  ∃ pre last parent b out, form = pre ++ [last] ∧ last.interval? = some (lo, hi, parent) ∧ Formed.Rootless pre ∧
    ActsTaken σ st pre a b held out ∧ ∀ rb es keys, base = .range rb es keys → ∃ ref, parent = some ref ∧
      (st.applyAll pre).startsInRun (.through ref) = true ∧ ∀ v, out v → CoversUnder σ (st.applyAll pre) b v →
        contentIn (evalAll σ v (st.applyAll pre)) ((st.applyAll pre).canon ref) = some (.range rb es keys)

/-- What a name holds, of the type the state gives it, it holds after acts that place no
root. -/
theorem operand_held {σ : StateSetting} (laws : StateLaws σ) {st : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop} (taken : ActsTaken σ st acts a b prior out) (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true) (rootless : Formed.Rootless acts) {x : String} {h : Held} {t : σ.Ty}
    (type : st.tyOf (st.canon x) = some t)
    (value : ∀ v, prior v → CoversUnder σ st a v →
      contentIn (evalAll σ v st) (st.canon x) = some h ∧ typedHeld σ h t = true) :
    ∀ w, out w → CoversUnder σ (st.applyAll acts) b w → OperandHolds σ (st.applyAll acts) w x h := by
  intro w holds covers
  have type' := type_kept laws wf formed rootless type
  obtain ⟨content, typed⟩ := valued_kept laws taken wf formed rootless (x := x) (h := h) (fun v o c => by
    obtain ⟨content, typed⟩ := value v o c
    refine ⟨content, fun h' t' is is' => ?_⟩
    cases content.symm.trans is
    cases type.symm.trans is'
    exact typed) w holds covers
  exact ⟨content, t, type', typed _ _ content type'⟩

/-- Carry the two operands to the final act, including when a
projection from the parent intervenes. -/
theorem RunEnds.after {σ : StateSetting} (laws : StateLaws σ)
    {st : State σ} {a b : ArrivalAt σ} {held out : SValuation → Prop}
    {lo hi : String} {z u : Int} {tl tu : σ.Ty}
    (ends : RunEnds st a held lo hi z u tl tu) {pre : List (Act σ)}
    (taken : ActsTaken σ st pre a b held out) (wf : st.WellFormed = true)
    (formed : st.actsFormed pre = true) (quiet : Formed.Rootless pre) :
    ∀ v, out v → CoversUnder σ (st.applyAll pre) b v →
      OperandHolds σ (st.applyAll pre) v lo (.owned (.int 64 false z)) ∧
      OperandHolds σ (st.applyAll pre) v hi (.owned (.int 64 false u)) := by
  have lower := operand_held laws taken wf formed quiet ends.lower fun v o c => (ends.values v o c).1
  have upper := operand_held laws taken wf formed quiet ends.upper fun v o c => (ends.values v o c).2
  exact fun v o c => ⟨lower v o c, upper v o c⟩

/-- Where the endpoints are reversed, or the upper one is past the run, the act that names
the run is undefined. -/
theorem asks_stop {σ : StateSetting} (laws : StateLaws σ) {st : State σ} {form : List (Act σ)} {lo hi : String}
    {a : ArrivalAt σ} {held : SValuation → Prop} {base : Held} (named : NamedOf st form lo hi a held base)
    (wf : st.WellFormed = true) (formed : st.actsFormed form = true) {z u : Int} {tl tu : σ.Ty}
    (ends : RunEnds st a held lo hi z u tl tu) :
    (u.toNat < z.toNat → FormStops st form a held) ∧
      ∀ rb es keys, base = .range rb es keys → es.length < u.toNat → FormStops st form a held := by
  obtain ⟨pre, last, parent, b, out, rfl, interval, rootless, taken, runs⟩ := named
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  have words := ends.after laws taken wf formed.1 rootless
  constructor
  · intro less
    exact ⟨pre, last, [], b, out, rfl, taken, fun v o c => reversed_site interval (words v o c).1 (words v o c).2 less⟩
  · intro rb es keys is over
    obtain ⟨ref, rfl, starts, content⟩ := runs rb es keys is
    exact ⟨pre, last, [], b, out, rfl, taken, fun v o c =>
      over_site interval (words v o c).1 (words v o c).2 starts (content v o c) over⟩

/-- So the row's stops at a run's endpoints are the acts' (`RunAsks`), and what is left to
show of the forming acts is what they name. -/
theorem asks_of_named (given : OperandPremises env start received m prior s f K fn rd q written) {e : Tree}
    {run : RunBorrow} (is : e.prod = "expr") (borrowed : borrowedRun e = some run) (mem : (q, written e) ∈ typedExprs fn)
    {nlo nhi lo hi name : String} {fl fu : Nat} {bs ls us form later : List (Act (R.setting src))}
    (one : atomActs rd nlo fl run.lo = some (ls, lo)) (two : atomActs rd nhi fu run.hi = some (us, hi))
    {st : State (R.setting src)} {b c : ArrivalAt (R.setting src)} {held out : SValuation → Prop}
    (edge : K.Edge (bs ++ ((ls ++ us) ++ (form ++ later))) st b held) {z u : Int} {base : Held} {sub? : Option Subscript}
    (stand : EndsStand rd run lo hi z u ((st.applyAll bs).applyAll (ls ++ us)) c out)
    (named : NamedOf ((st.applyAll bs).applyAll (ls ++ us)) form lo hi c out base)
    (formed : ∀ r, z.toNat ≤ u.toNat → RunMade sub? c.store z u base r →
      RunFormed ((st.applyAll bs).applyAll (ls ++ us)) form name r c out) :
    RunAsks sub? ((st.applyAll bs).applyAll (ls ++ us)) form name c out base z u := by
  obtain ⟨w, permits, h⟩ := given.premises
  obtain ⟨_, _, ends⟩ := ends_at_cut given is borrowed mem one two (given.edge edge) stand
  obtain ⟨wf, all⟩ := (given.edge edge).formed h.accepts h.reads h.laws
  rw [FormsProof.actsFormed_append, FormsProof.actsFormed_append, FormsProof.actsFormed_append _ form] at all
  simp only [Bool.and_eq_true] at all
  obtain ⟨formedBs, formedEnds, formedForm, _⟩ := all
  have wf' := acts_wellFormed h.laws (acts_wellFormed h.laws wf formedBs) formedEnds
  obtain ⟨low, past⟩ := asks_stop h.laws named wf' formedForm ends
  exact ⟨low, fun rb es keys is _ over => past rb es keys is over, formed⟩

end Walk

end DescribeProof
end Kernel

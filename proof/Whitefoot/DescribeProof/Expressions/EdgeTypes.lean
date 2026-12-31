module

public import Whitefoot.DescribeProof.Expressions.EdgeSource
public import Whitefoot.DescribeProof.Transfers
public import Whitefoot.RowActsStatements
public import Whitefoot.DescribeProof.RootTypes.Proved

/-!
# The types of the operands an edge evaluates (part L8, #2182)

Part of the way along an edge whose source has `EdgeTyping`, the state is
well formed, what the edge does next is formed in it, and the acts of each
expression the point's reading types leave its name a node of the type the
reading gives it (`EdgeSource.At.typed`). `OnEdge.typed` and the others are the
same of the edges of an accepted program. The roots have the source's types there
(`Coded`), a part move's slots among them: a slot has a version only where the
move's first row has acts, which read each part it takes as a place that has a
type.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open RootTypes StateProof StateProof.Extend

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId}
  {f : Frame SourcePt} {fn : SourceFn} {acts later : List (Act (R.setting src))} {st : State (R.setting src)}
  {a : ArrivalAt (R.setting src)} {held : SValuation → Prop}

theorem _root_.Kernel.OnEdge.next (edge : OnEdge R src m prior s f (acts ++ later) st a held) :
    OnEdge R src m prior s f acts st a held := by
  obtain ⟨st0, a0, before, after, inputs, transfer, rest⟩ := edge
  exact ⟨st0, a0, before, later ++ after, inputs, by simpa only [List.append_assoc] using transfer, rest⟩

variable {W : EdgeSource (R.setting src)}

theorem EdgeSource.At.formed (edge : W.At acts st a held) (T : EdgeTyping R src f fn W) :
    st.WellFormed = true ∧ st.actsFormed acts = true := by
  obtain ⟨st0, _, before, after, _, transfer, rfl, origin, _⟩ := edge
  have all := T.formed transfer
  rw [FormsProof.actsFormed_append, FormsProof.actsFormed_append, Bool.and_eq_true, Bool.and_eq_true] at all
  exact ⟨wellFormed_iff.2 (applyAll_wf T.laws (wellFormed_iff.1 (T.formals origin).1) all.1.1), all.1.2⟩

theorem _root_.Kernel.OnEdge.formed (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (edge : OnEdge R src m prior s f acts st a held) : st.WellFormed = true ∧ st.actsFormed acts = true := by
  obtain ⟨st0, _, before, after, _, transfer, rfl, origin, _⟩ := edge
  have all := transfers_formed R src accepts reads _ st0 _ transfer
  rw [FormsProof.actsFormed_append, FormsProof.actsFormed_append, Bool.and_eq_true, Bool.and_eq_true] at all
  exact ⟨wellFormed_iff.2 (applyAll_wf laws (wellFormed_iff.1
    (origin.formals accepts reads laws).1) all.1.1), all.1.2⟩

/-- At any prefix of the edge, a name in scope gives an ordinary root
whose name does not designate a parameter's referent. -/
theorem EdgeSource.At.named (edge : W.At acts st a held) (T : EdgeTyping R src f fn W)
    {tree : Tree} {rd : ActReads (R.setting src)} {fuel : Nat} {q : SPos} {written : Tree → Tree}
    (listed : (tree, rd, fuel, q, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point) {x r : String}
    (scope : List.lookup x rd.names = some r) : st.formal? r = none ∧ referentBinding r = none := by
  have root := reading_root T.reads T.mem listed scope
  obtain ⟨st0, _, before, after, _, transfer, rfl, origin, _⟩ := edge
  have all := T.formed transfer
  rw [FormsProof.actsFormed_append, FormsProof.actsFormed_append, Bool.and_eq_true, Bool.and_eq_true] at all
  obtain ⟨well, initial⟩ := T.formals origin
  have known := applyAll_referents T.laws before well all.1.1 initial
  exact ⟨known.ordinary fun y => root.no_referent T.reads T.mem y, root.own T.reads T.mem⟩

theorem _root_.Kernel.OnEdge.named (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (found : (R.source src).fn? f.point.fn = some fn) (edge : OnEdge R src m prior s f acts st a held)
    {tree : Tree} {rd : ActReads (R.setting src)} {fuel : Nat} {q : SPos} {written : Tree → Tree}
    (listed : (tree, rd, fuel, q, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point) {x r : String}
    (scope : List.lookup x rd.names = some r) : st.formal? r = none ∧ referentBinding r = none :=
  edge.whole.named (wholeTyping accepts reads laws found) listed scope

/-- At each cut of the edge an ordinary range parameter's referent lists its elements. -/
theorem EdgeSource.At.runs_listed (edge : W.At acts st a held) (T : EdgeTyping R src f fn W) :
    FormsProof.RunsListed (R.setting src) st := by
  obtain ⟨_, _, before, after, _, transfer, rfl, _⟩ := edge
  exact T.listed transfer (List.append_assoc _ _ _)

/-- What the source says of a part move's held values at a state on an edge. -/
theorem held_at {σ : StateSetting} {source : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} (reads : StateReading source prm sp bound) (hf : fn ∈ source.fns)
    {rootTy : String → Option σ.Ty} {pageTy : σ.Ty → Option σ.Ty} (map : MapRead prm sp source fn rootTy pageTy)
    {pos : SPos} {phase : Nat} {st : State σ} (wf : WF st) (typed : Typed (Want prm sp source fn pos phase) st)
    {mv : PartMove} (mem : mv ∈ heldMoves prm source fn pos phase) : RootTypes.HeldAt prm sp source fn pos mv st := by
  obtain ⟨s0, hs⟩ : ∃ s0, stmtAt fn.body pos = some s0 := by
    cases h : stmtAt fn.body pos with
    | some s0 => exact ⟨s0, rfl⟩
    | none =>
      unfold heldMoves at mem
      rw [h] at mem
      cases mem
  have here : pos ∈ fnPositions fn := mem_bodyPositions hs
  have all := held_reads (body_derived reads hf) hs mem
  refine ⟨fun x hx => ⟨(all x hx).1, (all x hx).2.1⟩, fun x hx => Listed.typed_at here hs (all x hx).2.2.1, ?_⟩
  by_cases none_ : ∀ x ∈ mv.held, st.rootVer (binderName x.1 pos) = none
  · exact .inr none_
  · obtain ⟨x, some_⟩ := Classical.not_forall.1 none_
    obtain ⟨hx, some_⟩ := Classical.not_imp.1 some_
    obtain ⟨ver, hv⟩ := Option.ne_none_iff_exists'.1 some_
    obtain ⟨ty, ht⟩ := Writes.version_typed wf hv
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
    obtain ⟨m', hm', _, _, _, _, parts⟩ := (typed _ ty (rootTyOf_some hv ht)).slot
      ⟨i, pos, by rw [held_numbered reads hf mem i x hi]⟩
    cases held_one (slots_held hm') mem
    exact .inl (held_read reads hf map here mem parts)

/-- The reading gives each expression it types, evaluated on an edge after the acts `pre`,
a type, and the acts leave the expression's name a node of that type. -/
theorem EdgeSource.At.given_after {pre : List (Act (R.setting src))}
    (edge : W.At (pre ++ (acts ++ later)) st a held) (T : EdgeTyping R src f fn W)
    {tree : Tree} {rd : ActReads (R.setting src)} {fuel : Nat} {q : SPos} {written : Tree → Tree}
    (listed : (tree, rd, fuel, q, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point) {e : Tree}
    (typed : (q, written e) ∈ typedExprs fn) {fuel' : Nat} {name x : String}
    (gives : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel' name e =
      some (acts, x)) :
    ∃ t, rd.exprTy e = some t ∧
      ((st.applyAll pre).applyAll acts).tyOf (((st.applyAll pre).applyAll acts).canon x) = some t := by
  have formed := (edge.formed T).2
  rw [FormsProof.actsFormed_append, FormsProof.actsFormed_append, Bool.and_eq_true, Bool.and_eq_true] at formed
  obtain ⟨st0, _, before, after, _, transfer, rfl, _⟩ := edge
  obtain ⟨wf, wanted⟩ := T.typed (pre := before ++ pre) (post := acts ++ (later ++ after)) transfer
    (by simp only [List.append_assoc])
  rw [State.applyAll_append] at wf wanted
  obtain ⟨_, _, map⟩ := RootTypes.map_read T.reads T.mem
  exact row_typed T.reads T.laws T.mem map listed (fun _ mem => held_at T.reads T.mem map wf wanted mem)
    (roots_typed T.reads T.mem map.toMapGiven wf wanted) wf typed gives formed.2.1

theorem EdgeSource.At.given (edge : W.At acts st a held) (T : EdgeTyping R src f fn W)
    {tree : Tree} {rd : ActReads (R.setting src)} {fuel : Nat} {q : SPos} {written : Tree → Tree}
    (listed : (tree, rd, fuel, q, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point) {e : Tree}
    (typed : (q, written e) ∈ typedExprs fn) {fuel' : Nat} {name x : String}
    (gives : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel' name e =
      some (acts, x)) :
    ∃ t, rd.exprTy e = some t ∧ (st.applyAll acts).tyOf ((st.applyAll acts).canon x) = some t :=
  EdgeSource.At.given_after (pre := []) (later := []) (by rw [List.append_nil]; exact edge) T listed typed gives

theorem _root_.Kernel.OnEdge.given (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (found : (R.source src).fn? f.point.fn = some fn) (edge : OnEdge R src m prior s f acts st a held)
    {tree : Tree} {rd : ActReads (R.setting src)} {fuel : Nat} {q : SPos} {written : Tree → Tree}
    (listed : (tree, rd, fuel, q, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point) {e : Tree}
    (typed : (q, written e) ∈ typedExprs fn) {fuel' : Nat} {name x : String}
    (gives : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel' name e =
      some (acts, x)) :
    ∃ t, rd.exprTy e = some t ∧ (st.applyAll acts).tyOf ((st.applyAll acts).canon x) = some t :=
  edge.whole.given (wholeTyping accepts reads laws found) listed typed gives

/-- So its name has a node of the type the reading gives it, where it gives one. -/
theorem EdgeSource.At.typed (edge : W.At acts st a held) (T : EdgeTyping R src f fn W)
    {tree : Tree} {rd : ActReads (R.setting src)} {fuel : Nat} {q : SPos} {written : Tree → Tree}
    (listed : (tree, rd, fuel, q, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point) {e : Tree}
    (typed : (q, written e) ∈ typedExprs fn) {fuel' : Nat} {name x : String}
    (gives : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel' name e =
      some (acts, x)) : TypedAfter rd st acts e x := by
  obtain ⟨t, is, node⟩ := edge.given T listed typed gives
  intro t' is'
  cases is.symm.trans is'
  exact node

theorem _root_.Kernel.OnEdge.typed (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (found : (R.source src).fn? f.point.fn = some fn) (edge : OnEdge R src m prior s f acts st a held)
    {tree : Tree} {rd : ActReads (R.setting src)} {fuel : Nat} {q : SPos} {written : Tree → Tree}
    (listed : (tree, rd, fuel, q, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point) {e : Tree}
    (typed : (q, written e) ∈ typedExprs fn) {fuel' : Nat} {name x : String}
    (gives : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel' name e =
      some (acts, x)) : TypedAfter rd st acts e x :=
  edge.whole.typed (wholeTyping accepts reads laws found) listed typed gives

end DescribeProof
end Kernel

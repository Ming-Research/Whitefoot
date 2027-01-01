module

public import Whitefoot.DescribeProof.Expressions.RunOperands
public import Whitefoot.DescribeProof.Expressions.OwnNames
public import Whitefoot.DescribeProof.Expressions.ElementsKnown
public import Whitefoot.DescribeProof.Expressions.PlacesJoined
public import Whitefoot.DescribeProof.HeldReferences.Access

/-! # The parent of a subrange after both endpoints (#2272)

A name already read retains its value even when another operand
consumes a binding. Its holder's validity at the last act is a
separate obligation.
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend

variable {σ : StateSetting} {rb : RunBase} {es ks : List Place} {ref lo hi name : String}

structure ParentAt (st : State σ) (a : ArrivalAt σ) (out : SValuation → Prop)
    (ref : String) (rb : RunBase) (es ks : List Place) : Prop where
  starts : st.startsInRun (.through ref) = true
  content : ∀ v, out v → CoversUnder σ st a v →
    contentIn (evalAll σ v st) (st.canon ref) = some (.range rb es ks)

theorem ParentAt.named {st : State σ} {a : ArrivalAt σ} {out : SValuation → Prop}
    (parent : ParentAt st a out ref rb es ks) {rd : ActReads σ} {run : RunBorrow}
    {ty : σ.Ty} {made : RunSource} {form : List (Act σ)}
    (forms : RunForm rd name run made lo hi ty form)
    (from_ : made.parent = some ref) (empty : made.below = []) :
    NamedOf st form lo hi a out (.range rb es ks) := by
  have last : ∃ act, form = [act] ∧ act.interval? = some (lo, hi, some ref) := by
    cases forms with
    | known => exact ⟨_, rfl, by rw [Act.interval?, from_]⟩
    | part _ _ same _ => cases Option.some.inj (same.symm.trans from_); exact ⟨_, rfl, rfl⟩
    | below _ _ _ _ ne _ => exact (ne empty).elim
  obtain ⟨act, rfl, interval⟩ := last
  refine ⟨[], act, some ref, a, out, rfl, interval, Formed.rootless_nil, .nil _ _ _, ?_⟩
  intro b ps keys eq
  cases eq
  exact ⟨ref, rfl, parent.starts, parent.content⟩

private theorem projected_parent {st : State σ} {rd : ActReads σ} {run : RunBorrow}
    {form : List (Act σ)} {ty : σ.Ty} {made : RunSource} {root : String}
    (forms : RunForm rd name run made lo hi ty form) (formed : st.actsFormed form = true)
    (starts : st.startsInRun (.root root) = true) (place : made.place = some (root, [])) :
    made.parent ≠ none := by
  intro missing
  change (st.projectionOf root).any (fun x => (st.targetsOf st.nodes.length x).any (·.capture.isRun)) = true at starts
  cases projection : st.projectionOf root with
  | none => rw [projection] at starts; cases starts
  | some x =>
    obtain ⟨d, formal, _, _⟩ := projection_formal projection
    cases forms with
    | known r path eq =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (eq.symm.trans place))
      simp [State.actsFormed, Act.formedIn, missing, formal, projection] at formed
    | part _ eq _ _ | below _ _ eq _ _ _ => rw [eq] at place; cases place

/-- Both a known root and a slice use the actual name read for the
parent. The empty path rules out an intervening projection. -/
theorem parent_source {rd : ActReads σ} {run : RunBorrow}
    {fuel : Nat} {e : Tree} {bs ls us form : List (Act σ)}
    {at1 : PlaceAt} {ty : σ.Ty} {made : RunSource}
    (parts : RunActsOf rd name fuel run e bs at1 ls lo us hi ty made form)
    (through : at1.through = some ref) (path : at1.path = [])
    {st : State σ} (formed : st.actsFormed form = true)
    (roots : ∀ root, at1.root = some root → st.startsInRun (.root root) = true)
    (fixed : at1.root = none → ∀ rp, at1.referent = some rp →
      rp.path.contains (.index "*") = false → rp.run = true) :
    made.parent = some ref ∧ made.below = [] := by
  obtain ⟨_, _, _, _, _, _, _, ways⟩ := source_cases parts.source
  rcases ways with ⟨_, _, empty, ⟨x, same, from_⟩, _⟩ | ⟨_, other⟩
  · exact ⟨from_.trans (same.symm.trans through), empty⟩
  rcases other with ⟨root, atRoot, place, none_⟩ | ⟨absent, _, rp, eq, known, plain, _⟩ |
    ⟨_, _, below, x, same, from_⟩
  · rw [path] at place
    exact (projected_parent parts.forms formed (roots root atRoot) place none_).elim
  · rw [fixed absent rp eq known] at plain
    cases plain
  · exact ⟨from_.trans (same.symm.trans through), below.trans path⟩

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
  {Q : Type} {E : Prop} {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn}
  {rd : ActReads (R.setting src)} {q : SPos} {written : Tree → Tree}

/-- The base's own cut and the two blocks of endpoint operands.
Their identification does not depend on the value of the parent. -/
theorem RunActsOf.parent_cut (given : OperandPremises env start received m prior s f K fn rd q written)
    {fuel : Nat} {run : RunBorrow} {e : Tree} {bs ls us form later : List (Act (R.setting src))}
    {at1 : PlaceAt} {ty : (R.setting src).Ty} {made : RunSource}
    (parts : RunActsOf rd name fuel run e bs at1 ls lo us hi ty made form)
    (is : e.prod = "expr") (borrowed : borrowedRun e = some run)
    (mem : (q, written e) ∈ typedExprs fn) (origin : RowOrigin R src f fn rd q written e)
    {st : State (R.setting src)} {b c0 : ArrivalAt (R.setting src)} {held out0 : SValuation → Prop}
    (edge : Kernel.OnEdge R src m prior s f (bs ++ ((ls ++ us) ++ (form ++ later))) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    (base : ActsTaken (R.setting src) st bs b c0 held out0)
    {x : String} (through : at1.through = some x) :
    MadeCut R src m prior s f fn rd q written run.base at1 x [] ((ls ++ us) ++ (form ++ later))
      (st.applyAll bs) c0 out0 ∧ EmptiesAll rd.names (ls ++ us) := by
  obtain ⟨place, walked⟩ := base_walked given is borrowed mem origin
  have cut : MadeCut R src m prior s f fn rd q written run.base at1 x [] ((ls ++ us) ++ (form ++ later))
      (st.applyAll bs) c0 out0 :=
    ⟨place, walked, through, name, fuel, bs, st, b, held, by simpa using parts.base,
      (place_made parts.base).2 x through, edge, placed, base, rfl⟩
  have empties : EmptiesAll rd.names (ls ++ us) := by
    intro act inside
    rcases List.mem_append.1 inside with left | right
    · exact (operands_empty rd fuel).atom _ _ _ parts.lower act left
    · exact (operands_empty rd fuel).atom _ _ _ parts.upper act right
  exact ⟨cut, empties⟩

theorem parent_through {rd : ActReads σ} {run : RunBorrow} {at1 : PlaceAt} {ty : σ.Ty} {made : RunSource}
    (source : runSource rd run at1 ty = some made) (parent : made.parent = some ref) :
    at1.through = some ref := by
  obtain ⟨_, _, _, _, _, _, _, ways⟩ := source_cases source
  rcases ways with ⟨_, _, _, ⟨x, atX, same⟩, _⟩ | ⟨_, other⟩
  · exact atX.trans (same.symm.trans parent)
  rcases other with ⟨_, _, _, none_⟩ | ⟨_, none_, _⟩ | ⟨_, _, _, x, atX, same⟩
  · cases none_.symm.trans parent
  · cases none_.symm.trans parent
  · exact atX.trans (same.symm.trans parent)

/-- A slice without an intervening refPart divides exactly the
reference produced by the base. No assumption about the parent's
contents before the endpoints is required. -/
theorem SliceRuns.of_parts (given : OperandPremises env start received m prior s f K fn rd q written)
    (targets : RunTargets R src m prior s f fn rd q written)
    {fuel : Nat} {run : RunBorrow} {e : Tree} {bs ls us form later : List (Act (R.setting src))}
    {at1 : PlaceAt} {ty : (R.setting src).Ty} {made : RunSource}
    (parts : RunActsOf rd name fuel run e bs at1 ls lo us hi ty made form)
    (is : e.prod = "expr") (borrowed : borrowedRun e = some run)
    (mem : (q, written e) ∈ typedExprs fn) (origin : RowOrigin R src f fn rd q written e)
    {st : State (R.setting src)} {b c0 c : ArrivalAt (R.setting src)} {held out0 out : SValuation → Prop}
    (edge : Kernel.OnEdge R src m prior s f (bs ++ ((ls ++ us) ++ (form ++ later))) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    (base : ActsTaken (R.setting src) st bs b c0 held out0)
    (ends : ActsTaken (R.setting src) (st.applyAll bs) (ls ++ us) c0 c out0 out)
    (parent : made.parent = some ref)
    (slice : form = [.slice name (name ++ " length") ref made.mode lo hi ty (.sub (.name hi) (.name lo))]) :
    ActsMake bs ref ∧ SliceRuns ((st.applyAll bs).applyAll (ls ++ us)) c out ref := by
  have through := parent_through parts.source parent
  obtain ⟨cut, empties⟩ := parts.parent_cut given is borrowed mem origin edge placed base through
  subst form
  exact ⟨(place_made parts.base).2 ref through, targets.after_operands given cut ends empties⟩

/-- Once the producer has given its name, freshness prevents any
suffix of this transfer from giving it again. -/
private theorem producer_prefix {S : State σ} {init tail : List (Act σ)} {act : Act σ}
    (laws : StateLaws σ) (wf : S.WellFormed = true)
    (formed : S.actsFormed ((init ++ [act]) ++ tail) = true)
    (main : mainName act = some name) :
    evaluating [name] ((init ++ [act]) ++ tail) = init ++ [act] := by
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  have made : ActsMake (init ++ [act]) name := ⟨act, List.mem_append_right _ List.mem_cons_self, main⟩
  apply evaluating_append
  · exact List.any_eq_true.2 ⟨name, List.mem_cons_self, main_gives main⟩
  intro b mem x hx
  obtain rfl := List.mem_singleton.mp hx
  exact not_given laws (acts_wellFormed laws wf formed.1) formed.2 (made.known laws wf formed.1) b mem

theorem align_producer {S : State σ} {init after : List (Act σ)} {act : Act σ}
    (laws : StateLaws σ) (wf : S.WellFormed = true)
    (formed : S.actsFormed ((init ++ [act]) ++ after) = true)
    (main : mainName act = some ref) (pre : List (Act σ)) (last : Act σ) (tail : List (Act σ))
    (eq : (init ++ [act]) ++ after = (pre ++ [last]) ++ tail) (gives : mainName last = some ref) :
    init = pre ∧ act = last := by
  have left := producer_prefix laws wf formed main
  rw [eq] at left formed
  have right := producer_prefix laws wf formed gives
  obtain ⟨first, final⟩ := List.append_inj' (left.symm.trans right) rfl
  exact ⟨first, (List.cons.inj final).1⟩

/-- A range in a place starts at the first range step. Its base
therefore reaches a reference only by reading a binding. -/
theorem first_range_read {rd : ActReads σ} {fuel : Nat} {run : RunBorrow} {pr : String}
    {x : Tok} {above : List Tree} {step : Tree} {acts : List (Act σ)} {at1 : PlaceAt}
    (plain : ∀ k ∈ above, hasNode k.kids "range_tail" = false)
    (borrowed : runBorrow? (.node pr ((.node "pbase" [.leaf x] :: above) ++ [step])) = some run)
    (base : placeActs rd name fuel run.base = some (acts, at1)) (through : at1.through = some ref) :
    ∃ y r rest, List.lookup y rd.names = some r ∧ acts = .read ref r [] :: rest := by
  cases fuel with
  | zero => unfold placeActs at base; cases base
  | succ fuel =>
    obtain ⟨y, r, steps, kids, scope, ways⟩ := place_cases base
    rcases ways with ⟨_, _, _, none_, _⟩ | ⟨_, _, _, tail, _, _, _, eq, _, goes, _⟩ |
      ⟨front, s, rest, _, _, _, _, split_, _, range, _⟩
    · cases through.symm.trans none_
    · rw [Option.some.inj (goes.symm.trans through)] at eq
      exact ⟨_, _, _, scope, eq⟩
    rw [(run_borrow_parts borrowed).2.2.1, Tree.kids, Tree.kids, List.dropLast_concat] at kids
    have same := (List.cons.inj kids).2
    rw [same, split_] at plain
    cases (plain s (by simp)).symm.trans range

/-- Align the forming act with the run of the place. The parent's
name comes from the base, strictly before both endpoints. -/
theorem interval_parent_made {S : State σ} {rd : ActReads σ} {p : Tree} {at_ : PlaceAt}
    {fuel : Nat} {init after : List (Act σ)} {act : Act σ} {parent : String}
    (laws : StateLaws σ) (wf : S.WellFormed = true)
    (formed : S.actsFormed ((init ++ [act]) ++ after) = true)
    (found : placeActs rd name fuel p = some ((init ++ [act]) ++ after, at_))
    (through : at_.through = some ref) (main : mainName act = some ref)
    {len root : String} {path : SPath} {tr : σ.Ty} {mode : RangeMode} {e : Term}
    (interval : act = .formRange ref len root path tr (.interval mode lo hi (some parent)) e) :
    ∃ y r rest, List.lookup y rd.names = some r ∧ init = .read parent r [] :: rest := by
  subst act
  have align := align_producer laws wf formed main
  cases fuel with
  | zero => unfold placeActs at found; cases found
  | succ fuel =>
    obtain ⟨_, r, _, _, _, ways⟩ := place_cases found
    rcases ways with ⟨_, _, _, none_, _⟩ | ⟨_, _, _, tail, _, _, _, eq, _, goes, _⟩ |
      ⟨_, _, _, _, _, made, tail, _, plain, _, borrowed, ran, _, eq, _, goes, _⟩
    · cases through.symm.trans none_
    · cases (align [] (.read (name ++ " reference") r []) tail eq (goes.symm.trans through)).2
    have named : name ++ " run" = ref := Option.some.inj (goes.symm.trans through)
    rw [named] at ran
    cases fuel with
    | zero => unfold runActs at ran; cases ran
    | succ fuel =>
      obtain ⟨bs, at1, ls, lower, us, upper, ty, form, parts, rfl⟩ := run_cases ran
      have forms := parts.forms
      cases forms with
      | known =>
        obtain ⟨first, final⟩ := align (bs ++ ls ++ us) _ tail eq rfl
        have same : some parent = made.parent :=
          congrArg (fun a : Act σ => a.interval?.bind (fun t => t.2.2)) final
        obtain ⟨y, root', rest, scope, read⟩ :=
          first_range_read plain borrowed parts.base (parent_through parts.source same.symm)
        rw [first, read]
        exact ⟨y, root', rest ++ ls ++ us, scope, rfl⟩
      | part => cases (align (bs ++ ls ++ us) _ tail eq rfl).2
      | below =>
        have regroup : ∀ (ys : List (Act σ)) u v,
            ys ++ [u, v] = (ys ++ [u]) ++ [v] := fun ys u v => (List.append_assoc ys [u] [v]).symm
        rw [regroup (bs ++ ls ++ us)] at eq
        cases (align _ _ tail eq rfl).2

/-- A projected base is reserved in the machine, and its last character
excludes the alternative placement for an opened state. -/
theorem projected_binding (name : String) :
    ("%" ++ name ++ " base").startsWith "%" = true ∧ referentBinding ("%" ++ name ++ " base") = none := by
  constructor
  · rw [String.startsWith_string_iff, String.append_assoc, String.toList_append]
    exact ⟨_, rfl⟩
  · unfold referentBinding
    rw [String.toList_append, List.reverse_append,
      show " base".toList.reverse = ['e', 's', 'a', 'b', ' '] by decide] <;> rfl

/-- Distinct operand names, including those of a nested endpoint and
its enclosing slice, cannot acquire the same projection name. -/
theorem projected_binding_inj {x y : String} (eq : "%" ++ x ++ " base" = "%" ++ y ++ " base") :
    x = y := by
  have same := congrArg String.toList eq
  rw [String.toList_append, String.toList_append (s := "%" ++ y)] at same
  exact (String.append_right_inj "%").mp (String.toList_injective (List.append_cancel_right same))

/-- A freshly projected value cannot already be held. The projection
does not bind a root, and every value mentioned by an old version was
already present before the fresh name was added. -/
theorem projected_unheld {S : State σ} {path : SPath} {ty : σ.Ty}
    (wf : S.WellFormed = true) (formed : (Act.refPart name ref path ty).formedIn S = true) :
    (S.perform (.refPart name ref path ty)).holdersOf name = [] := by
  have source := (KnownReferents.FixedSource.part formed).1
  have fresh : S.has name = false := by
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact (fresh_name formed.1.1.1.1.1).new
  apply Classical.byContradiction
  intro held
  obtain ⟨⟨r, ver⟩, mem⟩ := List.exists_mem_of_ne_nil _ held
  obtain ⟨root, kinds⟩ := HeldReferences.holder_kind mem
  rw [source.canon] at kinds
  rcases kinds with ⟨n, node, kind⟩ | ⟨n, node, kind⟩
  · rw [source.node] at node
    cases node
    cases kind
  · simp only [State.perform, State.refPart, addValue_roots] at root
    have ne : ver ≠ name := by
      intro same
      have old : S.has ver = true := has_of_isVer (wf_rootVer wf (r, ver) root)
      rw [same, fresh] at old
      cases old
    simp only [State.perform, State.refPart, addValue_node?_ne _ _ _ _ ne] at node
    have read : name ∈ n.reads := by
      rcases kind with value | ⟨old, write⟩
      · unfold SNode.reads
        rw [value]
        exact List.mem_cons_self
      · unfold SNode.reads
        rw [write]
        exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
    have old := (wellFormed_iff.1 wf).reads (node?_mem node).1 name read
    rw [fresh] at old
    cases old

/-- No old version can name the new projection, including a version
that no longer occurs in the root table. Such a node would have read
the fresh name before its definition. -/
theorem projected_temporary {S : State σ} {path : SPath} {ty : σ.Ty}
    (wf : S.WellFormed = true) (formed : (Act.refPart name ref path ty).formedIn S = true) :
    let T := S.perform (.refPart name ref path ty)
    T.temporaryReference (T.canon name) = true := by
  intro T
  have source := (KnownReferents.FixedSource.part formed).1
  have fresh : S.has name = false := by
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact (fresh_name formed.1.1.1.1.1).new
  unfold State.temporaryReference
  rw [source.canon, source.node, Bool.and_eq_true]
  refine ⟨rfl, List.all_eq_true.2 ?_⟩
  intro n mem
  simp only [T, State.perform, State.refPart, addValue_nodes, State.addNode, fresh,
    Bool.false_eq_true, ↓reduceIte, List.mem_cons] at mem
  rcases mem with rfl | old
  · rfl
  have missing : name ∉ n.reads := by
    intro read
    have present := (wellFormed_iff.mp wf).reads old name read
    rw [fresh] at present
    cases present
  split <;> first
    | rfl
    | rename_i kind
      apply bne_iff_ne.2
      intro eq
      exact missing (by simp [SNode.reads, kind, eq])

/-- Align the cut with the range step of the place, even if later
subscripts of the place evaluate other slices. Split the taken prefix
at the base and both endpoints, before asking for the run target. -/
theorem GivenCut.slice_operands (given : OperandPremises env start received m prior s f K fn rd q written)
    (targets : RunTargets R src m prior s f fn rd q written)
    {p : Tree} {at_ : PlaceAt} {fuel : Nat} {init left more after later : List (Act (R.setting src))}
    {act : Act (R.setting src)} {S T : State (R.setting src)} {b a c : ArrivalAt (R.setting src)}
    {held inputs out : SValuation → Prop}
    (cut : GivenCut R src m prior s f fn rd q written p at_ ref after later T c out)
    (found : placeActs rd name fuel p = some ((init ++ [act]) ++ left, at_))
    (main : mainName act = some ref)
    (edge : Kernel.OnEdge R src m prior s f ((init ++ [act]) ++ (left ++ more)) S b held)
    (placed : NamesPlaced rd.names f.readAct S b held)
    (taken : ActsTaken (R.setting src) S init b a held inputs) :
    ∀ result len parent mode lower upper ty extent,
      act = .slice result len parent mode lower upper ty extent →
      (FirstRead S init parent ∨ ∃ pre source path partTy,
        init = pre ++ [.refPart parent source path partTy] ∧ path ≠ [] ∧ FirstRead S pre source) ∧
      SliceRuns (S.applyAll init) a inputs parent := by
  intro result len parent mode lower upper ty extent isSlice
  subst act
  have same : result = ref := Option.some.inj main
  subst result
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨wf, formed⟩ := edge.formed prem.accepts prem.reads prem.laws
  rw [← List.append_assoc, FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  have align := align_producer prem.laws wf formed.1 main
  cases fuel with
  | zero => unfold placeActs at found; cases found
  | succ fuel =>
    obtain ⟨x, r, steps, kids, _, ways⟩ := place_cases found
    have through := cut.cut.through
    rcases ways with ⟨_, _, _, none_, _⟩ | ⟨_, _, _, tail, _, _, _, eq, _, goes, _⟩ |
      ⟨above, step, rest, run, acts, made, tail, split_, plain, range, borrowed, ran, _, eq, _, goes, _⟩
    · cases through.symm.trans none_
    · have bad := (align [] (.read (name ++ " reference") r []) tail eq (goes.symm.trans through)).2
      cases bad
    have named : name ++ " run" = ref := Option.some.inj (goes.symm.trans through)
    rw [named] at ran
    have mem := (walkedOn_steps given cut.cut.is cut.cut.walked kids).2 above step rest split_ plain range
    have origin := origin_range cut.cut.walked.2 cut.cut.is (by rw [kids, split_])
      (x := x) (above := above) (step := step) (rest := rest)
    cases fuel with
    | zero => unfold runActs at ran; cases ran
    | succ fuel =>
      obtain ⟨bs, at1, ls, lo', us, hi', tr, form, parts, rfl⟩ := run_cases ran
      have forms := parts.forms
      cases forms with
      | known root path place =>
        have bad := (align (bs ++ ls ++ us) _ tail eq rfl).2
        cases bad
      | below par baseTy _ parentEq nonempty _ =>
        have regroup : ∀ (ys : List (Act (R.setting src))) u v,
            ys ++ [u, v] = (ys ++ [u]) ++ [v] := fun ys u v => (List.append_assoc ys [u] [v]).symm
        rw [regroup (bs ++ ls ++ us)] at eq
        obtain ⟨first, final⟩ := align _ _ tail eq rfl
        cases final
        subst init
        obtain ⟨_, _, tail', binding, read⟩ :=
          first_range_read plain borrowed parts.base (parent_through parts.source parentEq)
        obtain ⟨_, _, listed⟩ := given.reads
        have own := (edge.named prem.accepts prem.reads prem.laws given.fn_ listed binding).1
        refine ⟨.inr ⟨_, _, _, _, rfl, nonempty, _, tail' ++ ls ++ us, own, ?_⟩, ?_⟩
        · rw [read] <;> rfl
        rw [State.applyAll_append]
        obtain ⟨pre, _⟩ := RootTypes.formed_append (RootTypes.formed_append formed.1).1
        obtain ⟨before, part⟩ := RootTypes.formed_append pre
        intro v _ _ rb es ks value
        exact False.elim (RunOrigins.part_not_range prem.laws (acts_wellFormed prem.laws wf before)
          (RootTypes.formed_cons part).1 value)
      | part par _ source _ =>
        obtain ⟨first, final⟩ := align (bs ++ ls ++ us) _ tail eq rfl
        cases final
        subst init
        rw [List.append_assoc bs ls us] at taken ⊢
        obtain ⟨c0, out0, base, ends⟩ := taken_split bs taken
        rw [State.applyAll_append]
        obtain ⟨_, _, tail', binding, read⟩ :=
          first_range_read plain borrowed parts.base (parent_through parts.source source)
        obtain ⟨_, _, listed⟩ := given.reads
        have own := (edge.named prem.accepts prem.reads prem.laws given.fn_ listed binding).1
        suffices h : ActsMake bs parent ∧ SliceRuns ((S.applyAll bs).applyAll (ls ++ us)) a inputs parent from
          ⟨.inl ⟨_, tail' ++ (ls ++ us), own, by rw [read] <;> rfl⟩, h.2⟩
        refine SliceRuns.of_parts given targets parts rfl borrowed mem origin
          (later := left ++ more) ?_ placed base ends source rfl
        simpa only [List.append_assoc] using edge

/-- Recover the same parent, including its base and keys, for every
covered valuation at the endpoint cut. Only the run-target clause of
the holder evidence is used at the earlier cut. -/
theorem parent_at_ends (given : OperandPremises env start received m prior s f K fn rd q written)
    (targets : RunTargets R src m prior s f fn rd q written)
    {fuel : Nat} {run : RunBorrow} {e : Tree} {bs ls us form later : List (Act (R.setting src))}
    {at1 : PlaceAt} {ty : (R.setting src).Ty} {made : RunSource}
    (parts : RunActsOf rd name fuel run e bs at1 ls lo us hi ty made form)
    (is : e.prod = "expr") (borrowed : borrowedRun e = some run)
    (mem : (q, written e) ∈ typedExprs fn) (origin : RowOrigin R src f fn rd q written e)
    {st : State (R.setting src)} {b c0 c : ArrivalAt (R.setting src)} {held out0 out : SValuation → Prop}
    (edge : Kernel.OnEdge R src m prior s f (bs ++ ((ls ++ us) ++ (form ++ later))) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    (base : ActsTaken (R.setting src) st bs b c0 held out0) {above : List Tree}
    (says : ∀ v, out0 v → CoversUnder (R.setting src) (st.applyAll bs) c0 v →
      BaseSays (R.params src) (R.source src) f.readAct at1 above (st.applyAll bs) c0 v (.range rb es ks))
    (ends : ActsTaken (R.setting src) (st.applyAll bs) (ls ++ us) c0 c out0 out)
    (fixed : ∀ {x}, MadeCut R src m prior s f fn rd q written run.base at1 x [] ((ls ++ us) ++ (form ++ later))
      (st.applyAll bs) c0 out0 → at1.root = none → ∀ rp, at1.referent = some rp →
      rp.path.contains (.index "*") = false → ∀ u, out0 u →
      CoversUnder (R.setting src) (st.applyAll bs) c0 u →
      contentIn (evalAll (R.setting src) u (st.applyAll bs)) ((st.applyAll bs).canon x) = some (.range rb es ks) →
      rp.run = true)
    (input : ∃ v, out v ∧ CoversUnder (R.setting src) ((st.applyAll bs).applyAll (ls ++ us)) c v) :
    ∃ x, at1.through = some x ∧ at1.path = [] ∧ made.parent = some x ∧ made.below = [] ∧
      ParentAt ((st.applyAll bs).applyAll (ls ++ us)) c out x rb es ks := by
  obtain ⟨v, holds, cover⟩ := input
  obtain ⟨u, hu, cu⟩ := (acts_back ends ⟨v, holds, cover⟩).1
  obtain ⟨x, _, through, path, _⟩ := (says u hu cu).resolve_right (by
    rintro ⟨kp, bad, _⟩
    cases bad)
  obtain ⟨cut, empties⟩ := parts.parent_cut given is borrowed mem origin edge placed base through
  have quiet := (Formed.walks_rootless rd fuel).place _ _ _ parts.base
  have atEnd := (placed.after base quiet).after ends (fun act ha => (empties act ha).1)
  let T := (st.applyAll bs).applyAll (ls ++ us)
  have both : ∀ w, out w → CoversUnder (R.setting src) T c w →
      made.parent = some x ∧ made.below = [] ∧ T.startsInRun (.through x) = true ∧
      contentIn (evalAll (R.setting src) w T) (T.canon x) = some (.range rb es ks) := by
    intro w hw cw
    obtain ⟨_, _, formed, _, _, before, ok, cov, _, after⟩ :=
      operands_after given (onEdge_after edge base) ends empties atEnd hw cw
    obtain ⟨y, _, same, _, value⟩ := (says before ok cov).resolve_right (by
      rintro ⟨kp, bad, _⟩
      cases bad)
    have eq : y = x := Option.some.inj (same.symm.trans through)
    subst y
    obtain ⟨n, node, called⟩ := node_of_content value
    have has_ : (st.applyAll bs).has ((st.applyAll bs).canon x) = true := by
      rw [← called]
      exact has_of_mem node
    have known := known_of_content value
    rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
    obtain ⟨from_, empty⟩ := parent_source parts through path formed.1 (fun root atRoot =>
      (after.carried.starts (base := .root root) (fun _ impossible => by cases impossible)
        (known_run given cut atRoot before ok cov rb es ks value).1
        (known_run given cut atRoot before ok cov rb es ks value).2).1)
      (fun absent rp h wild => fixed cut absent rp h wild before ok cov value)
    have atEndValue : contentIn (evalAll (R.setting src) w T) (T.canon x) = some (.range rb es ks) := by
      rw [after.carried.names x known, after.carried.content has_]
      exact value
    refine ⟨from_, empty, ?_, atEndValue⟩
    show (T.targetsOf T.nodes.length x).any (·.capture.isRun) = true
    exact List.any_eq_true.2 (targets.carried cut ok cov after.carried known has_ atEndValue)
  obtain ⟨from_, empty, starts, _⟩ := both v holds cover
  exact ⟨x, through, path, from_, empty, starts, fun w hw cw => (both w hw cw).2.2.2⟩

/-- A completed subrange needs no storage upper-bound argument. Its
machine step already checks the parent extent. The known-root case
also needs the exact base, even when no element is selected. -/
theorem ParentAt.formed (reads : R.Reads src) (laws : StateLaws (R.setting src))
    {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {out : SValuation → Prop}
    (parent : ParentAt st a out ref rb es ks)
    {run : RunBorrow} {made : RunSource} {form : List (Act (R.setting src))}
    {ty target el whole tl tu : (R.setting src).Ty} {tc : TypeCells (R.setting src).Ty}
    {mode : RangeMode} {z u : Int} {sub : Option Subscript} {result : Held}
    (forms : RunForm rd name run made lo hi ty form)
    (from_ : made.parent = some ref) (empty : made.below = [])
    (well : st.WellFormed = true) (formed : st.actsFormed form = true)
    (cells : (R.setting src).rangeCells = some tc)
    (refers : (R.setting src).referent ty = some target)
    (elements : (R.setting src).element target = some el)
    (ordinary : (R.setting src).entryElement target = none)
    (stored : rb.keyed = false)
    (captured : captureTyped (R.setting src) whole (some mode) a.store rb (.range rb es ks) = true)
    (of_ : (R.setting src).element whole = some el)
    (ends : RunEnds st a out lo hi z u tl tu) (input : ∃ v, out v ∧ CoversUnder (R.setting src) st a v)
    (order : z.toNat ≤ u.toNat) (step : RunMade sub a.store z u (.range rb es ks) result)
    (direct : ∀ root path, made.place = some (root, path) →
      ∃ base p source, st.versionType root path = some base ∧ (R.setting src).element base = some el ∧
        a.place root = some p ∧ rootSource st a root = some source ∧
        ∀ v, out v → CoversUnder (R.setting src) st a v →
          PathCounted (R.setting src) st v path ∧
          validReferenceSource st a (evalAll (R.setting src) v st) (st.canon ref) true = true ∧
          ∀ ver, st.rootVer root = some ver →
            runBase (R.setting src) st v a ver p source (path.canonical st.canon) = some rb.toPlace)
    (indirect : made.place = none → ∀ v, out v → CoversUnder (R.setting src) st a v →
      referenceValid st a v ref = true ∧
      ∃ t, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll (R.setting src) v st)) = [t]) :
    NamedOf st form lo hi a out (.range rb es ks) ∧ RunFormed st form name result a out := by
  refine ⟨parent.named forms from_ empty, ?_⟩
  obtain ⟨least, ordered, counted⟩ := ends.count reads laws input order step
  have words : ∀ v, out v → CoversUnder (R.setting src) st a v → EndsHold st v lo hi z u :=
    fun v hv cv => ⟨(ends.values v hv cv).1.1, (ends.values v hv cv).2.1⟩
  have finish : ∀ act, form = [act] → RunNamed st act name result a out →
      RunFormed st form name result a out :=
    fun act eq named => forms.finish (pre := []) (last := act) eq (.nil _ _ _) named
  cases forms with
  | known root path place =>
    obtain ⟨base, p, source, type, element, at_, src_, each⟩ := direct root path place
    rw [from_] at formed finish ⊢
    refine finish _ rfl ?_
    exact root_part laws well cells (Bool.and_eq_true_iff.1 formed).1 refers elements ordinary
      type element at_ src_ stored captured of_ least ordered step counted
      (fun v hv cv => (each v hv cv).1)
      (fun v hv cv => ⟨words v hv cv, parent.content v hv cv, (each v hv cv).2⟩)
  | part x place same _ =>
    have eq : x = ref := Option.some.inj (same.symm.trans from_)
    subst x
    refine finish _ rfl ?_
    exact slice_part laws well cells (Bool.and_eq_true_iff.1 formed).1 refers elements ordinary
      stored captured of_ least ordered step counted
      (fun v hv cv => ⟨words v hv cv, parent.content v hv cv, indirect place v hv cv⟩)
  | below _ _ _ _ ne _ => exact (ne empty).elim

end Kernel.DescribeProof

module

public import Whitefoot.DescribeProof.Expressions.PlaceRows
public import Whitefoot.DescribeProof.Expressions.PlaceOffsets
public import Whitefoot.DescribeProof.Expressions.Atoms

/-!
# The walk of a place, of a run's base and what they leave (part L8, #2200)

`Reached` describes the place a walk finds by what its acts name: the binding it starts
at, or the reference it goes through, and the steps from there. The description still
holds after the acts of later operands (`ReadOn`), so it can be used where a run is formed
or where the place is. `base_taken` walks what a run is taken of (`BaseSays`): a reference
that its last step reads, or a place.

What the source types gives each offset of a place and the run a place's range step forms
(`walked_steps`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs RootTypes

/-! ## What the reading types of a place -/

/-- The reading types the borrow of the run a typed place goes on from. -/
theorem place_run_typed {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} {f : SourceFn} {q : SPos} {m : PartMove} (reads : StateReading src prm sp bound)
    (hf : f ∈ src.fns) (atoms : HeldAtoms m.held) {p : Tree} {x : Tok} {above : List Tree} {s : Tree} {rest : List Tree}
    (kids : p.kids = .node "pbase" [.leaf x] :: (above ++ s :: rest))
    (range : hasNode s.kids "range_tail" = true)
    (mem : (q, m.written (placeExpr p)) ∈ typedExprs f) :
    (q, m.written (borrowOf (.node p.prod ((.node "pbase" [.leaf x] :: above) ++ [s])))) ∈ typedExprs f := by
  have source : m.written (placeExpr p) = placeExpr (m.written p) := by
    show m.written (atomExpr (.node "atom" [p])) = _
    rw [written_expr, written_single p fun t e => by
      rw [e] at kids
      have none_ : [] = above ++ s :: rest := (List.cons.inj kids).2
      cases above <;> cases none_] <;> rfl
  rw [source] at mem
  have fit : Each Fit (m.written p) :=
    ((typed_fit reads hf _ mem).kid (k := .node "atom" [m.written p]) List.mem_cons_self).kid List.mem_cons_self
  obtain ⟨whole, is, shape, _⟩ := place_shape atoms fit kids
  obtain ⟨s0, fit0, le, he, all⟩ := typed_root reads hf _ mem
  have kids' : (m.written p).kids =
      .node "pbase" [.leaf x] :: (above.map m.written ++ m.written s :: rest.map m.written) := by
    rw [shape, List.map_append] <;> rfl
  have within := run_at_step (p := m.written p)
    (front := .node "pbase" [.leaf x] :: above.map m.written) (step := m.written s)
    (rest := rest.map m.written) kids' (by
      rw [suffix_kids (is s (List.mem_append_right _ List.mem_cons_self)), has_written atoms]
      exact range)
  have typed := all _ (run_typed fit0 le he kids' within).1
  have prod : p.prod = "place" := by rw [whole] <;> rfl
  have prod' : (m.written p).prod = "place" := (written_prod atoms p).trans prod
  have formed : m.written (.node p.prod ((.node "pbase" [.leaf x] :: above) ++ [s])) =
      .node (m.written p).prod (.node "pbase" [.leaf x] :: (above.map m.written ++ [m.written s])) := by
    rw [prod, prod', written_node (by decide) (by decide), List.map_append, List.map_cons, written_base] <;> rfl
  rw [written_borrow, formed]
  exact typed

section Generic

variable {σ : StateSetting}

/-! ## What later operands leave -/

/-- What an operand's acts leave of a cut before them: the store but for some roots
emptied, and each name's content. -/
structure ReadOn (st : State σ) (s : Store) (u : SValuation) (st' : State σ) (t : Store) (v : SValuation) : Prop where
  emptied : Emptied s t
  contents : ∀ x h, contentIn (evalAll σ u st) (st.canon x) = some h →
    contentIn (evalAll σ v st') (st'.canon x) = some h
  types : ∀ x t, st.tyOf (st.canon x) = some t → st'.tyOf (st'.canon x) = some t

/-- A valuation after the acts comes from one before them that has the same contents. -/
theorem contents_back (laws : StateLaws σ) {st : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop} (taken : ActsTaken σ st acts a b prior out) (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true) (named : ∀ act ∈ acts, naming act = true) :
    ∀ w, out w → CoversUnder σ (st.applyAll acts) b w → ∃ v, prior v ∧ CoversUnder σ st a v ∧
      ∀ x h, contentIn (evalAll σ v st) (st.canon x) = some h →
        contentIn (evalAll σ w (st.applyAll acts)) ((st.applyAll acts).canon x) = some h := by
  induction acts generalizing st a prior with
  | nil => cases taken; exact fun w holds covers => ⟨w, holds, covers, fun _ _ is => is⟩
  | cons act acts ih =>
    obtain ⟨a', mid, head, rest⟩ := taken_split [act] taken
    change ActsTaken σ (st.perform act) acts a' b mid out at rest
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    obtain ⟨extends_, wf'⟩ := (transfersExtend σ (fun _ _ => false) laws).2.1 st act wf formed.1
    intro w holds covers
    obtain ⟨u, from_, _, after⟩ :=
      ih rest wf' formed.2 (fun act' mem => named act' (List.mem_cons_of_mem _ mem)) w holds covers
    obtain ⟨v, before, first, keeps⟩ := fromAct_keeps (from_one head u from_)
    refine ⟨v, before, first, fun x h value => after x h ?_⟩
    obtain ⟨n, mem, eq⟩ := node_of_content value
    have canon : (st.perform act).canon x = st.canon x := by
      unfold State.canon
      rw [act_names laws wf formed.1 (named act List.mem_cons_self) (known_of_content value)]
    rw [canon, ← eq, content_sub u wf wf' extends_.1.1 n mem, ← keeps n mem, eq]
    exact value

variable {prm : RowParams} {source : Source} {st st' : State σ} {b c : ArrivalAt σ} {u v : SValuation}

theorem ReadOn.offsets (on : ReadOn st b.store u st' c.store v) {x : String} {z : Int}
    (is : offsetAt σ st u x = some z) : offsetAt σ st' v x = some z := by
  unfold offsetAt contentIndex contentValue at is ⊢
  cases content : contentIn (evalAll σ u st) (st.canon x) with
  | none =>
    rw [content] at is
    cases is
  | some h =>
    rw [on.contents x h content]
    rw [content] at is
    exact is

theorem takes_more {idx idx' : String → Option Int} (more : ∀ x z, idx x = some z → idx' x = some z) {w : Owned}
    {s : Tree} {step : SStep} {p : Path} (row : TakesPart prm source idx w s step p) :
    TakesPart prm source idx' w s step p := by
  cases step with
  | field => exact row
  | payload => exact row
  | index x =>
    obtain ⟨o, pr, ks, others, sub, z, h, c, kids, wild, plain, cell, at_, rest⟩ := row
    exact ⟨o, pr, ks, others, sub, z, h, c, kids, wild, plain, cell, more x z at_, rest⟩

theorem leads_more {idx idx' : String → Option Int} (more : ∀ x z, idx x = some z → idx' x = some z) :
    ∀ (steps : List Tree) {w : Owned} {path : SPath} {q : Path}, RowLeads prm source idx w steps path q →
      RowLeads prm source idx' w steps path q
  | [], _, _, _, row => row
  | _ :: rest, _, _, _, row => by
    obtain ⟨step, tail, p, others, path, place, one, next⟩ := row
    exact ⟨step, tail, p, others, path, place, takes_more more one, fun c at_ => leads_more more rest (next c at_)⟩

theorem ReadOn.valued (on : ReadOn st b.store u st' c.store v) {x : String} {h : Held}
    (content : contentIn (evalAll σ u st) (st.canon x) = some h) (typed : ValueTyped st u x) : ValueTyped st' v x := by
  intro h' t content' type
  rw [on.contents x h content] at content'
  cases content'
  obtain ⟨t', type'⟩ := tyOf_of_node (node_of_content content)
  cases (on.types x t' type').symm.trans type
  exact typed h t content type'

theorem StepsSay.later (on : ReadOn st b.store u st' c.store v) {base : KeyedPlace} {steps : List Tree} {path : SPath}
    {q : KeyedPlace} (says : StepsSay prm source base steps path st b u q) :
    StepsSay prm source base steps path st' c v q := by
  obtain ⟨keys, more, place, whole, leads, offsets⟩ := says
  refine ⟨keys, more, place, whole, fun w here => leads_more (fun x z => on.offsets) steps (leads w ?_), fun x mem =>
    let ⟨z, content, typed⟩ := offsets x mem
    ⟨z, on.contents x _ content, on.valued content typed⟩⟩
  have root : (c.store.root? base.place.root).isSome = true := by
    obtain ⟨_, root, _⟩ := rel_get?_owned (r := base.place.root) (path := base.place.path) here
    rw [root] <;> rfl
  exact (on.emptied.same root base.place.path).symm.trans here

end Generic

/-! ## The place found, and what a run is taken of -/

/-- The steps of a base or a place below its binding, or below the reference a referent
step reads. -/
def belowSteps : List Tree → List Tree
  | [] => []
  | s :: mid => if isReferentStep s then mid else s :: mid

section Walk

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

theorem ElementSays.later {prm : RowParams} {source : Source} {st st' : State (R.setting src)}
    {b c : ArrivalAt (R.setting src)} {u v : SValuation} (on : ReadOn st b.store u st' c.store v)
    {es keys : List Place} {steps : List Tree} {path : SPath} {q : KeyedPlace}
    (says : ElementSays prm source es keys steps path st b u q) : ElementSays prm source es keys steps path st' c v q := by
  obtain ⟨s, rest, i, tail, z, el, split, path_, content, typed, selected, says⟩ := says
  exact ⟨s, rest, i, tail, z, el, split, path_, on.contents _ _ content, on.valued content typed, selected, StepsSay.later on says⟩

/-- The place the walk found, `at_` being what the acts say of it and `steps` the steps
below its binding, below the reference it goes through, or below the run that names. -/
def Reached (prm : RowParams) (source : Source) (act : ActId) (at_ : PlaceAt) (steps : List Tree) :
    Says (R.setting src) KeyedPlace := fun st b v kp =>
  (∃ r, at_.through = none ∧ at_.root = some r ∧
      StepsSay prm source { place := Place.binding act r } steps at_.path st b v kp) ∨
    ∃ ref, at_.through = some ref ∧
      ((∃ p ks, contentIn (evalAll (R.setting src) v st) (st.canon ref) = some (.ref p ks) ∧
          StepsSay prm source { place := p, keys := ks } steps at_.path st b v kp) ∨
        ∃ base es ks, contentIn (evalAll (R.setting src) v st) (st.canon ref) = some (.range base es ks) ∧
          ElementSays prm source es ks steps at_.path st b v kp)

theorem Reached.later {prm : RowParams} {source : Source} {act : ActId} {st st' : State (R.setting src)}
    {b c : ArrivalAt (R.setting src)} {u v : SValuation} (on : ReadOn st b.store u st' c.store v) {at_ : PlaceAt}
    {steps : List Tree} {kp : KeyedPlace} (says : Reached prm source act at_ steps st b u kp) :
    Reached prm source act at_ steps st' c v kp := by
  rcases says with ⟨r, direct, root, says⟩ | ⟨ref, through, ⟨p, ks, content, says⟩ | ⟨base, es, ks, content, says⟩⟩
  · exact .inl ⟨r, direct, root, StepsSay.later on says⟩
  · exact .inr ⟨ref, through, .inl ⟨p, ks, on.contents _ _ content, StepsSay.later on says⟩⟩
  · exact .inr ⟨ref, through, .inr ⟨base, es, ks, on.contents _ _ content, ElementSays.later on says⟩⟩

/-- What a run is taken of, `above` being the steps of its base: the reference its last
step reads, or one to the place found. A base without a step is a place, so a run of the
elements a run has is of neither: the row walks no such base. -/
def BaseSays (prm : RowParams) (source : Source) (act : ActId) (at_ : PlaceAt) (above : List Tree) :
    Says (R.setting src) Held := fun st b v h =>
  (∃ ref, (above ≠ [] ∧ belowSteps above = []) ∧ at_.through = some ref ∧ at_.path = [] ∧
      contentIn (evalAll (R.setting src) v st) (st.canon ref) = some h) ∨
    ∃ kp : KeyedPlace, h = kp.borrowed ∧ Reached prm source act at_ (belowSteps above) st b v kp

theorem BaseSays.later {prm : RowParams} {source : Source} {act : ActId} {st st' : State (R.setting src)}
    {b c : ArrivalAt (R.setting src)} {u v : SValuation} (on : ReadOn st b.store u st' c.store v) {at_ : PlaceAt}
    {above : List Tree} {h : Held} (says : BaseSays prm source act at_ above st b u h) :
    BaseSays prm source act at_ above st' c v h := by
  rcases says with ⟨ref, none_, through, path, content⟩ | ⟨kp, is, says⟩
  · exact .inl ⟨ref, none_, through, path, on.contents _ _ content⟩
  · exact .inr ⟨kp, is, Reached.later on says⟩

/-- After the acts of an operand on an edge. -/
theorem OperandPremises.read_on (given : OperandPremises env start received m prior s f K fn rd q written)
    {acts later : List (Act (R.setting src))} {st : State (R.setting src)} {b c : ArrivalAt (R.setting src)}
    {held out : SValuation → Prop} (edge : K.Edge (acts ++ later) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held) (taken : ActsTaken (R.setting src) st acts b c held out)
    (each : EmptiesAll rd.names acts) (rootless : Formed.Rootless acts) :
    ∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) c v → ∃ u, held u ∧ CoversUnder (R.setting src) st b u ∧
      ReadOn st b.store u (st.applyAll acts) c.store v := by
  intro v holds covers
  obtain ⟨w, permits, h⟩ := given.premises
  obtain ⟨wf, formed⟩ := (given.edge edge).next.formed h.accepts h.reads h.laws
  obtain ⟨u, before, first, contents⟩ := contents_back h.laws taken wf formed (fun act mem => by
    have rootless := rootless act mem
    revert rootless
    cases act <;> simp [Formed.rooting, naming]) v holds covers
  exact ⟨u, before, first, given.emptied edge placed taken each ⟨v, holds, covers⟩, contents,
    fun x t => type_kept h.laws wf formed rootless⟩

/-- A complete source place or a synthetic binding with no offsets. -/
def WalkSource (fn : SourceFn) (q : SPos) (written : Tree → Tree) (p : Tree) : Prop :=
  (q, written (placeExpr p)) ∈ typedExprs fn ∨ barePlace p = true

/-- The offsets of a walked place are typed, and so is the run it goes on from. -/
theorem walked_steps (given : OperandPremises env start received m prior s f K fn rd q written) {p : Tree} {x : Tok}
    {steps : List Tree} (is : p.prod = "place") (walked : WalkSource fn q written p)
    (kids : p.kids = .node "pbase" [.leaf x] :: steps) :
    (∀ k ∈ steps, ∀ a ∈ k.kids, a.prod = "atom" → (q, written (atomExpr a)) ∈ typedExprs fn) ∧
      ∀ above k rest, steps = above ++ k :: rest →
        hasNode k.kids "range_tail" = true →
        (q, written (borrowOf (.node p.prod ((.node "pbase" [.leaf x] :: above) ++ [k])))) ∈ typedExprs fn := by
  obtain ⟨w, permits, h⟩ := given.premises
  obtain ⟨tree, top, listed⟩ := given.reads
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.fn_
  obtain ⟨mv, held_, back, _, _⟩ := reading_written h.reads hf listed
  rcases walked with mem | bare
  · rw [back] at mem
    rcases written_read (m := mv) p with same | ⟨t, _, e, _⟩
    case inr =>
      have none_ : steps = [] := by
        rw [e] at kids
        exact (List.cons.inj kids).2.symm
      subst none_
      refine ⟨fun _ mem => (by cases mem), fun above k rest split => ?_⟩
      have n := congrArg List.length split
      simp only [List.length_append, List.length_cons, List.length_nil] at n
      omega
    have source : mv.written (placeExpr p) = placeExpr (mv.written p) := by
      show mv.written (atomExpr (.node "atom" [p])) = _
      rw [written_expr, same] <;> rfl
    have fit : Each Fit (mv.written p) := by
      have typed := mem
      rw [source] at typed
      exact ((typed_fit h.reads hf _ typed).kid (k := .node "atom" [mv.written p]) List.mem_cons_self).kid
        List.mem_cons_self
    obtain ⟨_, suffix, _, _⟩ := place_shape held_ fit kids
    refine ⟨fun k hk a ha atom => ?_, fun above k rest split range => ?_⟩
    · rw [back]
      exact offset_typed held_ (steps_seen h.reads hf held_ is mem k (by rw [kids]; exact List.mem_cons_of_mem _ hk)
        (suffix k hk)) (suffix k hk) ha atom
    · rw [back]
      exact place_run_typed h.reads hf held_ (by rw [kids, split]) range mem
  · have one : steps = [] ∨ ∃ k t, steps = [k] ∧ k.kids = [.leaf t] := by
      unfold barePlace at bare
      rw [kids] at bare
      rcases steps with _ | ⟨k, _ | ⟨k', more⟩⟩
      · exact .inl rfl
      · have bare : isReferentStep k = true := bare
        unfold isReferentStep at bare
        split at bare
        · next t one => exact .inr ⟨k, t, rfl, one⟩
        · cases bare
      · exact Bool.noConfusion (show false = true from bare)
    rcases one with rfl | ⟨k, t, rfl, one⟩
    · refine ⟨fun _ mem => (by cases mem), fun above k rest split => ?_⟩
      have n := congrArg List.length split
      simp only [List.length_append, List.length_cons, List.length_nil] at n
      omega
    · refine ⟨fun k' mem a ha atom => ?_, fun above k' rest split range => ?_⟩
      · rw [List.mem_singleton.1 mem, one] at ha
        rw [List.mem_singleton.1 ha] at atom
        exact absurd atom (by simp [Tree.prod])
      · cases above with
        | nil =>
          cases split
          rw [one] at range
          exact absurd range (by simp [hasNode, Tree.prod])
        | cons y ys =>
          have n := congrArg List.length split
          simp only [List.length_append, List.length_cons, List.length_nil] at n
          omega

/-- Keeping a prefix leaves every retained suffix, including its offsets, unchanged. -/
theorem origin_prefix {p : Tree} (origin : RowOrigin R src f fn rd q written p)
    (is : p.prod = "place") {ks : List Tree} (sub : ∀ k ∈ ks, k ∈ p.kids) :
    RowOrigin R src f fn rd q written (.node p.prod ks) :=
  .node (by rw [is]; decide) fun k hk => origin.kid (sub k hk)

theorem origin_range {p : Tree} (origin : RowOrigin R src f fn rd q written p)
    (is : p.prod = "place") {x : Tok} {above rest : List Tree} {step : Tree}
    (kids : p.kids = .node "pbase" [.leaf x] :: (above ++ step :: rest)) :
    RowOrigin R src f fn rd q written (borrowOf (.node p.prod ((.node "pbase" [.leaf x] :: above) ++ [step]))) := by
  apply RowOrigin.borrow
  apply origin_prefix origin is
  intro k hk
  rw [kids]
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
  grind

theorem origin_run {e : Tree} {run : RunBorrow} (origin : RowOrigin R src f fn rd q written e)
    (borrowed : borrowedRun e = some run) :
    (run.base.prod = "place" → RowOrigin R src f fn rd q written run.base) ∧
      RowOrigin R src f fn rd q written run.lo ∧ RowOrigin R src f fn rd q written run.hi := by
  obtain ⟨o, p, shape, found⟩ := borrowed_shape borrowed
  have place := ((origin.kid (u := .node "atom" [.node "borrow_expr" [o, p]]) (by rw [shape]; exact List.mem_cons_self)).kid
    (u := .node "borrow_expr" [o, p]) List.mem_cons_self).kid (u := p) (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨step, x, rest, d, kids, tail⟩ := run_step found
  have last := place.kid step
  refine ⟨?_, last.kid (by rw [kids]; exact List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
  · rw [(run_borrow_parts found).2.2.1]
    exact fun is => origin_prefix place is (fun _ hk => List.dropLast_subset _ hk)
  · have ending := last.kid (u := .node "range_tail" [d, run.hi]) (by
      rw [kids]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_find?_eq_some tail)))
    exact ending.kid (List.mem_cons_of_mem _ List.mem_cons_self)

/-- A place that a walked one goes on from, or that one itself: what comes before the last
steps of a walked place, as the place a measure is read of does. -/
def WalkedOn (R : Reader) (src : SourceProgram) (f : Frame SourcePt) (fn : SourceFn) (rd : ActReads (R.setting src)) (q : SPos) (written : Tree → Tree) (p : Tree) : Prop :=
  (∃ more, WalkSource fn q written (.node p.prod (p.kids ++ more))) ∧ RowOrigin R src f fn rd q written p

theorem WalkedOn.of_walked {fn : SourceFn} {q : SPos} {written : Tree → Tree} {p : Tree} (is : p.prod = "place")
    (walked : WalkSource fn q written p) (origin : RowOrigin R src f fn rd q written p) : WalkedOn R src f fn rd q written p := by
  refine ⟨?_, origin⟩
  cases p with
  | leaf t => exact absurd is (by simp [Tree.prod])
  | node pr ks =>
    refine ⟨[], ?_⟩
    rw [List.append_nil]
    exact walked

/-- A map prefix retains the typed selection as its source. -/
theorem WalkedOn.of_selection {p : Tree} (is : p.prod = "place")
    (walked : Walked fn q written p) (origin : RowOrigin R src f fn rd q written p) :
    WalkedOn R src f fn rd q written p := by
  rcases walked with mem | bare | ⟨whole, step, set, mem, last⟩
  · exact .of_walked is (.inl mem) origin
  · exact .of_walked is (.inr bare) origin
  · unfold placedLast? at last
    split at last
    · next s hs =>
      split at last
      · cases last
        obtain ⟨front, eq⟩ := List.getLast?_eq_some_iff.1 hs
        refine ⟨⟨[step], .inl ?_⟩, origin⟩
        change (q, written (placeExpr (.node whole.prod (whole.kids.dropLast ++ [step])))) ∈ typedExprs fn
        rw [eq, List.dropLast_concat, ← eq]
        cases whole with
        | leaf t => cases hs
        | node _ _ => exact mem
      · cases last
    · cases last

/-- What `walked_steps` gives of a walked place, it gives of the places that one goes on
from. -/
theorem walkedOn_steps (given : OperandPremises env start received m prior s f K fn rd q written) {p : Tree} {x : Tok}
    {steps : List Tree} (is : p.prod = "place") (on : WalkedOn R src f fn rd q written p)
    (kids : p.kids = .node "pbase" [.leaf x] :: steps) :
    (∀ k ∈ steps, ∀ a ∈ k.kids, a.prod = "atom" → ((q, written (atomExpr a)) ∈ typedExprs fn ∧ RowOrigin R src f fn rd q written a)) ∧
      ∀ above k rest, steps = above ++ k :: rest →
        hasNode k.kids "range_tail" = true →
        (q, written (borrowOf (.node p.prod ((.node "pbase" [.leaf x] :: above) ++ [k])))) ∈ typedExprs fn := by
  obtain ⟨more, walked⟩ := on.1
  obtain ⟨typed, ranged⟩ := walked_steps given (p := .node p.prod (p.kids ++ more)) (x := x) (steps := steps ++ more) is
    walked (by
      show p.kids ++ more = _
      rw [kids, List.cons_append])
  refine ⟨fun k hk a ha atom => ⟨typed k (List.mem_append_left _ hk) a ha atom,
    (on.2.kid (u := k) (by rw [kids]; exact List.mem_cons_of_mem _ hk)).kid ha⟩, fun above k rest split => ?_⟩
  exact ranged above k (rest ++ more) (by rw [split, List.append_assoc, List.cons_append])

/-- The walk reads the whole of a binding, which its act names. -/
theorem binding_read (given : OperandPremises env start received m prior s f K fn rd q written) {x r name : String}
    (scope : List.lookup x rd.names = some r) {later : List (Act (R.setting src))} {st : State (R.setting src)}
    {b : ArrivalAt (R.setting src)} {held : SValuation → Prop} {acc : List RowEvent} {k : Held → Row Q}
    {target : List ActPath} (edge : K.Edge ([.read name r []] ++ later) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    (stands : K.Stands (.read (Place.binding f.readAct r) k) acc st b) :
    Evaluated K (fun k => .read (Place.binding f.readAct r) k) k [.read name r []]
      (fun st _ v h => contentIn (evalAll (R.setting src) v st) (st.canon name) = some h) (Alike E) target acc st b
      held := by
  obtain ⟨w, permits, prem⟩ := given.premises
  obtain ⟨tree, top, listed⟩ := given.reads
  have next := (given.edge edge).next
  obtain ⟨wf, formed⟩ := next.formed prem.accepts prem.reads prem.laws
  have own := (next.named prem.accepts prem.reads prem.laws given.fn_ listed scope).1
  have formed : (Act.read (σ := R.setting src) name r []).formedIn st = true := by
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    exact formed.1
  have fresh : st.fresh name = true ∧ st.capturePath r [] = true := by
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact formed.1
  obtain ⟨ver, at_⟩ := version_of_captured fresh.2
  obtain ⟨new, alias_, made, _⟩ := fresh_parts fresh.1
  refine .read stands ?_ fun old there valid => ?_
  · exact (readPlace_named prem.laws (readable_of_wf wf) new (Option.isNone_iff_eq_none.mp alias_)
      (ne_entry_of_made made) r []).spec.kept.roots
  · rw [K.own r] at there
    obtain ⟨taken, holds⟩ := named_after (prior := held) fun u ⟨v, before, first, _⟩ covers =>
      whole_named prem.laws wf formed own at_ covers (placed v before first x r scope) there
        (valid r [] (K.own r) ⟨ver, StateProof.mem_of_lookup _ at_⟩ (placed v before first x r scope))
    exact ⟨_, taken, fun u out _ => (holds u out).1⟩

/-- The source types the expression the atom is at the position. -/
abbrev TypedAt (fn : SourceFn) (q : SPos) (written : Tree → Tree) (a : Tree) : Prop :=
  (q, written (atomExpr a)) ∈ typedExprs fn

/-- What a walk that stops at an offset past the elements `es` of a run needs of its acts
(`element_taken`), `T` being the atoms the source types. -/
def ElementPast (rd : ActReads (R.setting src)) (T : Tree → Prop) (es : List Place) (acts : List (Act (R.setting src)))
    (path : SPath) (st : State (R.setting src)) (b : ArrivalAt (R.setting src)) (held : SValuation → Prop)
    (target : List ActPath) : Prop :=
  ∀ ak name' fuel'' as bs i tail z c out, atomActs rd name' fuel'' (.node "atom" ak) = some (as, i) →
    T (.node "atom" ak) → acts = as ++ bs → path = .index i :: tail → ActsTaken (R.setting src) st as b c held out →
    (∀ v, out v → CoversUnder (R.setting src) (st.applyAll as) c v →
      StandsFor rd (st.applyAll as) (atomExpr (.node "atom" ak)) i v (.owned (.int 64 false z))) →
    es.length ≤ z.toNat →
    WalkTaken (α := KeyedPlace) st acts b held (fun _ _ => True) (fun _ _ _ => True) target
      (.stops "a subscript past the elements of a range reference")

/-- The acts of a base with no range step: its steps' below its binding, or the read of
the reference there and the steps' below that. -/
def BaseActs (rd : ActReads (R.setting src)) (name r : String) (above : List Tree) (acts : List (Act (R.setting src)))
    (at_ : PlaceAt) : Prop :=
  (∃ fuel', stepsActs rd name fuel' 0 above = some (acts, at_.path) ∧ at_.root = some r ∧ at_.through = none) ∨
    ∃ t k mid as fuel', above = k :: mid ∧ k.kids = [.leaf t] ∧ stepsActs rd name fuel' 0 mid = some (as, at_.path) ∧
      acts = .read (name ++ " reference") r [] :: as ∧ at_.through = some (name ++ " reference")

theorem BaseActs.steps {name r : String} {above : List Tree} {acts : List (Act (R.setting src))} {at_ : PlaceAt}
    (h : BaseActs rd name r above acts at_) : BaseSteps above := by
  rcases h with ⟨_, gives, _, _⟩ | ⟨t, k, mid, _, _, rfl, kids, gives, _, _⟩
  · exact .of_taken (steps_shapes gives)
  · exact .inr ⟨k, mid, rfl, .inl ⟨t, kids⟩, steps_shapes gives⟩

theorem left_alike {x y : Held} (alike : Alike E x y) (fuel : Nat) : leftBelow fuel x = leftBelow fuel y := by
  cases y with
  | ref => rw [alike.whole rfl]
  | range => rw [alike.whole rfl]
  | owned =>
    cases x with
    | owned => rfl
    | ref => cases alike.leaf rfl
    | range => cases alike.leaf rfl

theorem left_below (fuel : Nat) (h : Held) : leftBelow fuel h ≤ fuel := by
  cases h <;> first | exact Nat.le_refl _ | exact Nat.sub_le _ _

/-- The walk of what a run is taken of. Where a step takes an element past the run the
binding refers to, `past` says of the acts what the stop asks. -/
theorem base_taken (given : OperandPremises env start received m prior s f K fn rd q written) {n : Nat}
    (atoms : AtomsTo K fn rd q written n) {fuel : Nat} (le : fuel ≤ n) {x r name : String}
    (scope : List.lookup x rd.names = some r) {above : List Tree} {acts : List (Act (R.setting src))} {at_ : PlaceAt}
    (parts : BaseActs rd name r above acts at_)
    (typed : ∀ k ∈ above, ∀ a ∈ k.kids, a.prod = "atom" → ((q, written (atomExpr a)) ∈ typedExprs fn ∧ RowOrigin R src f fn rd q written a))
    {later st b held acc} {J : Held × Nat → Row Q} {target : List ActPath} (edge : K.Edge (acts ++ later) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    (past : ∀ as base es ks c out, acts = .read (name ++ " reference") r [] :: as →
      at_.through = some (name ++ " reference") →
      ActsTaken (R.setting src) st [.read (name ++ " reference") r []] b c held out →
      K.Edge (as ++ later) (st.applyAll [.read (name ++ " reference") r []]) c out →
      (∀ v, out v → CoversUnder (R.setting src) (st.applyAll [.read (name ++ " reference") r []]) c v →
        contentIn (evalAll (R.setting src) v (st.applyAll [.read (name ++ " reference") r []]))
          ((st.applyAll [.read (name ++ " reference") r []]).canon (name ++ " reference")) =
            some (.range base es ks)) →
      ElementPast rd (TypedAt fn q written) es as at_.path (st.applyAll [.read (name ++ " reference") r []]) c out target)
    (stands : K.Stands (withBase (R.params src) (R.source src) f.readAct rd.names (Place.binding f.readAct r) fuel above J)
      acc st b) :
    Evaluated K (withBase (R.params src) (R.source src) f.readAct rd.names (Place.binding f.readAct r) fuel above) J acts
      (fun st b v h => BaseSays (R.params src) (R.source src) f.readAct at_ above st b v h.1)
      (fun x y => Alike E x.1 y.1 ∧ x.2 = y.2 ∧ x.2 ≤ fuel) target acc st b held := by
  obtain ⟨w, permits, prem⟩ := given.premises
  cases fuel with
  | zero =>
    have walk : (withBase (R.params src) (R.source src) f.readAct rd.names (Place.binding f.readAct r) 0 above :
        (Held × Nat → Row Q) → Row Q) = fun _ => .outside "a place nested deeper than its tokens" := rfl
    rw [walk]
    exact .outside (by decide +kernel)
  | succ fuel =>
  rcases parts with ⟨fuel', gives, root, direct⟩ | ⟨t, k, mid, as, fuel', rfl, kids, gives, rfl, through⟩
  · cases above with
    | nil =>
      have none_ : acts = [] ∧ at_.path = [] := by
        cases fuel' with
        | zero =>
          unfold stepsActs at gives
          cases gives
        | succ fuel' =>
          unfold stepsActs at gives
          injection gives with gives
          injection gives with one two
          exact ⟨one.symm, two.symm⟩
      obtain ⟨rfl, path⟩ := none_
      have walk : (withBase (R.params src) (R.source src) f.readAct rd.names (Place.binding f.readAct r) (fuel + 1) [] :
          (Held × Nat → Row Q) → Row Q) = fun J => J (.ref (Place.binding f.readAct r) [], fuel) := rfl
      rw [walk] at stands ⊢
      exact .here stands ⟨.refl _, rfl, Nat.le_succ _⟩ (.nil _ _ _) rfl fun v _ _ =>
        .inr ⟨{ place := Place.binding f.readAct r }, rfl, .inl ⟨r, direct, root, rfl, [],
          by rw [List.append_nil], fun _ => path, fun _ _ => ⟨path, rfl⟩,
          fun x mem => by rw [path] at mem; cases mem⟩⟩
    | cons k mid =>
      have no : ¬ isReferentStep k = true := by
        rw [(steps_shapes gives k List.mem_cons_self).not_referent]
        decide
      have walk : (withBase (R.params src) (R.source src) f.readAct rd.names (Place.binding f.readAct r) (fuel + 1)
          (k :: mid) : (Held × Nat → Row Q) → Row Q) = fun J =>
          withSteps (R.params src) (R.source src) f.readAct rd.names (fuel + 1) { place := Place.binding f.readAct r }
            (k :: mid) fun q => J (q.borrowed, fuel - mid.length - 1) := funext fun J => ite_eq_right no
      have below : belowSteps (k :: mid) = k :: mid := ite_eq_right no
      rw [walk] at stands ⊢
      refine (steps_taken given atoms (fuel + 1) le (k :: mid) typed _ name 0 fuel' acts at_.path gives later st b held acc
        (fun q => J (q.borrowed, fuel - mid.length - 1)) target edge placed stands).map
        (g := fun q : KeyedPlace => (q.borrowed, fuel - mid.length - 1)) (g' := fun q : KeyedPlace => (q.borrowed, fuel - mid.length - 1))
        (fun st b v kp says => ?_) fun x y same => ?_
      · refine .inr ⟨kp, rfl, .inl ⟨r, direct, root, ?_⟩⟩
        rw [below]
        exact says
      · subst same
        exact ⟨.refl _, rfl, by show fuel - mid.length - 1 ≤ fuel + 1; omega⟩
  · have is : isReferentStep k = true := by
      unfold isReferentStep
      rw [kids]
    have below : belowSteps (k :: mid) = mid := ite_eq_left is
    have edge_ : K.Edge ([.read (name ++ " reference") r []] ++ (as ++ later)) st b held := edge
    have rootless : Formed.Rootless ([.read (name ++ " reference") r []] : List (Act (R.setting src))) :=
      Formed.rootless_one rfl
    show Evaluated K _ J ([.read (name ++ " reference") r []] ++ as) _ _ _ _ _ _ _
    cases mid with
    | nil =>
      have none_ : as = [] ∧ at_.path = [] := by
        cases fuel' with
        | zero =>
          unfold stepsActs at gives
          cases gives
        | succ fuel' =>
          unfold stepsActs at gives
          injection gives with gives
          injection gives with one two
          exact ⟨one.symm, two.symm⟩
      obtain ⟨rfl, path⟩ := none_
      have walk : (withBase (R.params src) (R.source src) f.readAct rd.names (Place.binding f.readAct r) (fuel + 1) [k] :
          (Held × Nat → Row Q) → Row Q) = fun J => .read (Place.binding f.readAct r) fun h => J (h, leftBelow fuel h) :=
        funext fun J => ite_eq_left is
      rw [walk] at stands ⊢
      refine (binding_read given scope edge_ placed stands).bind (V := fun h J => J (h, leftBelow fuel h)) ?_
      intro evs y y' c out taken left value alike stands1
      exact .here (x := (y, leftBelow fuel y)) (y := (y', leftBelow fuel y')) stands1 ⟨alike, left_alike alike fuel,
        Nat.le_succ_of_le (left_below fuel y)⟩
        (.nil _ _ _) rfl fun v holds covers => .inl ⟨_, ⟨List.cons_ne_nil _ _, below⟩, through, path, value v holds covers⟩
    | cons t1 ts =>
      have each := steps_shapes gives
      have typed' : ∀ k ∈ t1 :: ts, ∀ a ∈ k.kids, a.prod = "atom" → ((q, written (atomExpr a)) ∈ typedExprs fn ∧ RowOrigin R src f fn rd q written a) :=
        fun k hk => typed k (List.mem_cons_of_mem _ hk)
      have rootless' := (Formed.walks_rootless rd fuel').steps name 0 (t1 :: ts) _ gives
      let more : Held → (Held × Nat → Row Q) → Row Q := fun h J =>
        afterReferent (R.params src) (R.source src) f.readAct rd.names fuel (t1 :: ts) h fun q =>
          J (q.borrowed, fuel - ts.length - 1 - 1)
      have walk : (withBase (R.params src) (R.source src) f.readAct rd.names (Place.binding f.readAct r) (fuel + 1)
          (k :: t1 :: ts) : (Held × Nat → Row Q) → Row Q) =
          fun J => .read (Place.binding f.readAct r) fun h => more h J := funext fun J => ite_eq_left is
      rw [walk] at stands ⊢
      refine (binding_read given scope edge_ placed stands).bind (V := more) ?_
      intro evs y y' c out taken left value alike stands1
      have edge1 := K.edge_after rootless edge_ taken
      have placed1 := placed.after taken rootless
      obtain ⟨wf, formed⟩ := (given.edge edge1).next.formed prem.accepts prem.reads prem.laws
      cases y with
      | owned o =>
        have walk : (more (.owned o)) = fun _ => .outside "a referent step of a value that is no reference" := rfl
        rw [walk]
        exact .outside (by decide +kernel)
      | ref p ks =>
        cases alike.leaf rfl
        have walk : more (.ref p ks) = fun J => withSteps (R.params src) (R.source src) f.readAct rd.names fuel
            { place := p, keys := ks } (t1 :: ts) fun q => J (q.borrowed, fuel - ts.length - 1 - 1) := rfl
        rw [walk] at stands1 ⊢
        refine ((steps_taken given atoms fuel (by omega) (t1 :: ts) typed' _ name 0 fuel' as at_.path gives later _ _ _ _
          (fun q => J (q.borrowed, fuel - ts.length - 1 - 1)) target edge1 placed1 stands1).says_of
          (says' := fun st b v kp => BaseSays (R.params src) (R.source src) f.readAct at_ (k :: t1 :: ts) st b v kp.borrowed)
          fun e last taken1 v kp holds covers says => ?_).map
          (g := fun q : KeyedPlace => (q.borrowed, fuel - ts.length - 1 - 1)) (g' := fun q : KeyedPlace => (q.borrowed, fuel - ts.length - 1 - 1))
          (fun _ _ _ _ says => says) fun x y same => ?_
        · refine .inr ⟨kp, rfl, .inr ⟨_, through, .inl ⟨p, ks, ?_, ?_⟩⟩⟩
          · exact rootless_kept prem.laws taken1 wf formed rootless' value v holds covers
          · rw [below]
            exact says
        · subst same
          exact ⟨.refl _, rfl, by show fuel - ts.length - 1 - 1 ≤ fuel + 1; omega⟩
      | range base es ks =>
        cases alike.leaf rfl
        have plain : ¬ hasNode t1.kids "range_tail" = true := by
          rw [(each t1 List.mem_cons_self).plain]
          decide
        have walk : more (.range base es ks) = fun J => withElement (R.params src) (R.source src) f.readAct rd.names fuel
            (.range base es ks) (t1 :: ts) fun q => J (q.borrowed, fuel - ts.length - 1 - 1) :=
          funext fun J => ite_eq_right plain
        rw [walk] at stands1 ⊢
        refine ((element_taken given atoms (by omega) typed' gives (k := fun q => J (q.borrowed, fuel - ts.length - 1 - 1))
          (target := target) edge1 placed1 stands1 (past as base es ks c out rfl through taken edge1 value)).says_of
          (says' := fun st b v kp => BaseSays (R.params src) (R.source src) f.readAct at_ (k :: t1 :: ts) st b v kp.borrowed)
          fun e last taken1 v kp holds covers says => ?_).map
          (g := fun q : KeyedPlace => (q.borrowed, fuel - ts.length - 1 - 1)) (g' := fun q : KeyedPlace => (q.borrowed, fuel - ts.length - 1 - 1))
          (fun _ _ _ _ says => says) fun x y same => ?_
        · refine .inr ⟨kp, rfl, .inr ⟨_, through, .inr ⟨base, es, ks, ?_, ?_⟩⟩⟩
          · exact rootless_kept prem.laws taken1 wf formed rootless' value v holds covers
          · rw [below]
            exact says
        · subst same
          exact ⟨.refl _, rfl, by show fuel - ts.length - 1 - 1 ≤ fuel + 1; omega⟩

end Walk

end DescribeProof
end Kernel

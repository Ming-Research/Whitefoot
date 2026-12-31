module

public import Whitefoot.DescribeProof.RootTypes.Evaluated
public import Whitefoot.DescribeProof.Transfers
public import Whitefoot.DescribeProof.Forms.SlotValues
public import Whitefoot.DescribeProof.Returns.UpdateDestination
public import Whitefoot.DescribeProof.Expressions.TargetReads
public import Whitefoot.DescribeProof.Expressions.StaysFound
public import Whitefoot.DescribeProof.WaysKept.Walks

/-!
# Comparing a saved destination with a successful continuation selection
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof StateProof.Growing StateProof.Extend FormsProof _root_.Kernel.WaysKept

variable {σ : StateSetting} {S T : State σ} {v w : SValuation} {before after : Store}
  {ref : String} {path : SPath} {ty : σ.Ty} {h : Held} {dest q : Place} {target : RefTarget}

/-- The old operand nodes and their names. The call may change
placements and history unrelated to the saved operand. -/
structure OperandKept (S T : State σ) (v w : SValuation) : Prop where
  names : KeepsNames S T
  paths : ∀ {ref}, Known S ref → S.has (S.canon ref) = true →
    T.targetsOf T.nodes.length ref = S.targetsOf S.nodes.length ref
  content : ∀ {x}, S.has x = true → contentIn (evalAll σ w T) x = contentIn (evalAll σ v S) x
  type : ∀ {x}, S.has x = true → T.tyOf x = S.tyOf x

theorem OperandKept.targets (kept : OperandKept S T v w) {base : Held}
    (held : contentIn (evalAll σ v S) (S.canon ref) = some base) :
    T.targetsOf T.nodes.length ref = S.targetsOf S.nodes.length ref := by
  apply kept.paths (known_of_content held)
  obtain ⟨_, mem, eq⟩ := node_of_content held
  rw [← eq]
  exact has_of_mem mem

theorem OperandKept.index (kept : OperandKept S T v w) {x : String} (known : S.has x = true) :
    contentIndex (evalAll σ w T) x = contentIndex (evalAll σ v S) x := by
  unfold contentIndex contentValue
  rw [kept.content known]

theorem OperandKept.trans {U : State σ} {u : SValuation}
    (left : OperandKept S T v w) (right : OperandKept T U w u) : OperandKept S U v u where
  names := left.names.trans right.names
  paths := by
    intro ref known has_
    have next := left.names.has _ has_
    rw [← left.names.canon known] at next
    exact (right.paths (left.names.known known) next).trans (left.paths known has_)
  content := fun {x} known => (right.content (left.names.has x known)).trans (left.content known)
  type := fun {x} known => (right.type (left.names.has x known)).trans (left.type known)

theorem operand_step (wf : WF S) (more : AddsWF S T) (names : KeepsNames S T)
    (inputs : KeepsInputs S v w) : OperandKept S T v w := by
  refine ⟨names, fun known has_ => targets_of_adds wf.wellFormed more.2.wellFormed more.1 has_
    (names.canon known), ?_, fun known => tyOf_cases wf.wellFormed more.2.wellFormed more.1.nodes (.inl known)⟩
  intro x known
  obtain ⟨n, mem, rfl⟩ := node_of_has known
  rw [content_sub w wf.wellFormed more.2.wellFormed more.1.nodes n mem]
  exact (inputs n mem).symm

theorem operand_acts_with_cover (laws : StateLaws σ) (wf : WF S) {xs : List (Act σ)} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop} (taken : ActsTaken σ S xs a b prior out)
    (ok : S.actsFormed xs = true) (hw : out w) :
    ∃ v, prior v ∧ OperandKept S (S.applyAll xs) v w ∧
      (CoversUnder σ (S.applyAll xs) b w → CoversUnder σ S a v) := by
  induction xs generalizing S a prior with
  | nil =>
    cases taken
    exact ⟨w, hw, ⟨KeepsNames.refl S, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩, id⟩
  | cons act xs ih =>
    obtain ⟨mid, held, one, rest⟩ := taken_split [act] (ys := xs) taken
    simp only [State.actsFormed, Bool.and_eq_true] at ok
    have more := perform_addsWF laws wf act ok.1
    obtain ⟨u, hu, kept, _⟩ := ih (S := S.perform act) more.2 rest ok.2
    obtain ⟨v, hv, cover, inputs⟩ := fromAct_keeps (from_one one u hu)
    exact ⟨v, hv, (operand_step wf more (keepsNames_act laws wf.wellFormed ok.1) inputs).trans kept, fun _ => cover⟩

theorem operand_at_cut (laws : StateLaws σ) (wf : WF S) {info : CallInfo σ}
    (formed : info.formedIn S = true) {first : List (Act σ)} {a b c : ArrivalAt σ}
    {result : Held} {args out : SValuation → Prop}
    (taken : ActsTaken σ (callContinuation σ S info) first b c (FromCall S info a b result args) out)
    (ok : (callContinuation σ S info).actsFormed first = true) (hw : out w) :
    ∃ v, args v ∧ CoversUnder σ S a v ∧ OperandKept S ((callContinuation σ S info).applyAll first) v w := by
  have more := callContinuation_wf laws wf formed
  obtain ⟨u, input, rest, _⟩ := operand_acts_with_cover laws more.2 taken ok hw
  obtain ⟨v, hv, cover, keeps⟩ := input.1
  exact ⟨v, hv, cover, (operand_step wf more (keepsNames_call S info) keeps).trans rest⟩

/-- Only walks below a reference or a selected range element need
storage evidence. A moved leaf may still have room in its parent. -/
def SavedWalk (σ : StateSetting) (before after : Store) (idx : String → Option Int)
    (ty : σ.Ty) (h : Held) (path : SPath) (dest : Place) : Prop :=
  ∀ p el tp tail a r, WalkStart σ idx ty h path p el tail → ownedAt before p = some a →
    walkPath σ idx a el tail = some (r, tp) → dest = p.below r → tail ≠ [] →
    ∃ b, ownedAt after p = some b ∧ HeadsAbove a b r ∧ SlotsAbove σ el a b r ∧
      ((a.at? r).isSome = true → (b.at? r).isSome = true ∨ ReferencesSelect.room a r = true)

/-- Use the argument valuation witnessed by FromCall at this very
continuation, including when earlier acts have consumed bindings. -/
theorem continuation_operand {R : Reader} {src : SourceProgram} {made : Machine SourcePt}
    {earlier : List (Machine SourcePt)} {s : StrandId} {g : Frame SourcePt} {q : SPt}
    {before after first rest : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {initial : State (R.setting src)} {inputs args out : SValuation → Prop}
    {a1 a2 b : ArrivalAt (R.setting src)} {returned : Held} {u : SValuation}
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (at_ : ArgumentsAt R src made earlier s g q before info after initial inputs a1 args)
    (cut : after = first ++ rest)
    (taken : ActsTaken (R.setting src) (callContinuation (R.setting src) (initial.applyAll before) info)
      first a2 b (FromCall (initial.applyAll before) info a1 a2 returned args) out)
    (admitted : out u) :
    ∃ v, args v ∧ CoversUnder (R.setting src) (initial.applyAll before) a1 v ∧
      OperandKept (initial.applyAll before)
        ((callContinuation (R.setting src) (initial.applyAll before) info).applyAll first) v u := by
  obtain ⟨called, transfer⟩ := CallWriteApart.call_formed accepts reads at_.into at_.state
  have wf := Formed.accepted_wellFormed R src accepts reads laws _ _ at_.state
  have argsWF := RootTypes.applyAll_wf laws (wellFormed_iff.mp wf)
    (transfers_formed R src accepts reads _ _ _ transfer)
  have formed := transfers_formed R src accepts reads _ _ _ (continuation_transfer at_)
  rw [cut] at formed
  exact operand_at_cut laws argsWF called taken (RootTypes.formed_append formed).1 admitted

/-- Transport just the reference and the indices actually used by
the first operand. No assumption relates unused inputs or histories. -/
theorem selected_after_update (carried : OperandKept S T v w)
    (held : contentIn (evalAll σ v S) (S.canon ref) = some h)
    (type : (S.tyOf (S.canon ref)).bind σ.referent = some ty)
    (saved : selectedPlace σ before (contentIndex (evalAll σ v S)) ty h (path.canonical S.canon) = some dest)
    (walk : SavedWalk σ before after (contentIndex (evalAll σ v S)) ty h (path.canonical S.canon) dest) :
    contentIn (evalAll σ w T) (T.canon ref) = some h ∧
    (T.tyOf (T.canon ref)).bind σ.referent = some ty ∧
    selectedPlace σ after (contentIndex (evalAll σ w T)) ty h (path.canonical T.canon) = some dest := by
  have known : S.has (S.canon ref) = true := by
    obtain ⟨_, mem, name⟩ := node_of_content held
    rw [← name]
    exact has_of_mem mem
  obtain ⟨names, indices⟩ := known_subscripts (selectedPlace_indexed saved)
  have sameRef := carried.names.canon (known_of_content held)
  have samePath : path.canonical T.canon = path.canonical S.canon :=
    canonical_alike path fun y mem => carried.names.canon (names y mem)
  rw [sameRef, samePath, carried.content known, carried.type known]
  refine ⟨held, type, ?_⟩
  rw [selectedPlace_congr fun y mem => carried.index (indices y mem)]
  refine selected_same_from saved ?_
  intro p el tp tail a r start here steps eq ne
  obtain ⟨b, there, heads, slots, leaf⟩ := walk p el tp tail a r start here steps eq ne
  exact ⟨b, there, walk_same tail a b el tp r heads slots leaf steps⟩

theorem saved_selection (carried : OperandKept S T v w)
    (held : contentIn (evalAll σ v S) (S.canon ref) = some h)
    (type : (S.tyOf (S.canon ref)).bind σ.referent = some ty)
    (saved : selectedPlace σ before (contentIndex (evalAll σ v S)) ty h (path.canonical S.canon) = some dest)
    (walk : SavedWalk σ before after (contentIndex (evalAll σ v S)) ty h (path.canonical S.canon) dest)
    (selected : throughPlace σ T w after ref target path = some q) : q = dest := by
  have atReturn := selected_after_update carried held type saved walk
  exact Option.some.inj ((selected_through atReturn.1 atReturn.2.1 selected).symm.trans atReturn.2.2)

/-- EFF-2 shortens the node's contribution to the declared prefix.
The root survives both cuts, including an empty static prefix. The entry's
own position names select the places the contribution's names do. -/
theorem declared_result {T K : Type}
    {prog : Prog T K} {self : Boundary T K} {view : BodyView T} {n : Nat}
    {p : CodePath} {param : String} {places : CodePath → List Place} {dest : Place}
    (eff : eff2Check prog self view = none) (bound : n < view.nodes.length)
    (written : p ∈ view.written n) (root : p.root = .refParam param)
    (projected : ∀ y ∈ nodeContributes prog view n, y.path.root = .refParam param →
      ∀ k ≤ (anchorSteps y.path.steps).length,
        places (y.path.upTo k) = places ((view.rowAccess n y).path.upTo k))
    (cuts : ∀ k ≤ (anchorSteps p.steps).length, ∃ z ∈ places (p.upTo k), z.covers dest = true) :
    ∃ e ∈ self.row, e.cat = .writes ∧ e.root = param ∧
      ∃ z ∈ places ⟨.refParam e.root, e.steps⟩, z.covers dest = true := by
  unfold BodyView.written at written
  obtain ⟨y, member, rfl⟩ := List.mem_map.mp written
  obtain ⟨own, write⟩ := List.mem_filter.mp member
  have hy : y ∈ nodeContributes prog view n := List.mem_append_left _ own
  obtain ⟨e, mem, cat, param, anchored, cut⟩ := declared_contribution eff bound hy write root
  refine ⟨e, mem, cat, param, ?_⟩
  rw [cut, ← projected y hy root _ anchored]
  exact cuts _ anchored

/-- The saved result lies under an entry of this parameter at the
calling turn. The standing of the entry in the returned store is separate. -/
theorem selected_result_entry {R : Reader} {w : Witness R} {permits : HostPermits}
    {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {s : StrandId} {g : Frame SourcePt}
    {i j n : Nat} {body : Body R.BodyTy} {fn : Fn R.BodyTy R.Clause} {view : BodyView R.BodyTy}
    {o : OverlapAt R.BodyTy} {q : SPt} {before after first rest : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} {initial state : State (R.setting src)}
    {inputs args : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {strand : Strand SourcePt}
    {act : ActId} {store : Store} {events : List RowEvent} {ctl : Control SourcePt} {dest : Place}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (row : CallRow R src prior s act made earlier g strand store events ctl)
    {tail : Row SourcePt} {acc : List RowEvent} {atTail : Store}
    (reached : RowPrefix strand.reach (Code.rowAt (R.code src) g.point g.act) made.store tail atTail acc)
    (update : UpdateTail dest tail) (returns : ∀ name vs status z, ctl ≠ .endExecution name vs status z)
    (node : OwnWriteApart.NodeRow R w src made g i j body fn view n o)
    (at_ : ArgumentsAt R src made earlier s g q before info after initial inputs a1 args)
    {ref path kind ver} (cut : after = first ++ .through ref path kind ver :: rest)
    (atCut : state = (callContinuation (R.setting src) (initial.applyAll before) info).applyAll first)
    {u : SValuation} {t : RefTarget} {d : FormalReads}
    (only : (state.targetsOf state.nodes.length ref).filter
      (RefTarget.selected u (evalAll (R.setting src) u state)) = [t])
    (formal : state.formal? t.root = some d)
    {a2 b : ArrivalAt (R.setting src)} {returned : Held} {out : SValuation → Prop}
    (taken : ActsTaken (R.setting src) (callContinuation (R.setting src) (initial.applyAll before) info)
      first a2 b (FromCall (initial.applyAll before) info a1 a2 returned args) out)
    (admitted : out u) {fromStore : Store}
    {base : Held} {baseTy : (R.setting src).Ty} {result : Place}
    (operand : ∀ v, args v → CoversUnder (R.setting src) (initial.applyAll before) a1 v →
      let S := initial.applyAll before
      let idx := contentIndex (evalAll (R.setting src) v S)
      contentIn (evalAll (R.setting src) v S) (S.canon ref) = some base ∧
      (S.tyOf (S.canon ref)).bind (R.setting src).referent = some baseTy ∧
      selectedPlace (R.setting src) fromStore idx baseTy base (path.canonical S.canon) = some dest ∧
      SavedWalk (R.setting src) fromStore b.store idx baseTy base (path.canonical S.canon) dest)
    (selected : throughPlace (R.setting src) state u b.store ref t path = some result) :
    result = dest ∧ ∃ e ∈ fn.boundary.row, e.cat = .writes ∧ e.root = d.parameter ∧
      ∃ z ∈ (w.realization src).placesAt made g (w.views.name i) n ⟨.refParam e.root, e.steps⟩,
        z.covers result = true := by
  have single := update_destination row reached update returns
  obtain ⟨v, hv, cover, carried⟩ := continuation_operand h.accepts h.reads h.laws at_ cut taken admitted
  obtain ⟨held, type, saved, walk⟩ := operand v hv cover
  rw [← atCut] at carried
  have eq := saved_selection carried held type saved walk selected
  obtain ⟨p, written, root, _, _, cuts⟩ :=
    selected_result_cuts h free so row single node at_ cut atCut only formal
  refine ⟨eq, ?_⟩
  rw [eq]
  letI := R.bodyTypes src
  obtain ⟨hf, hb, hn, _⟩ := ViewsProof.viewAt_some node.view
  have site := h.runs.1 g.point i j node.node
  rw [← hn] at site
  refine declared_result (places := (w.realization src).placesAt made g (w.views.name i) n)
    node.eff2 node.bound written root (fun y hy param k len => ?_) cuts
  exact (h.paths.projection _ fn view n hf hb made g site y hy _ param k len).places made.store g.readAct
    ((w.realization src).targets made g)

end Kernel.DescribeProof.Returns

module

public import Whitefoot.DescribeProof.Expressions.LaterReads
public import Whitefoot.DescribeProof.Expressions.PlaceReads
public import Whitefoot.DescribeProof.HeldReferences.Kept
public import Whitefoot.DescribeProof.PassedLive
public import Whitefoot.DescribeProof.Returns.SavedSelection

/-!
# The first operand's place before a source or host update
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open FormsProof

/-- Identify the place by the place walk, before the final read or
marked take. Replaying the row with the same value alone would lose
which of two equal-valued slots the caller chose. -/
theorem first_target {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
    {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos} {written : Tree → Tree}
    {h : Kernel.RunsAt w permits src env start received m} {tries : AttemptsMatch w src env start received}
    {ready : Ready m s f} {found : m.strand? s = some strand} {plain : strand.reach.redirect = []}
    {writes : WritesTake R src env start m prior} {fuel fuel' : Nat}
    (reads : PlacesTo (takingWalk h tries ready found plain writes) fn rd q written fuel)
    {p : Tree} (is : p.prod = "place") (typed : (q, written (placeExpr p)) ∈ typedExprs fn)
    (origin : RowOrigin R src f fn rd q written p) {name x : String} {at_ : PlaceAt}
    {acts later : List (Act (R.setting src))} {act : Act (R.setting src)}
    (place : placeActs rd name fuel' p = some (acts, at_)) (reading : at_.reading x = some act)
    {st : State (R.setting src)} {b : ArrivalAt (R.setting src)} {held : SValuation → Prop}
    (formed : act.formedIn (st.applyAll acts) = true)
    (edge : EdgeOf R src m prior s f (acts ++ act :: later) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    {enter : Place → Held → Row SourcePt} {moves : Bool} {acc : List RowEvent}
    (row : RowAt R src m s f strand True
      (takeUpdated (R.params src) (R.source src) f.readAct rd.names fuel p moves enter) acc st b)
    {store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events ctl) :
    ∃ (z : KeyedPlace) (c : ArrivalAt (R.setting src)) (out : SValuation → Prop)
      (y : Held) (t : Store) (own : List RowEvent),
      ActsTaken (R.setting src) st acts b c held out ∧
      (∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) c v →
        at_.Reads (st.applyAll acts) c v z ∧ at_.Keys (st.applyAll acts) v z.keys) ∧
      RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store (enter z.place y) t own ∧
      (c.store = t ∨ Took z.place own ∧ SameOff z.place c.store t) := by
  have evaluated := reads.places fuel (Nat.le_refl _) p is (.inl typed) origin fuel' name acts at_ place
    (act :: later) st b held acc (fun z => .read z.place fun _ => .outside "") edge placed (by
      refine ⟨row.valid, .inr ⟨_, ?_, row⟩⟩
      unfold takeUpdated
      refine (Seen.operands.operands _ _ _ _ _).2.1 _ _ _ fun z => ?_
      cases moves
      · exact .read _ fun _ => .done _
      · exact .taken z.place (enter z.place))
  have asWalk {e : WalkEnd KeyedPlace} {W : (KeyedPlace → Row SourcePt) → Row SourcePt}
      (walk : (takingWalk h tries ready found plain writes).Ends b.store W e) :
      Walks strand.reach b.store W e := walk
  obtain ⟨u, path, _, same⟩ := row.stands
  obtain rfl := same trivial
  unfold takeUpdated at path
  obtain ⟨fin, one, pass⟩ := ends_place (P := SourcePt) (r := strand.reach) (R.params src)
    (R.source src) f.readAct rd.names fuel p b.store
  cases fin with
  | stops why =>
    have ok := (CutRow.path_runs path).symm.trans ran
    cases (one _ acc).symm.trans ok
  | gives now evs z =>
    have next := prefix_after path (pass _)
    obtain ⟨y, t, a, v, there, _, rest, _, off⟩ :=
      target_access h tries ready found plain (moves := moves) (p := z.place) (k := enter z.place) next
    cases evaluated with
    | stops why walk _ => cases Walks.unique one (asWalk walk)
    | gives es z' _ c out walk taken _ says _ _ =>
      have eq := Walks.unique one (asWalk walk)
      obtain ⟨stores, _, key⟩ := WalkEnd.gives.inj eq
      rw [← key] at says
      rw [stores] at there off
      refine ⟨z, c, out, y, t, _, taken, ?_, rest, off⟩
      intro u hu covers
      obtain ⟨readsAt, keys⟩ := says u hu covers
      exact ⟨readsAt there (reading_inUse reading formed), keys⟩

section Selection

variable {σ : StateSetting} {S T : State σ} {a b : ArrivalAt σ} {v u : SValuation}
  {at_ : PlaceAt} {z : KeyedPlace} {ref x ver : String} {t : RefTarget} {p : Place}

/-- The actual continuation write is formed later. Its check excludes
a readonly entries word even when the first operand was only read. -/
theorem first_is_storage (kept : OperandKept S T v u) (reads : at_.Reads S a v z)
    (through : at_.through = some ref)
    (formed : Act.formedIn T (.through ref at_.path (.value x) ver) = true) :
    at_.Is S a v z.place := by
  rcases reads with storage | ⟨word, _, _, number⟩
  · exact storage
  obtain ⟨_, r, through', number⟩ := number.numberRef
  have eq : r = ref := Option.some.inj (through'.symm.trans through)
  subst r
  have content := number.content
  obtain ⟨target, _, one, _, mark, _⟩ := number
  have mem : target ∈ S.targetsOf S.nodes.length ref :=
    (List.mem_filter.mp (one.symm ▸ List.mem_singleton.2 rfl :
      target ∈ (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)))).1
  rw [← kept.targets content] at mem
  simp only [Act.formedIn, Bool.and_eq_true, List.all_eq_true] at formed
  have writable := RefTarget.written_writable (formed.1.1.1.2 target mem).2.2
  rw [mark] at writable
  cases writable

/-- Compare the continuation directly with the keyed place retained by
first_target. Neither the returned value nor the old slot value occurs. -/
theorem first_selected (kept : OperandKept S T v u) (reads : at_.Reads S a v z)
    (through : at_.through = some ref)
    (formed : Act.formedIn T (.through ref at_.path (.value x) ver) = true)
    (walk : ∀ h ty, contentIn (evalAll σ v S) (S.canon ref) = some h →
      (S.tyOf (S.canon ref)).bind σ.referent = some ty →
      SavedWalk σ a.store b.store (contentIndex (evalAll σ v S)) ty h (at_.path.canonical S.canon) z.place)
    (selected : throughPlace σ T u b.store ref t at_.path = some p) : p = z.place := by
  have storage := first_is_storage kept reads through formed
  obtain ⟨⟨_, _, place⟩, _⟩ := storage.2 ref through
  obtain ⟨h, ty, held, type⟩ := through_held place
  exact saved_selection kept held type (selected_through held type place) (walk h ty held type) selected

/-- Starting at the arrival of the place acts, use the very argument
and return valuations of this cut. A separate argument evaluation
with the same held values does not establish this premise. -/
theorem first_selected_at_cut (laws : StateLaws σ) (wf : StateProof.Extend.WF S)
    {tail : List (Act σ)} {a1 : ArrivalAt σ} {out args : SValuation → Prop}
    (taken : ActsTaken σ S tail a a1 out args) (ok : S.actsFormed tail = true)
    (permits : args v) (covers : CoversUnder σ (S.applyAll tail) a1 v)
    (kept : OperandKept (S.applyAll tail) T v u)
    (reads : ∀ w, out w → CoversUnder σ S a w → at_.Reads S a w z)
    (through : at_.through = some ref)
    (formed : Act.formedIn T (.through ref at_.path (.value x) ver) = true)
    (walk : ∀ w, out w → CoversUnder σ S a w → ∀ h ty,
      contentIn (evalAll σ w S) (S.canon ref) = some h →
      (S.tyOf (S.canon ref)).bind σ.referent = some ty →
      SavedWalk σ a.store b.store (contentIndex (evalAll σ w S)) ty h (at_.path.canonical S.canon) z.place)
    (selected : throughPlace σ T u b.store ref t at_.path = some p) : p = z.place := by
  obtain ⟨w, hw, earlier, back⟩ := operand_acts_with_cover laws wf taken ok permits
  exact first_selected (earlier.trans kept) (reads w hw (back covers)) through formed
    (walk w hw (back covers)) selected

end Selection

section Actual

open StateProof StateProof.Extend

variable {R : Reader} {src : SourceProgram} {made : Machine SourcePt}
  {earlier : List (Machine SourcePt)} {s : StrandId} {g : Frame SourcePt} {q : SPt}
  {acts tail after first rest : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
  {initial : State (R.setting src)} {inputs args out : SValuation → Prop}
  {a1 a2 b : ArrivalAt (R.setting src)} {returned : Held} {u : SValuation}

/-- Pull the actual permitted valuation back through the suffix of
the arguments. Only names already defined at the cut are retained. -/
theorem argument_operand (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src))
    (at_ : ArgumentsAt R src made earlier s g q (acts ++ tail) info after initial inputs a1 args)
    {v : SValuation} (hv : args v)
    (covers : CoversUnder (R.setting src) (initial.applyAll (acts ++ tail)) a1 v) :
    ∃ c mid, ActsTaken (R.setting src) initial acts (R.reading src made earlier s g) c inputs mid ∧
      ∃ w, mid w ∧ CoversUnder (R.setting src) (initial.applyAll acts) c w ∧
        OperandKept (initial.applyAll acts) (initial.applyAll (acts ++ tail)) w v := by
  obtain ⟨c, mid, prefixTaken, suffix⟩ := taken_split acts (ys := tail) at_.taken
  have wf := Formed.accepted_wellFormed R src accepts reads laws _ _ at_.state
  have transfer := (CallWriteApart.call_formed accepts reads at_.into at_.state).2
  have ok := RootTypes.formed_append (transfers_formed R src accepts reads _ _ _ transfer)
  have valid := RootTypes.applyAll_wf laws (wellFormed_iff.mp wf) ok.1
  obtain ⟨w, hw, kept, back⟩ := operand_acts_with_cover laws valid suffix ok.2 hv
  rw [State.applyAll_append] at covers ⊢
  exact ⟨c, mid, prefixTaken, w, hw, back covers, kept⟩

/-- A successful selection at a continuation cut uses the argument
prefix from this call. The remaining comparison is local to the
place acts, even when a later argument consumes a binding. -/
theorem first_selected_from_arguments (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src))
    (at_ : ArgumentsAt R src made earlier s g q (acts ++ tail) info after initial inputs a1 args)
    {loc : PlaceAt} {ref x ver : String} {t : RefTarget} {p : Place} {z : KeyedPlace}
    (through : loc.through = some ref)
    (cut : after = first ++ .through ref loc.path (.value x) ver :: rest)
    (taken : ActsTaken (R.setting src) (callContinuation (R.setting src) (initial.applyAll (acts ++ tail)) info)
      first a2 b (FromCall (initial.applyAll (acts ++ tail)) info a1 a2 returned args) out)
    (admitted : out u)
    (operand : ∀ c mid, ActsTaken (R.setting src) initial acts (R.reading src made earlier s g) c inputs mid →
      ∀ w, mid w → CoversUnder (R.setting src) (initial.applyAll acts) c w →
        loc.Reads (initial.applyAll acts) c w z ∧
        ∀ h ty, contentIn (evalAll (R.setting src) w (initial.applyAll acts))
          ((initial.applyAll acts).canon ref) = some h →
          ((initial.applyAll acts).tyOf ((initial.applyAll acts).canon ref)).bind (R.setting src).referent = some ty →
          SavedWalk (R.setting src) c.store b.store (contentIndex (evalAll (R.setting src) w (initial.applyAll acts)))
            ty h (loc.path.canonical (initial.applyAll acts).canon) z.place)
    (selected : throughPlace (R.setting src)
      ((callContinuation (R.setting src) (initial.applyAll (acts ++ tail)) info).applyAll first)
      u b.store ref t loc.path = some p) : p = z.place := by
  obtain ⟨v, hv, covers, kept⟩ := continuation_operand accepts reads laws at_ cut taken admitted
  obtain ⟨c, mid, prefixTaken, w, hw, earlierCover, carried⟩ :=
    argument_operand accepts reads laws at_ hv covers
  have ok := transfers_formed R src accepts reads _ _ _ (continuation_transfer at_)
  rw [cut] at ok
  have write := (RootTypes.formed_append ok).2
  rw [State.actsFormed, Bool.and_eq_true] at write
  obtain ⟨read, walk⟩ := operand c mid prefixTaken w hw earlierCover
  exact first_selected (carried.trans kept) read through write.1 walk selected

theorem OperandKept.named {σ : StateSetting} {S T : State σ} {v u : SValuation}
    {name : String} {h : Held} (kept : OperandKept S T v u)
    (value : contentIn (evalAll σ v S) (S.canon name) = some h) :
    contentIn (evalAll σ u T) (T.canon name) = some h := by
  have known : S.has (S.canon name) = true := by
    obtain ⟨_, mem, eq⟩ := node_of_content value
    rw [← eq]
    exact has_of_mem mem
  rw [kept.names.canon (known_of_content value), kept.content known]
  exact value

/-- Identify the operand from its holder at the first read. The
remaining arguments and the continuation need only keep its name
and content, not the holder or the store. -/
theorem read_operand {σ : StateSetting} {S T : State σ} {a c : ArrivalAt σ}
    {ref root : String} {holder : Place} {h : Held} {prior mid : SValuation → Prop} {w u : SValuation}
    (laws : StateLaws σ) (wf : S.WellFormed = true)
    (formed : (Act.read (σ := σ) ref root []).formedIn S = true) (plain : S.formal? root = none)
    (placed : a.place root = some holder) (stored : a.store.get? holder = some h)
    (one : ActsTaken σ S [.read ref root []] a c prior mid) (hw : mid w)
    (kept : OperandKept (S.perform (.read ref root [])) T w u) :
    contentIn (evalAll σ u T) (T.canon ref) = some h := by
  obtain ⟨_, _, _, _, _, taken, _⟩ := from_one one w hw
  obtain ⟨same, _, _, valid, _⟩ := taken
  subst c
  obtain ⟨ver, _, version, _⟩ := PassedLive.read_version formed
  have named := (named_after (st := S) (act := .read ref root []) (a := a) (prior := prior)
    fun _ _ covers => whole_named laws wf formed plain version covers placed stored valid).2
  have value := (named w (from_one one w hw)).1
  exact kept.named value

/-- A bare dereference selects the saved place even if the result
part is vacant and the original holder has since been consumed. -/
theorem bare_result (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) {ref root : String}
    (at_ : ArgumentsAt R src made earlier s g q (.read ref root [] :: tail) info after initial inputs a1 args)
    (cut : after = first ++ rest)
    (taken : ActsTaken (R.setting src) (callContinuation (R.setting src)
      (initial.applyAll (.read ref root [] :: tail)) info)
      first a2 b (FromCall (initial.applyAll (.read ref root [] :: tail)) info a1 a2 returned args) out)
    (admitted : out u) (plain : initial.formal? root = none) {holder dest p : Place} {ks : List Place}
    (placed : (R.reading src made earlier s g).place root = some holder)
    (stored : (R.reading src made earlier s g).store.get? holder = some (.ref dest ks))
    {t : RefTarget} (selected : throughPlace (R.setting src)
      ((callContinuation (R.setting src) (initial.applyAll (.read ref root [] :: tail)) info).applyAll first)
      u b.store ref t [] = some p) : p = dest := by
  obtain ⟨v, hv, covers, kept⟩ := continuation_operand accepts reads laws at_ cut taken admitted
  obtain ⟨c, mid, one, w, hw, _, earlierKept⟩ :=
    argument_operand (acts := [.read ref root []]) (tail := tail) accepts reads laws at_ hv covers
  have transfer := (CallWriteApart.call_formed accepts reads at_.into at_.state).2
  have ok := transfers_formed R src accepts reads _ _ _ transfer
  rw [State.actsFormed, Bool.and_eq_true] at ok
  have wf := Formed.accepted_wellFormed R src accepts reads laws _ _ at_.state
  have content := read_operand laws wf ok.1 plain placed stored one hw (earlierKept.trans kept)
  obtain ⟨_, ty, _, type⟩ := through_held selected
  have same : some dest = some p := selected_through content type selected
  exact (Option.some.inj same).symm

/-- Freeze an integer using the same act and input that produced
the offset. A later binding of the same source name is irrelevant. -/
theorem offset_operand {σ : StateSetting} {S T : State σ} {a c : ArrivalAt σ}
    {index : String} {offset : Act σ} {bits : Nat} {signed : Bool} {z : Int}
    {prior mid : SValuation → Prop} {w u : SValuation}
    (laws : StateLaws σ) (wf : S.WellFormed = true) (formed : offset.formedIn S = true)
    (source : (∃ ty, offset = .lit index (.int bits signed z) ty ∧
        typedHeld σ (.owned (.int bits signed z)) ty = true) ∨
      ∃ r d, offset = .read index r [] ∧ S.formal? r = none ∧ a.place r = some d ∧
        a.store.get? d = some (.owned (.int bits signed z)))
    (one : ActsTaken σ S [offset] a c prior mid) (hw : mid w)
    (kept : OperandKept (S.perform offset) T w u) :
    contentIndex (evalAll σ u T) (T.canon index) = some z := by
  have value : contentIn (evalAll σ u T) (T.canon index) = some (.owned (.int bits signed z)) := by
    rcases source with ⟨ty, rfl, typed⟩ | ⟨r, d, rfl, plain, placed, stored⟩
    · obtain ⟨_, _, _, _, _, took, _⟩ := from_one one w hw
      obtain ⟨same, _⟩ := took
      subst c
      have named := (named_after (st := S) (act := .lit index (.int bits signed z) ty)
        (a := a) (prior := prior) fun v _ _ => lit_named laws wf formed typed a v).2
      exact kept.named (named w (from_one one w hw)).1
    · exact read_operand laws wf formed plain placed stored one hw kept
  unfold contentIndex contentValue
  rw [value]

theorem range_index {σ : StateSetting} {T : State σ} {u : SValuation} {store : Store}
    {ref index : String} {base : RunBase} {es ks : List Place} {ty : σ.Ty}
    {t : RefTarget} {p : Place} {z : Int}
    (held : contentIn (evalAll σ u T) (T.canon ref) = some (.range base es ks))
    (type : (T.tyOf (T.canon ref)).bind σ.referent = some ty)
    (selected : throughPlace σ T u store ref t [.index index] = some p)
    (frozen : contentIndex (evalAll σ u T) (T.canon index) = some z) :
    0 ≤ z ∧ es[z.toNat]? = some p := by
  obtain ⟨i, suffix, j, el, e, path, read, low, _, here, rest⟩ :=
    HeldReferences.selected_run.mp (selected_through held type selected)
  change [SStep.index (T.canon index)] = .index i :: suffix at path
  cases path
  obtain rfl := Option.some.inj (read.symm.trans frozen)
  have eq : e = p := Option.some.inj (show some e = some p from rest)
  exact ⟨low, eq ▸ here⟩

/-- A captured range already names its elements. For a single
subscript there is no further walk in the returned store, even if
the element at the saved destination is vacant. -/
theorem range_result (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) {ref root index : String} {offset : Act (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g q (.read ref root [] :: offset :: tail)
      info after initial inputs a1 args)
    (cut : after = first ++ rest)
    (taken : ActsTaken (R.setting src) (callContinuation (R.setting src)
      (initial.applyAll (.read ref root [] :: offset :: tail)) info)
      first a2 b (FromCall (initial.applyAll (.read ref root [] :: offset :: tail)) info a1 a2 returned args) out)
    (admitted : out u) (plain : initial.formal? root = none) {holder p : Place} {base : RunBase}
    {es ks : List Place} {z : Int} {bits : Nat} {signed : Bool}
    (placed : (R.reading src made earlier s g).place root = some holder)
    (stored : (R.reading src made earlier s g).store.get? holder = some (.range base es ks))
    (source : (∃ ty, offset = .lit index (.int bits signed z) ty ∧
        typedHeld (R.setting src) (.owned (.int bits signed z)) ty = true) ∨
      ∃ r d, offset = .read index r [] ∧ (initial.perform (.read ref root [])).formal? r = none ∧
        (R.reading src made earlier s g).place r = some d ∧
        (R.reading src made earlier s g).store.get? d = some (.owned (.int bits signed z)))
    {t : RefTarget} (selected : throughPlace (R.setting src)
      ((callContinuation (R.setting src) (initial.applyAll (.read ref root [] :: offset :: tail)) info).applyAll first)
      u b.store ref t [.index index] = some p) : 0 ≤ z ∧ es[z.toNat]? = some p := by
  obtain ⟨v, hv, covers, kept⟩ := continuation_operand accepts reads laws at_ cut taken admitted
  obtain ⟨c, mid, pair, w, hw, _, earlierKept⟩ :=
    argument_operand (acts := [.read ref root [], offset]) (tail := tail) accepts reads laws at_ hv covers
  have transfer := (CallWriteApart.call_formed accepts reads at_.into at_.state).2
  have ok := transfers_formed R src accepts reads _ _ _ transfer
  rw [State.actsFormed, Bool.and_eq_true, State.actsFormed, Bool.and_eq_true] at ok
  have wf := Formed.accepted_wellFormed R src accepts reads laws _ _ at_.state
  have next := RootTypes.perform_wf laws (wellFormed_iff.mp wf) ok.1
  obtain ⟨a, held, one, two⟩ := taken_split [.read ref root []] (ys := [offset]) pair
  obtain ⟨w0, hw0, step, _⟩ := operand_acts_with_cover laws next two
    (by simp only [State.actsFormed, ok.2.1, Bool.true_and]) hw
  obtain ⟨_, _, _, _, _, read, _⟩ := from_one one w0 hw0
  obtain ⟨rfl, _⟩ := read
  have carried := earlierKept.trans kept
  have content := read_operand laws wf ok.1 plain placed stored one hw0 (step.trans carried)
  have frozen := offset_operand laws next.wellFormed ok.2.1 source two hw carried
  obtain ⟨_, _, _, type⟩ := through_held selected
  exact range_index content type selected frozen

end Actual

end Kernel.DescribeProof.Returns

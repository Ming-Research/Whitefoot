module

public import Whitefoot.DescribeProof.Expressions.FoundMeasures
public import Whitefoot.DescribeProof.Expressions.FoundReads

/-!
# A measure read through a reference (part L8, #2181)

`through_measure_taken` takes the measure of a place a reference leads to. The private
value it is read of is that of a read through the reference, or, where a contract names
the measure alone, the part of the selected target's version (`State.readMeasuredThrough`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend StateProof.Bounds
open DescribeProof.RootTypes (measuredName_apart valueTy valueTy_readMeasuredThrough)

variable {σ : StateSetting}

/-- The one read selected of a reference's reads is of its one selected target. -/
theorem reads_chosen {st : State σ} {ref : String} {path : SPath} {m : Option String} {ty : σ.Ty}
    {selection : RefSelection} {reads : List RefRead} (all_ : st.refReads ref path m = some (ty, selection, reads))
    {v : SValuation} {t : RefTarget} (one : st.selectedReadTargets ref v (evalAll σ v st) = [t]) :
    ∃ r ∈ reads, r.target = t ∧
      reads.filter (RefRead.selected (selection.origin v.took) v (evalAll σ v st)) = [r] := by
  have targets : (reads.filter (RefRead.selected (selection.origin v.took) v (evalAll σ v st))).map RefRead.target =
      [t] := by
    unfold State.selectedReadTargets at one
    unfold State.refReads at all_
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.1 all_
    obtain ⟨⟨sel, ts⟩, given_, rest⟩ := Option.bind_eq_some_iff.1 rest
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.1 rest
    obtain ⟨rs, each, rest⟩ := Option.bind_eq_some_iff.1 rest
    cases Option.some.inj rest
    rw [given_] at one
    rw [reads_selected (fun p r h => refReadAt_target h) ts each]
    exact one
  cases l : reads.filter (RefRead.selected (selection.origin v.took) v (evalAll σ v st)) with
  | nil => rw [l] at targets; cases targets
  | cons r rest =>
    rw [l] at targets
    obtain ⟨here, there⟩ := List.cons.inj targets
    have inside : r ∈ reads.filter (RefRead.selected (selection.origin v.took) v (evalAll σ v st)) := by
      rw [l]
      exact List.mem_cons_self
    exact ⟨r, (List.mem_filter.1 inside).1, here, by rw [List.map_eq_nil_iff.1 there]⟩

/-- The value that reads through one selection give holds what the one selected read
does. -/
theorem refReadValue_content {v : SValuation} {memo : List (String × Option Held)} {tyOf : String → Option σ.Ty}
    {n : SNode σ} {reads : List RefRead} {selection : RefSelection}
    (kind : n.kind = .val (State.refReadValue selection reads)) {r : RefRead}
    (chosen : reads.filter (RefRead.selected (selection.origin v.took) v memo) = [r]) :
    nodeContent σ v memo tyOf n = r.content σ v memo tyOf := by
  have many : n.kind = .val (.refRead reads selection) → nodeContent σ v memo tyOf n = r.content σ v memo tyOf :=
    fun kind => refRead_content kind (by rw [chosen, List.map_cons, List.map_nil])
  unfold State.refReadValue at kind
  split at kind
  · next one =>
    split at kind
    · next plain =>
      simp only [Bool.and_eq_true] at plain
      have same : one = r := by
        rw [List.filter_cons] at chosen
        split at chosen
        · exact (List.cons.inj chosen).1
        · cases chosen
      subst same
      have source : one.source = none := Option.isNone_iff_eq_none.1 plain.2
      unfold nodeContent RefRead.content
      rw [kind, source]
    · exact many kind
  · exact many kind

/-- What the value reads through one selection give reads, the state has. -/
theorem refReadValue_reads {st : State σ} {ty : σ.Ty} {reads : List RefRead} {selection : RefSelection}
    (ok : ∀ r ∈ reads, RefReadOk st ty r) {n : SNode σ} (kind : n.kind = .val (State.refReadValue selection reads)) :
    ∀ y ∈ n.reads, st.has y = true := by
  intro y inside
  have many : n.kind = .val (.refRead reads selection) → st.has y = true := fun kind => by
    unfold SNode.reads at inside
    rw [kind] at inside
    have listed : y ∈ reads.flatMap RefRead.operands := inside
    obtain ⟨r, mem, listed⟩ := List.mem_flatMap.1 listed
    have ok := ok r mem
    simp only [RefRead.operands, List.mem_cons, List.mem_append] at listed
    rcases listed with same | (listed | listed) | listed
    · rw [same]; exact StateProof.has_of_isVer ok.ver
    · exact ok.path y listed
    · exact ok.choice y listed
    · exact ok.source y listed
  unfold State.refReadValue at kind
  split at kind
  · next one =>
    split at kind
    · have ok := ok one (List.mem_singleton_self _)
      unfold SNode.reads at inside
      rw [kind] at inside
      have listed : y ∈ one.version :: SPath.subscripts one.path := inside
      rcases List.mem_cons.1 listed with same | listed
      · rw [same]; exact StateProof.has_of_isVer ok.ver
      · exact ok.path y listed
    · exact many kind
  · exact many kind

/-- Where the state knows only the measure of the place a reference leads to, the value the
measure is read of has the measure of what the store holds there. -/
theorem through_private (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) (runs : RunsListed σ st)
    {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v) {x ref m : String} {path : SPath}
    (new : st.has x = false) (free : st.aliases.lookup x = none)
    (named : ReadNamed st x (st.readMeasuredThrough x ref path m))
    (wellW : (st.readMeasuredThrough x ref path m).WellFormed = true)
    {h : Held} {rty : σ.Ty} (held : contentIn (evalAll σ v st) (st.canon ref) = some h)
    (refers : (st.tyOf (st.canon ref)).bind σ.referent = some rty) {t : RefTarget}
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t])
    (resolves : targetAt σ st v a.store t h rty = true) (kept : InputsKept st t.cond) {q : Place}
    (leads : throughPlace σ st v a.store ref t path = some q) {u : Owned} (got : a.store.get? q = some (.owned u))
    (based : VersionTyped st v t.root) {ty : σ.Ty} {selection : RefSelection} {reads : List RefRead}
    (all_ : st.refReads ref path (some m) = some (ty, selection, reads)) (whole : st.refReads ref path = none)
    (typed : σ.typed u ty = true) {z : Int} (value : σ.measure ty m u = some z) :
    ∃ n V, n ∈ (st.readMeasuredThrough x ref path m).nodes ∧
      n.name = (st.readMeasuredThrough x ref path m).canon x ∧ n.ty = ty ∧
      contentIn (evalAll σ v (st.readMeasuredThrough x ref path m)) n.name = some (.owned V) ∧
      σ.typed V ty = true ∧ σ.measure ty m V = σ.measure ty m u := by
  have wf := wellFormed_iff.1 well
  obtain ⟨c, _, chosen⟩ := readTargets_selected well covers.2.2.1 one kept
  have is_ : st.readMeasuredThrough x ref path m =
      match st.nodes.find? fun n => decide (n.kind = .val (State.refReadValue selection reads)) && σ.sameTy ty n.ty with
      | some n => st.alias x n.name
      | none => st.addNode x (.val (State.refReadValue selection reads)) ty := by
    unfold State.readMeasuredThrough
    rw [whole, all_]
    rfl
  obtain ⟨n, mem, called, ofType, kind⟩ : ∃ n ∈ (st.readMeasuredThrough x ref path m).nodes,
      n.name = (st.readMeasuredThrough x ref path m).canon x ∧ n.ty = ty ∧
        n.kind = .val (State.refReadValue selection reads) := by
    rw [is_]
    split
    · next n found =>
      have alike := List.find?_some found
      simp only [Bool.and_eq_true, decide_eq_true_eq] at alike
      have mem := List.mem_of_find?_eq_some found
      have other : x ≠ n.name := fun eq => by
        rw [eq, has_of_mem mem] at new
        cases new
      exact ⟨n, by rw [alias_nodes]; exact mem, (alias_canon_self new other (wf_canon well n mem)).symm,
        (laws.same_ty _ _ alike.2).symm, alike.1⟩
    · refine ⟨⟨x, .val (State.refReadValue selection reads), ty⟩, ?_, ?_, rfl, rfl⟩
      · rw [addNode_nodes _ _ _ _ new]
        exact List.mem_cons_self
      · rw [addNode_canon]
        exact (canon_unaliased free).symm
  obtain ⟨r, listed, target, only⟩ := reads_chosen all_ chosen
  obtain ⟨_, each⟩ := refReads_parts all_
  obtain ⟨origin, read⟩ := each r listed
  rw [target] at read
  have inside : t ∈ (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) := by
    rw [one]
    exact List.mem_singleton_self t
  have ok := targetsOf_ok wf _ _ t (List.mem_filter.1 inside).1
  obtain ⟨V, content, alike⟩ := target_held laws well runs covers (t := t) (c := c) (fun y listed => by
      rcases List.mem_append.1 listed with listed | listed
      · exact ok.path y listed
      · exact ok.operands y listed) held refers resolves
    leads got (fun k is_ => by
      cases is_
      exact ⟨based, z, value⟩) read
  obtain ⟨typedX, sameX⟩ : σ.typed V ty = true ∧ σ.measure ty m V = σ.measure ty m u := by
    rcases alike with rfl | ⟨typedX, _, is_, sameX⟩
    · exact ⟨typed, rfl⟩
    · cases is_
      exact ⟨typedX, sameX⟩
  refine ⟨n, V, mem, called, ofType, ?_, typedX, sameX⟩
  refine (holds1_of_node wellW mem kind ?_ (by rw [ofType]; exact inTypeRange_of_typed laws typedX)).content
  have reads_ := refReadValue_reads (refReads_ok laws wf all_) kind
  rw [nodeContent_congr v n (fun y inside => content_cases v well wellW named.spec.sub (.inl (reads_ y inside)))
    (fun y inside => tyOf_cases well wellW named.spec.sub (.inl (reads_ y inside))), refReadValue_content kind only]
  exact content

/-- A measure of the place a reference leads to is taken and names the measure of what
the store holds there, as `found_through_read` takes the read of the place. -/
theorem through_measure_taken (laws : StateLaws σ)
    (counts : ∀ z : Int, inTypeRange σ (.owned (.int 64 false z)) (σ.int 64 false) = true →
      σ.typed (.int 64 false z) (σ.int 64 false) = true)
    {st : State σ} (well : st.WellFormed = true) (runs : RunsListed σ st)
    {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v) {name ref m : String} {path : SPath}
    (formed : (Act.measureThrough name ref path m : Act σ).formedIn st = true) (valid : referenceValid st a v ref = true)
    {h : Held} {rty : σ.Ty} (held : contentIn (evalAll σ v st) (st.canon ref) = some h)
    (refers : (st.tyOf (st.canon ref)).bind σ.referent = some rty) (selected : SelectedSource σ st v a.store ref h rty)
    (kept : TargetKept σ st v ref) {q : Place}
    (place : ∃ t, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] ∧
      throughPlace σ st v a.store ref t path = some q)
    {u : Owned} (got : a.store.get? q = some (.owned u))
    (based : ∀ t, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] →
      VersionTyped st v t.root)
    (fits : ∀ ty, pathTy σ rty (path.canonical st.canon) = some ty → σ.typed u ty = true ∧ σ.hasMeasure ty m = true) :
    ActTaken σ st v a a (.measureThrough name ref path m) ∧
      ∃ ty z, pathTy σ rty (path.canonical st.canon) = some ty ∧ σ.measure ty m u = some z ∧
        contentIn (evalAll σ v (st.perform (.measureThrough name ref path m)))
          ((st.perform (.measureThrough name ref path m)).canon name) = some (.owned (.int 64 false z)) ∧
        (st.perform (.measureThrough name ref path m)).isVal
          ((st.perform (.measureThrough name ref path m)).canon name) = true := by
  have next : ((st.readMeasuredThrough (st.measuredName name) ref path m).measureOf name (st.measuredName name) m).WellFormed =
      true := (StateProof.ValueActs.perform_wf transfersExtend laws well formed).2
  have formed' := formed
  simp only [Act.formedIn, Bool.and_eq_true] at formed'
  obtain ⟨⟨fresh, some_⟩, known⟩ := formed'
  obtain ⟨⟨ty, selection, reads⟩, all_⟩ := Option.isSome_iff_exists.1 some_
  have wf := wellFormed_iff.1 well
  have xfresh := measured_fresh laws st name
  obtain ⟨xname, apart⟩ := measuredName_apart laws st name
  have named := readMeasuredThrough_named laws (readable_of_wf well) xname.new xname.free (measuredName_ne_entry st name)
    ref path m
  have wellW : (st.readMeasuredThrough (st.measuredName name) ref path m).WellFormed = true :=
    (readMeasuredThrough_wf laws wf (ref := ref) (path := path) xname m).2.wellFormed
  have type : pathTy σ rty (path.canonical st.canon) = some ty := by
    obtain ⟨⟨rty', refers', type⟩, _⟩ := refReads_parts all_
    rw [refers] at refers'
    cases refers'
    exact type
  obtain ⟨typed, measured⟩ := fits ty type
  obtain ⟨z, value, _⟩ := laws.measure_present ty m u typed measured
  -- The read finds the one selected target.
  have selected' := selected
  obtain ⟨t, one, resolves⟩ := selected'
  obtain ⟨c, _, chosen⟩ := readTargets_selected well covers.2.2.1 one (kept t one)
  obtain ⟨n, V, mem, called, ofType, content, typedV, same⟩ :
      ∃ n V, n ∈ (st.readMeasuredThrough (st.measuredName name) ref path m).nodes ∧
        n.name = (st.readMeasuredThrough (st.measuredName name) ref path m).canon (st.measuredName name) ∧ n.ty = ty ∧
        contentIn (evalAll σ v (st.readMeasuredThrough (st.measuredName name) ref path m)) n.name = some (.owned V) ∧
        σ.typed V ty = true ∧ σ.measure ty m V = σ.measure ty m u := by
    cases whole : st.refReads ref path with
    | some all =>
      obtain ⟨ty', selection', reads'⟩ := all
      have is_ : st.readMeasuredThrough (st.measuredName name) ref path m =
          st.readThrough (st.measuredName name) ref path := by
        unfold State.readMeasuredThrough
        rw [whole]
        rfl
      have readFormed : (Act.readThrough (st.measuredName name) ref path : Act σ).formedIn st = true := by
        simp only [Act.formedIn, Bool.and_eq_true]
        exact ⟨⟨xfresh, by rw [whole]; rfl⟩, known⟩
      obtain ⟨_, content, isVal⟩ := found_through_read laws well runs covers readFormed valid held refers selected kept
        place got (fun ty type => (fits ty type).1)
      have type' : ty' = ty := by
        obtain ⟨⟨rty', refers', type'⟩, _⟩ := refReads_parts whole
        rw [refers] at refers'
        cases refers'
        rw [type] at type'
        exact (Option.some.inj type').symm
      subst type'
      have ofType := DescribeProof.RootTypes.valueTy_readThrough laws wf xname whole
      obtain ⟨n, _, node, _⟩ := isVal_iff.1 isVal
      obtain ⟨mem, called⟩ := node?_mem node
      rw [is_]
      refine ⟨n, u, mem, called, ?_, by rw [called]; exact content, typed, rfl⟩
      unfold valueTy State.tyOf at ofType
      have node : (st.readThrough (st.measuredName name) ref path).node?
        ((st.readThrough (st.measuredName name) ref path).canon (st.measuredName name)) = some n := node
      rw [node] at ofType
      exact Option.some.inj ofType
    | none =>
      exact through_private laws well runs covers xname.new xname.free named wellW held refers one resolves (kept t one)
        (by
          obtain ⟨t', one', leads⟩ := place
          rw [one] at one'
          cases one'
          exact leads) got (based t one) all_ whole typed value
  subst ofType
  obtain ⟨nodes, source, z', value', content', isVal⟩ := measured_done laws counts wellW named
    (named.has apart (fresh_parts fresh).1) ((named.aliases name apart).trans (fresh_alias fresh)) (fresh_ne_entry fresh)
    mem called content typedV measured next
  refine ⟨⟨rfl, nodes, valid, ⟨_, chosen⟩, ?_, source⟩, n.ty, z', type, by rw [← same]; exact value', content', isVal⟩
  show (contentIn (evalAll σ v ((st.readMeasuredThrough (st.measuredName name) ref path m).measureOf name
    (st.measuredName name) m)) (((st.readMeasuredThrough (st.measuredName name) ref path m).measureOf name
    (st.measuredName name) m).canon name)).isSome = true
  rw [content']
  rfl

end FormsProof

end Kernel

module

public import Whitefoot.DescribeProof.Forms.NamesKept
public import Whitefoot.DescribeProof.HeaderCounters
public import Whitefoot.StateProof.Header.Binder
public import Whitefoot.StateProof.Measures

/-!
# The roots a transfer leaves (part L8, #2010)

A transfer other than a declaration, the entry of an atomic statement and the
end of a scope adds no root, but for two kinds that hold a value of their own
and stand for no referent: a named constant's, and a loop's counter. It also
leaves the observed referents as they were (`RootsFrom`). So what holds of
each root of a state, and of every place at which no referent can be, holds of
each root after the transfer.

- `act_from`: each such act.
- `header_from`, `call_from`, `invariant_from`, `measures_from`, `join_from`:
  the other transfers, a join from each input its basis does not leave out.
- `OneEach`: a state lists each root once, which these keep; `join_once` for a
  join of any inputs.
- `atomic_from`: the entry of an atomic statement, whose object's state is a
  root and no referent.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof.RootsMade

open StateProof StateProof.Growing StateProof.Extend StateProof.ValueActs StateProof.CallReads

variable {σ : StateSetting}

/-- The state gives the root a version. -/
def HasRoot (st : State σ) (r : String) : Prop := ∃ ver, (r, ver) ∈ st.roots

/-- The root stands for no referent, and the state observes none there. -/
def ValueRoot (st : State σ) (r : String) : Prop := referentBinding r = none ∧ st.known.lookup r = none

/-- `T` observes the referents `S` does, and each root of `T` is one of `S` or
stands for no referent. -/
structure RootsWithin (S T : State σ) : Prop where
  known : T.known = S.known
  roots : ∀ r, HasRoot T r → HasRoot S r ∨ ValueRoot S r

/-- No root is listed twice, so each has one version. -/
def OneEach (st : State σ) : Prop := (st.roots.map (·.1)).Nodup

/-- `T` has the roots `RootsWithin` says, and lists none twice where `S` does not. -/
structure RootsFrom (S T : State σ) : Prop extends RootsWithin S T where
  once : OneEach S → OneEach T

theorem hasRoot_of {st : State σ} {r ver : String} (h : st.rootVer r = some ver) : HasRoot st r :=
  ⟨ver, mem_of_lookup _ h⟩

theorem lookup_off {β : Type} {y : String} : ∀ (l : List (String × β)), (∀ p ∈ l, p.1 ≠ y) → l.lookup y = none
  | [], _ => rfl
  | (k, u) :: l, off => by
    have ne : (y == k) = false := beq_eq_false_iff_ne.2 fun e => off (k, u) List.mem_cons_self e.symm
    rw [List.lookup_cons, ne]
    exact lookup_off l fun p mem => off p (List.mem_cons_of_mem _ mem)

/-! ## What a state is made larger by -/

theorem RootsFrom.refl (S : State σ) : RootsFrom S S := ⟨⟨rfl, fun _ h => .inl h⟩, id⟩

theorem RootsWithin.trans {S T U : State σ} (h : RootsWithin S T) (h' : RootsWithin T U) : RootsWithin S U :=
  ⟨h'.known.trans h.known, fun r has => by
    rcases h'.roots r has with old | ⟨own, off⟩
    · exact h.roots r old
    · exact .inr ⟨own, by rw [← h.known]; exact off⟩⟩

theorem RootsFrom.trans {S T U : State σ} (h : RootsFrom S T) (h' : RootsFrom T U) : RootsFrom S U :=
  ⟨h.toRootsWithin.trans h'.toRootsWithin, fun one => h'.once (h.once one)⟩

theorem from_same {S T : State σ} (known : T.known = S.known) (roots : T.roots = S.roots) : RootsFrom S T :=
  ⟨⟨known, fun _ ⟨ver, mem⟩ => .inl ⟨ver, by rw [← roots]; exact mem⟩⟩, fun one => by
    unfold OneEach
    rw [roots]
    exact one⟩

theorem OneEach.filter {l : List (String × String)} (one : (l.map (·.1)).Nodup) (p : String × String → Bool) :
    ((l.filter p).map (·.1)).Nodup :=
  List.Pairwise.sublist (List.filter_sublist.map _) one

/-- A root that takes a version is listed once. -/
theorem OneEach.setRoot {st : State σ} (one : OneEach st) (r ver : String) : OneEach (st.setRoot r ver) := by
  show (((r, ver) :: st.roots.filter (·.1 != r)).map (·.1)).Nodup
  rw [List.map_cons, List.nodup_cons]
  refine ⟨fun mem => ?_, OneEach.filter one _⟩
  obtain ⟨x, hx, eq⟩ := List.mem_map.1 mem
  exact bne_iff_ne.1 (List.mem_filter.1 hx).2 eq

theorem from_quiet {S T : State σ} (h : Quiet S T) : RootsFrom S T := from_same h.known h.roots

theorem from_grows {S T : State σ} (h : JoinStages.Grows S T) : RootsFrom S T := from_same h.known h.roots

/-- A root that is one of `S`, or stands for no referent, takes a version. -/
theorem RootsFrom.setRoot {S T : State σ} (h : RootsFrom S T) {r : String} (ver : String)
    (ok : HasRoot S r ∨ ValueRoot S r) : RootsFrom S (T.setRoot r ver) :=
  ⟨⟨h.known, fun x ⟨v, mem⟩ => by
    rcases Iterations.setRoot_mem mem with eq | ⟨old, _⟩
    · cases eq
      exact ok
    · exact h.roots x ⟨v, old⟩⟩, fun one => (h.once one).setRoot r ver⟩

theorem addNode_from (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) :
    RootsFrom st (st.addNode name k ty) :=
  from_same (addNode_known st name k ty) (addNode_roots st name k ty)

theorem addValue_from (st : State σ) (name : String) (sv : SVal) (ty : σ.Ty) :
    RootsFrom st (st.addValue name sv ty) :=
  from_same (addValue_known st name sv ty) (addValue_roots st name sv ty)

theorem names_from (st : State σ) (names : List (String × String)) : RootsFrom st { st with names := names } :=
  from_same rfl rfl

theorem addFact_from (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource)
    (route : Option (String × String)) : RootsFrom st (st.addFact id c s src route) := by
  unfold State.addFact
  split
  · exact .refl st
  · exact from_same rfl rfl

theorem addRead_from (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource)
    (route : Option (String × String)) : RootsFrom st (st.addRead id c s src route) := by
  unfold State.addRead
  split
  · exact addFact_from _ _ _ _ _ _
  · exact .refl st

theorem foldl_from {α : Type} {g : State σ → α → State σ} (each : ∀ s a, RootsFrom s (g s a)) :
    ∀ (l : List α) (s : State σ), RootsFrom s (l.foldl g s)
  | [], s => .refl s
  | a :: l, s => by
    rw [List.foldl_cons]
    exact (each s a).trans (foldl_from each l (g s a))

theorem addTypeFacts_from (st : State σ) (site x : String) (ty : σ.Ty) :
    RootsFrom st (st.addTypeFacts site x ty) := by
  unfold State.addTypeFacts
  refine foldl_from (fun s a => ?_) _ _
  obtain ⟨t, i⟩ := a
  exact addFact_from _ _ _ _ _ _

theorem alias_from (st : State σ) (name x : String) : RootsFrom st (st.alias name x) := by
  unfold State.alias
  split
  · exact .refl st
  · exact from_same rfl rfl

theorem readInto_from (st : State σ) (name root : String) (path : SPath) :
    RootsFrom st (st.readInto name root path) := by
  unfold State.readInto
  split
  · split
    · rw [readVer_eq]
      split
      · exact .refl st
      · split
        · exact (alias_from st _ _).trans (addTypeFacts_from _ _ _ _)
        · exact addValue_from _ _ _ _
    · split
      · exact addValue_from _ _ _ _
      · exact .refl st
  · exact .refl st

/-! ## Acts -/

theorem write_from (st : State σ) (root : String) (place : SPath) (w : WriteKind) (ver : String) :
    RootsFrom st (st.write root place w ver) := by
  unfold State.write
  split
  · next old found =>
    split
    · exact (addNode_from _ _ _ _).setRoot _ (.inl (hasRoot_of found))
    · exact .refl st
  · exact .refl st

theorem writeThrough_from (st : State σ) (ref : String) (targets : List RefTarget) (place : SPath)
    (w : WriteKind) (ver : String) (region : State.ThroughSource) :
    RootsFrom st (st.writeThrough ref targets place w ver region) := by
  unfold State.writeThrough
  refine foldl_from (fun s a => ?_) _ _
  obtain ⟨t, i⟩ := a
  dsimp only
  split
  · next old found =>
    split
    · exact ((addNode_from _ _ _ _).trans (addNode_from _ _ _ _)).setRoot _ (.inl (hasRoot_of found))
    · exact .refl s
  · exact .refl s

/-- The root of a named constant stands for no referent. -/
theorem constRoot_own (laws : StateLaws σ) {k : String} (named : (σ.constant k).isSome = true) :
    referentBinding (State.constRootName k) = none := by
  have off : '^' ∉ k.toList := fun mem => laws.const_names k named '^' mem (by decide)
  have split_ : (State.constRootName k).toList.reverse = k.toList.reverse ++ "const ".toList.reverse := by
    unfold State.constRootName
    rw [String.toList_append, List.reverse_append]
  unfold referentBinding
  rw [split_]
  cases back : k.toList.reverse with
  | nil => rfl
  | cons c rest =>
    have ne : c ≠ '^' := by
      rintro rfl
      exact off (List.mem_reverse.1 (by rw [back]; exact List.mem_cons_self))
    rw [List.cons_append]
    split
    · next eq =>
      injection eq with one _
      exact absurd one ne
    · rfl

/-- A root the state has no version at entry of is no observed referent. -/
theorem known_off {st : State σ} (wf : st.WellFormed = true) {r : String} (none_ : st.has (entryVerName r) = false) :
    st.known.lookup r = none :=
  lookup_off _ fun e mem same => by
    have here := has_of_isVer (wf_known wf e mem).1
    rw [same, none_] at here
    cases here

theorem constRead_from (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {name k : String}
    (formed : st.constantFormed k = true) : RootsFrom st (st.constRead name k) := by
  obtain ⟨ty, folded, named, _, none_, _⟩ := constantFormed_spec formed
  have value : ValueRoot st (State.constRootName k) :=
    ⟨constRoot_own laws (by rw [named]; rfl), known_off wf none_⟩
  have rooted : RootsFrom st (st.constRoot k) := by
    unfold State.constRoot
    dsimp only
    split
    · exact (addNode_from _ _ _ _).setRoot _ (.inr value)
    · exact .refl st
  unfold State.constRead
  dsimp only
  have read := rooted.trans (readInto_from (st.constRoot k) name (State.constRootName k) [])
  split
  · exact (read.trans (addFact_from _ _ _ _ _ _)).trans (addFact_from _ _ _ _ _ _)
  · exact read

theorem arm_from (st : State σ) (s : String) (arms : List ArmPattern) (k : Nat) (site : String) :
    RootsFrom st (st.arm s arms k site) := by
  unfold State.arm
  dsimp only
  split
  · exact addFact_from _ _ _ _ _ _
  · exact addFact_from _ _ _ _ _ _
  · refine foldl_from (fun s a => ?_) _ _
    obtain ⟨p, i⟩ := a
    dsimp only
    split
    · exact addFact_from _ _ _ _ _ _
    · exact addFact_from _ _ _ _ _ _
    · exact .refl s
  · exact .refl st

theorem binderEdge_from (laws : StateLaws σ) {st : State σ} (w : WF st) (x upper : String) (inside : Bool)
    (site : String) : RootsFrom st (st.binderEdge x upper inside site) := by
  have read : RootsFrom st (st.valuesFor [x, upper] (fun _ => none) (some [])).1 :=
    from_quiet (valuesFor_inv laws w [x, upper] (fun _ => none) (some [])).quiet
  unfold State.binderEdge
  dsimp only
  split
  · exact read.trans (addFact_from _ _ _ _ _ _)
  · exact read

/-- Whether the roots of the state are those before the act. A declaration and
the entry of an atomic statement place a new one, and a scope's end takes one
away. -/
def keepsRoots : Act σ → Bool
  | .declare .. | .atomic .. | .leave .. => false
  | _ => true

theorem act_from (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {act : Act σ}
    (formed : act.formedIn st = true) (keeps : keepsRoots act = true) : RootsFrom st (st.perform act) := by
  have w := wellFormed_iff.1 wf
  cases act with
  | lit name v ty => exact addValue_from _ _ _ _
  | read name root path =>
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact from_quiet (readPlace_wf laws w (root := root) (fresh_name formed.1.1)
      (subscripts_has (capturePath_subscripts formed.1.2))).quiet
  | readThrough name ref path =>
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact from_quiet (readThrough_wf laws w (fresh_name formed.1.1)).1
  | row name r args ty =>
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact from_quiet (applyRow_wf laws w (fresh_name formed.1.1) (List.all_eq_true.1 formed.1.2) formed.2).1
  | construct name tag fields ty => exact addValue_from _ _ _ _
  | measureThrough name ref path m =>
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    have hn := fresh_name formed.1.1
    have hy : VersionName st (st.measuredName name) :=
      versionName_unused laws st [name] (plain_pre (pre := "measured ") ⟨by decide, by decide⟩ name)
    have hne : name ≠ st.measuredName name := fun he => (unused_apart st ("measured " ++ name) [name]).1 (by
      rw [show st.unused ("measured " ++ name) [name] = name from he.symm]
      exact List.mem_cons_self)
    have h1 := readMeasuredThrough_wf laws w (ref := ref) (path := path) hy m
    have N := readMeasuredThrough_named laws (readable_of_wf w.wellFormed) hy.new hy.free
      (measuredName_ne_entry st name) ref path m
    refine from_quiet (h1.trans (measureOf_wf laws h1.2 m
      ⟨N.has hne hn.new, (N.aliases name hne).trans hn.free, hn.noConst, hn.notRead⟩ fun hx => ?_)).1
    rcases N.value with h | ⟨n, hnm, he, sv, hk⟩
    · obtain ⟨n, hnm, he⟩ := node_of_has hx
      exact absurd he (h n hnm)
    · rw [← he]
      exact h1.2.isVal_of_kind hnm hk
  | measureAt name root path m =>
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    have hn := fresh_name formed.1.1
    have hy : VersionName st (st.measuredName name) :=
      versionName_unused laws st [name] (plain_pre (pre := "measured ") ⟨by decide, by decide⟩ name)
    have hne : name ≠ st.measuredName name := fun he => (unused_apart st ("measured " ++ name) [name]).1 (by
      rw [show st.unused ("measured " ++ name) [name] = name from he.symm]
      exact List.mem_cons_self)
    have h1 := readMeasured_wf laws w (root := root) hy (subscripts_has (capturePath_subscripts formed.1.2)) m
    have N := readMeasured_named laws (readable_of_wf w.wellFormed) hy.new hy.free (measuredName_ne_entry st name)
      root path m
    refine from_quiet (h1.trans (measureOf_wf laws h1.2 m
      ⟨N.has hne hn.new, (N.aliases name hne).trans hn.free, hn.noConst, hn.notRead⟩ fun hx => ?_)).1
    rcases N.value with h | ⟨n, hnm, he, sv, hk⟩
    · obtain ⟨n, hnm, he⟩ := node_of_has hx
      exact absurd he (h n hnm)
    · rw [← he]
      exact h1.2.isVal_of_kind hnm hk
  | lengthOf name ref =>
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    have hn := fresh_name formed.1.1.1.1
    exact from_quiet (addSame_wf w (sv := .extent (st.canon ref)) (ty := σ.int 64 false) hn
      (hn.node (fun y hy => by
        have hy' : y ∈ [st.canon ref] := hy
        rw [List.mem_singleton.1 hy']
        exact has_of_isVal formed.1.1.1.2) rfl)).quiet
  | constant name k =>
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact constRead_from laws wf formed.2
  | own name ty => exact addValue_from _ _ _ _
  | form name root path ty extent =>
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    refine from_quiet (formRef_wf laws w (fresh_name formed.1.1) formed.1.2 fun e he => ?_).1
    have h := formed.2.1
    subst he
    exact termReads_ok h
  | formRange name len root path ty sel e =>
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩ := formed
    unfold State.referenceRange at h4
    rw [Bool.and_eq_true] at h4
    exact from_quiet (formRange_wf w (fresh_name h1) (fresh_name h2) (bne_iff_ne.1 h3) h4.1 h5 (termReads_ok h6)).1
  | refPart name ref path ty =>
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact from_quiet (refPart_wf w (fresh_name formed.1.1.1.1.1) formed.1.1.1.1.2 formed.1.1.1.2).1
  | slice name len ref mode lo hi ty e =>
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩, _⟩, _⟩ := formed
    exact from_quiet (slice_wf w (fresh_name h1) (fresh_name h2) (bne_iff_ne.1 h3) h4
      (List.all_eq_true.1 h5 lo List.mem_cons_self)
      (List.all_eq_true.1 h5 hi (List.mem_cons_of_mem _ List.mem_cons_self)) (termReads_ok h6)).1
  | entries name len map set ty e =>
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩, _⟩, _⟩, _⟩ := formed
    exact from_quiet (selectEntries_wf w (fresh_name h1) (fresh_name h2) (bne_iff_ne.1 h3) h4 h5 (termReads_ok h6)).1
  | write root place wk ver => exact write_from _ _ _ _ _
  | through ref place wk ver =>
    show RootsFrom st (st.writeThrough ref (st.targetsOf st.nodes.length ref) (place.canonical st.canon)
      (st.canonWrite wk) ver { locs := st.locationsOf })
    exact writeThrough_from st ref (st.targetsOf st.nodes.length ref) (place.canonical st.canon) (st.canonWrite wk)
      ver { locs := st.locationsOf }
  | branch c truth site => exact addFact_from _ _ _ _ _ _
  | arm s arms k site => exact arm_from _ _ _ _ _
  | binder x upper inside site => exact binderEdge_from laws w x upper inside site
  | declare x root v ver => simp [keepsRoots] at keeps
  | atomic root ver ty site => simp [keepsRoots] at keeps
  | leave root => simp [keepsRoots] at keeps

/-- The entry of an atomic statement gives the object's state a root, and
observes no referent there. -/
theorem atomic_from (st : State σ) (root ver : String) (ty : σ.Ty) (site : String) :
    (st.perform (.atomic root ver ty site)).known = st.known.filter (·.1 != root) ∧
      (∀ r, HasRoot (st.perform (.atomic root ver ty site)) r → r = root ∨ HasRoot st r ∨
        ValueRoot (st.perform (.atomic root ver ty site)) r) ∧
      (OneEach st → OneEach (st.perform (.atomic root ver ty site))) := by
  have made : RootsFrom { (st.addNode ver (.ver .base) ty).setRoot root ver with
      known := ((st.addNode ver (.ver .base) ty).setRoot root ver).known.filter (·.1 != root) }
      (st.atomicEntry root ver ty site) := by
    unfold State.atomicEntry
    dsimp only
    refine (readInto_from _ _ _ _).trans (foldl_from (fun s a => ?_) _ _)
    obtain ⟨c, i⟩ := a
    dsimp only
    split
    · exact addRead_from _ _ _ _ _ _
    · exact .refl s
  refine ⟨made.known.trans ?_, fun r has => ?_, fun one => made.once ?_⟩
  · show (st.addNode ver (.ver .base) ty).known.filter (·.1 != root) = _
    rw [addNode_known]
  · rcases made.roots r has with ⟨v, mem⟩ | new
    · have mem : (r, v) ∈ ((st.addNode ver (.ver .base) ty).setRoot root ver).roots := mem
      rcases Iterations.setRoot_mem mem with eq | ⟨old, _⟩
      · cases eq
        exact .inl rfl
      · rw [addNode_roots] at old
        exact .inr (.inl ⟨v, old⟩)
    · exact .inr (.inr ⟨new.1, (congrArg (·.lookup r) made.known).trans new.2⟩)
  · exact ((addNode_from st ver (.ver .base) ty).once one).setRoot root ver

/-! ## A loop's header -/

theorem headerBases_from (st : State σ) (h : HeaderInfo) : RootsFrom st (headerBases st h) := by
  unfold headerBases
  dsimp only
  refine RootsFrom.trans (foldl_from (fun s r => ?_) h.overlayRoots st)
    (foldl_from (fun s key => addNode_from _ _ _ _) h.indices _)
  split
  · next ev found =>
    split
    · exact (addNode_from _ _ _ _).setRoot _ (.inl (hasRoot_of found))
    · exact .refl s
  · exact .refl s

theorem headerSummaries_from (st : State σ) (h : HeaderInfo) : RootsFrom st (headerSummaries st h) := by
  unfold headerSummaries
  dsimp only
  refine (headerBases_from st h).trans (foldl_from (fun s a => ?_) h.summaries _)
  obtain ⟨r, ts⟩ := a
  dsimp only
  split
  · next ty found =>
    obtain ⟨ev, here, _⟩ := Option.bind_eq_some_iff.1 found
    exact ((foldl_from (fun s key => addNode_from _ _ _ _) _ _).trans
      ((addValue_from _ _ _ _).trans (addNode_from _ _ _ _))).setRoot _ (.inl (hasRoot_of here))
  · exact .refl s

theorem headerValues_from (laws : StateLaws σ) (derives : State σ → Obligation → Bool) {st : State σ}
    {h : HeaderInfo} (w : WF st) (ok : HeaderOk h st) (own : HeaderCounters.OwnCounter h) :
    RootsFrom st (headerValues σ derives st h) := by
  have made := headerSummaries_made laws w ok
  unfold headerValues
  dsimp only
  have base := headerSummaries_from st h
  split
  · next b counted =>
    have value : ValueRoot st b.root := ⟨own b counted, lookup_off _ (ok.binder b counted)⟩
    have read : RootsFrom st ((headerSummaries st h).valuesFor [b.lower, b.upper] (fun _ => none) (some [])).1 :=
      base.trans (from_quiet (valuesFor_inv laws made.wf [b.lower, b.upper] (fun _ => none) (some [])).quiet)
    split
    · split
      · next ty _ =>
        have placed := ((read.trans (addValue_from _ b.value .own ty)).trans
          (addNode_from _ b.ver (.ver (.value b.value)) ty)).setRoot (r := b.root) b.ver (.inr value)
        have named := fun names => placed.trans (names_from _ names)
        split
        · exact ((named _).trans (addFact_from _ _ _ _ _ _)).trans (addFact_from _ _ _ _ _ _)
        · exact (named _).trans (addFact_from _ _ _ _ _ _)
      · exact read
    · exact read
  · exact base

theorem header_quiet (laws : StateLaws σ) (derives : State σ → Obligation → Bool) {h : HeaderInfo} {st : State σ}
    (wf : WF (headerValues σ derives st h)) : Quiet (headerValues σ derives st h) (header σ derives st h) := by
  unfold header
  dsimp only
  split
  · have inv := valuesFor_inv laws wf ((h.invariants.map HeaderInvariant.stated).flatMap Stated.names).eraseDups
      (fun _ => none) (some ((h.invariants.map HeaderInvariant.stated).flatMap Stated.readUses))
    generalize (headerValues σ derives st h).valuesFor
      ((h.invariants.map HeaderInvariant.stated).flatMap Stated.names).eraseDups (fun _ => none)
      (some ((h.invariants.map HeaderInvariant.stated).flatMap Stated.readUses)) = R at inv ⊢
    obtain ⟨s, m⟩ := R
    dsimp only
    have facts : ∀ {T : State σ}, FactsWF s T → Quiet (headerValues σ derives st h) T :=
      fun f => inv.quiet.trans f.1.quiet
    refine facts (factsWF_foldl inv.wf _ fun t _ wt a _ => ?_)
    obtain ⟨c, i⟩ := a
    exact addMapped_wf wt _ _ _ _ none (Or.inl rfl)
  · exact Quiet.refl _

theorem header_from (laws : StateLaws σ) (derives : State σ → Obligation → Bool) {st : State σ} {h : HeaderInfo}
    {nexts : List (State σ)} (wf : st.WellFormed = true) (formed : h.formedIn st nexts = true)
    (own : HeaderCounters.OwnCounter h) : RootsFrom st (header σ derives st h) := by
  have w := wellFormed_iff.1 wf
  have ok := headerOk_of formed
  exact (headerValues_from laws derives w ok own).trans
    (from_quiet (header_quiet laws derives (headerValues_wf laws derives w ok).2))

/-! ## A call, an invariant statement, and the reads of measures -/

theorem callValued_from (st : State σ) (info : CallInfo σ) : RootsFrom st (callValued σ st info) := by
  have written : RootsFrom st (callWritten σ st info) := by
    unfold callWritten
    dsimp only
    refine foldl_from (fun s a => ?_) _ _
    obtain ⟨⟨r, row⟩, i⟩ := a
    exact writeThrough_from _ _ _ _ _ _ _
  unfold callValued
  split
  · dsimp only
    refine written.trans (foldl_from (fun s x => ?_) _ _)
    unfold storedStep
    split
    · next old found =>
      split
      · exact (addNode_from _ _ _ _).setRoot _ (.inl (hasRoot_of found))
      · exact .refl s
    · exact .refl s
  · exact written

theorem callReadMap_from (laws : StateLaws σ) {st : State σ} (w : WF st) {info : CallInfo σ}
    (hf : CallFormed info st) : RootsFrom st (callReadMap σ st info).1 := by
  have h1 := callValued_inv laws w hf
  have valued := callValued_from st info
  have hv := callResult_has w hf
  have hk : ∀ T : State σ, kindOk T ⟨info.result, .val (callResult σ st info), info.resultTy⟩ = true := by
    intro T
    unfold callResult
    split <;> rfl
  unfold callReadMap
  dsimp only
  generalize callValued σ st info = T at h1 valued ⊢
  generalize callResult σ st info = sv at hv hk ⊢
  have hn := fresh_name hf.formed.fresh
  have h2 := addValue_wf h1.wf (name := info.result) (sv := sv) (ty := info.resultTy) fun _ =>
    ⟨by rw [h1.rooted.aliases]; exact hn.free, hn.noConst, fun y hy => h1.rooted.adds.kept.has (hv y hy), hk T,
      readNamed_of_not_v hn.notRead⟩
  have grown := valued.trans (addValue_from T info.result sv info.resultTy)
  generalize T.addValue info.result sv info.resultTy = U at h2 grown ⊢
  have hU : NodesKept st U := (h1.rooted.adds.trans h2.1.adds).kept
  refine grown.trans (from_quiet (MapInv.quiet (foldl_inv (MapInv U) info.refs (fun acc a ha h => ?_) _
    (MapInv.start h2.2 rfl))))
  obtain ⟨s, m⟩ := acc
  obtain ⟨p, r⟩ := a
  have hr : st.has (st.canon r) = true := has_of_isVal (ref_readsVal hf p r ha)
  have hs : NodesKept st s := fun x n hx => h.quiet.adds.kept x n (hU x n hx)
  dsimp only
  split
  · exact h
  · split
    · next t ht =>
      refine mapSelections_inv laws h ((singleTarget_ok w ht).mono hs) (hs.has hr) _ _ false fun _ => ⟨?_, ?_⟩
      · exact prefixed_plain hf.formed.site (exitName_prefixed info.site p)
      · intro e he
        obtain ⟨ov, _, hov⟩ := Option.map_eq_some_iff.1 he
        rw [← hov]
        exact prefixed_plain hf.formed.site (entryName_prefixed info.site p)
    · exact mapAlternatives_inv laws h p (hs.has hr) st.rootVer

theorem call_from (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {info : CallInfo σ}
    (formed : info.formedIn st = true) : RootsFrom st (callContinuation σ st info) := by
  have w := wellFormed_iff.1 wf
  have h := callReadMap_inv laws w (callFormed_of formed)
  have read := callReadMap_from laws w (callFormed_of formed)
  unfold callContinuation
  generalize callReadMap σ st info = r at h read ⊢
  obtain ⟨T, m⟩ := r
  dsimp only at h read ⊢
  have h1 := factsWF_foldl h.2 info.contract.ensures.zipIdx
    (g := fun (st : State σ) ((e, k) : Ensures × Nat) =>
      let (body, tag) := e.atResult info.contract.result
      st.addMapped s!"{info.site} postcondition {k}" body m .call (tag.map fun v => (info.result, v)))
    fun s _ ws a _ => by
      obtain ⟨e, k⟩ := a
      dsimp only
      generalize e.atResult info.contract.result = q
      obtain ⟨body, tag⟩ := q
      exact addMapped_wf ws _ _ _ _ _ (Or.inr rfl)
  exact (read.trans (from_quiet h1.1.quiet)).trans (from_quiet (factsWF_foldl h1.2 _ fun s _ ws a _ => by
    obtain ⟨c, k⟩ := a
    exact addMapped_wf ws _ _ _ _ none (Or.inl rfl)).1.quiet)

theorem invariant_from (laws : StateLaws σ) (derives : State σ → Obligation → Bool) {st : State σ}
    (wf : st.WellFormed = true) (inv : LocalInvariant) (site : String) :
    RootsFrom st (st.localInvariant derives inv site) := by
  unfold State.localInvariant
  split
  · dsimp only
    have read := valuesFor_inv laws (wellFormed_iff.1 wf) (Stated.rel inv.rel).names (fun _ => none)
      (some (Stated.rel inv.rel).readUses)
    generalize st.valuesFor (Stated.rel inv.rel).names (fun _ => none)
      (some (Stated.rel inv.rel).readUses) = r at read ⊢
    obtain ⟨t, m⟩ := r
    exact from_quiet (read.quiet.trans (addMapped_wf read.wf site (.rel inv.rel) m .invariant none (Or.inl rfl)).1.quiet)
  · exact .refl st

theorem measures_from (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) :
    RootsFrom st st.readMeasures :=
  from_quiet (readMeasures_more laws (wellFormed_iff.1 wf)).quiet

/-! ## A join -/

/-- A join starts from roots each listed once. -/
theorem joinBase_once {j : String} {fork : State σ} {inputs : List (State σ)} (formed : joinFormed j fork inputs = true)
    {k : Nat} {first : State σ} (among : (k, first) ∈ liveInputs σ inputs) :
    OneEach (joinBase j fork inputs (joinRemaining σ inputs) (liveInputs σ inputs) first) :=
  OneEach.filter (l := first.roots) (noRepeat_iff.1 ((JoinStages.joinFormed_parts formed).rootsOnce first
    (List.mem_of_getElem? (JoinStages.mem_liveInputs among)))) _

/-- Each root of a join is listed once. -/
theorem join_once {j : String} {fork : State σ} {inputs : List (State σ)} (formed : joinFormed j fork inputs = true) :
    OneEach (join σ j fork inputs) := by
  obtain ⟨_, first, among, stages⟩ := JoinStages.join_stages (j := j) (fork := fork) (inputs := inputs)
    (JoinStages.joinFormed_parts formed).nonempty
  have versions : OneEach (JoinStages.versionsOf j fork inputs first) := by
    unfold JoinStages.versionsOf joinVersions
    refine foldl_inv OneEach _ (fun t e _ h => ?_) _ (joinBase_once formed among)
    unfold joinVersion
    split
    · exact ((addNode_from _ _ _ _).once h).setRoot _ _
    · exact h
  have placed : OneEach (JoinStages.placesOf j fork inputs first).1 :=
    (from_grows (JoinStages.joinPlaces_grows j fork _ _ _).1).once versions
  have whole : OneEach (joinWhole σ j fork inputs) := by
    rw [stages]
    split
    · exact placed
    · exact (from_grows (JoinStages.joinBounds_grows j fork _ _ _ _)).once placed
  exact (foldl_from (fun s ver => from_grows (JoinStages.verParts_grows fork _ s ver)) _ _).once whole

/-- The roots of a join are roots of each input its basis does not leave out,
and it observes the referents each input does. -/
theorem join_from (laws : StateLaws σ) {j : String} {fork : State σ} {inputs : List (State σ)}
    (formed : joinFormed j fork inputs = true) (wf : ∀ s ∈ inputs, s.WellFormed = true) {i : Nat} {s : State σ}
    (input : inputs[i]? = some s) (possible : basisContradictory σ s = false) :
    RootsFrom s (join σ j fork inputs) := by
  have live : (i, s) ∈ liveInputs σ inputs := mem_live input (.inl possible)
  have wf' : ∀ t ∈ inputs, WF t := fun t mem => wellFormed_iff.1 (wf t mem)
  have known : s.known = fork.known := (inputs_of laws formed wf').known s (List.mem_of_getElem? input)
  obtain ⟨k, first, among, stages⟩ := JoinStages.join_stages (j := j) (fork := fork) (inputs := inputs)
    fun none_ => by rw [none_] at input; cases input
  have common : ∀ e ∈ commonRoots (liveInputs σ inputs) first, HasRoot s e.1 := by
    intro e mem
    have all := List.all_eq_true.1 (List.mem_filter.1 mem).2 (i, s) live
    have here : (s.roots.lookup e.1).isSome = true := all
    obtain ⟨u, found⟩ := Option.isSome_iff_exists.1 here
    exact ⟨u, mem_of_lookup _ found⟩
  have base : RootsFrom s (joinBase j fork inputs (joinRemaining σ inputs) (liveInputs σ inputs) first) :=
    ⟨⟨known.symm, fun r ⟨v, mem⟩ => .inl (common (r, v) mem)⟩, fun _ => joinBase_once formed among⟩
  have versions : RootsFrom s (JoinStages.versionsOf j fork inputs first) := by
    unfold JoinStages.versionsOf joinVersions
    refine foldl_inv (RootsFrom s) _ (fun t e mem h => ?_) _ base
    unfold joinVersion
    split
    · exact (h.trans (addNode_from _ _ _ _)).setRoot _ (.inl (common e (List.mem_filter.1 mem).1))
    · exact h
  have placed : RootsFrom s (JoinStages.placesOf j fork inputs first).1 :=
    versions.trans (from_grows (JoinStages.joinPlaces_grows j fork _ _ _).1)
  have whole : RootsFrom s (joinWhole σ j fork inputs) := by
    rw [stages]
    split
    · exact placed
    · exact placed.trans (from_grows (JoinStages.joinBounds_grows j fork _ _ _ _))
  exact whole.trans (foldl_from (fun s ver => from_grows (JoinStages.verParts_grows fork _ s ver)) _ _)

end DescribeProof.RootsMade
end Kernel

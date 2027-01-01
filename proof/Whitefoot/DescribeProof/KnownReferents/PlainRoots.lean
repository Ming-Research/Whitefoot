module

public import Whitefoot.DescribeProof.KnownReferents.FormedRoots
public import Whitefoot.DescribeProof.KnownReferents.Transfers
public import Whitefoot.DescribeProof.ClauseReads.Joined
public import Whitefoot.DescribeProof.ClauseReads.RootsSites
public import Whitefoot.DescribeProof.Forms.Held
public import Whitefoot.DescribeProof.HeldReferences.Access
public import Whitefoot.DescribeProof.RootTypes.Proved

/-!
# No reference is to a root that holds one (part L8, #2416)

A place's reference is formed at a root whose type has no referent
(`formed_root`), for a reference has no part and the referent of a type is no
reference [REF-1]. So each target a state of an accepted program stores is of a
binding's referent or of a root with such a type at some point (`PlainRoot`,
`plain_states`), through the headers the rounds settle as well (`part_froms`).
The entry of a function and a loop's header have only roots whose types the
source fixes, so a root that holds a reference there is none of them unless the
machine names it (`unreferred_clean`). Every other entry of the code keeps this:
a root placed since is one no reference was to (`State.placementFresh`), and no
act changes a root's type. So it holds of each state (`states_unreferred`).
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open StateProof StateProof.Growing StateProof.ValueActs
open StateProof.Extend hiding Plain
open RootTypes (Measured Want Clean Typed Gives rootTyOf_some rootTyOf_perform rootTyOf_measures rootTyOf_call
  rootTyOf_invariant constant_grows perform_wf applyAll_wf PartList entryLists part_coded part_placed
  walk_ok entry_formed base_all lookup_mem)
open _root_.Kernel.DescribeProof.Formed

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
  {sig : EntrySig σ} {settled : List (SPt × HeaderInfo)}

/-- A binding's referent, or a root with a type at some point that has no referent. -/
def PlainRoot (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (r : String) : Prop :=
  (∃ b ∈ bindingRoots f, r = referentName b) ∨
    ∃ pos phase ty, Want prm sp src f pos phase r ty ∧ σ.referent ty = none

/-! ## Where a reference is formed -/

/-- A path to a part of a root, or to a root that holds no reference, starts at a root
that holds none. -/
theorem path_root (laws : StateLaws σ) {t u : σ.Ty} {path : SPath} (h : pathTy σ t path = some u)
    (plain : σ.referent u = none) : σ.referent t = none := by
  cases refers : σ.referent t with
  | none => rfl
  | some v =>
    obtain ⟨fields, payloads, elements, _⟩ := laws.referent_no_part t v refers
    cases path with
    | nil =>
      obtain rfl : t = u := Option.some.inj h
      rw [refers] at plain
      cases plain
    | cons s rest =>
      cases s with
      | field x =>
        have h : ((σ.field t x).bind fun (_, t) => pathTy σ t rest) = some u := h
        rw [fields x] at h
        cases h
      | payload vn x =>
        have h : ((σ.payloadField t vn x).bind fun (_, t) => pathTy σ t rest) = some u := h
        rw [payloads vn x] at h
        cases h
      | index i =>
        have h : ((σ.element t).bind fun t => pathTy σ t rest) = some u := h
        rw [elements] at h
        cases h

theorem FormsIn.mono {A B : String → Prop} (le : ∀ r, A r → B r) {a : Act σ} (h : FormsIn A a) : FormsIn B a := by
  cases a with
  | form => exact le _ h
  | formRange => exact ⟨le _ h.1, h.2⟩
  | _ => exact trivial

/-- A formed act forms references to roots whose types in its state have no
referent. -/
theorem formed_root (laws : StateLaws σ) {st : State σ} {a : Act σ} (h : a.formedIn st = true) :
    FormsIn (fun r => ∃ ty, st.rootTyOf r = some ty ∧ σ.referent ty = none) a := by
  have root_ : ∀ {root : String} {path : SPath} {u : σ.Ty}, st.versionType root path = some u →
      σ.referent u = none → ∃ ty, st.rootTyOf root = some ty ∧ σ.referent ty = none := by
    intro root path u found plain
    obtain ⟨ver, t, hv, ht, hp⟩ := versionType_spec found
    exact ⟨t, rootTyOf_some hv ht, path_root laws hp plain⟩
  cases a with
  | form name root path ty extent =>
    simp only [Act.formedIn, Bool.and_eq_true] at h
    have R : st.referencePath root path ty = true := h.1.2
    unfold State.referencePath at R
    obtain ⟨u, found, same⟩ := (Option.any_eq_true _ _).1 (Bool.and_eq_true_iff.1 R).2
    exact root_ found (laws.referent_not_reference ty u (HeldReferences.sameTy_some laws same))
  | formRange name len root path ty sel e =>
    refine ⟨?_, ?_⟩
    · simp only [Act.formedIn, Bool.and_eq_true] at h
      have R : st.referenceRange root path ty = true := h.1.1.1.2
      unfold State.referenceRange at R
      obtain ⟨tc, cells, R⟩ := (Option.any_eq_true _ _).1 (Bool.and_eq_true_iff.1 R).2
      obtain ⟨el, selected, _⟩ := (Option.any_eq_true _ _).1 R
      obtain ⟨u, found, selected⟩ := Option.bind_eq_some_iff.1 selected
      refine root_ found ?_
      cases refers : σ.referent u with
      | none => rfl
      | some v =>
        rw [(laws.referent_no_part u v refers).2.2.2 tc cells] at selected
        cases selected
    · cases sel with
      | saved l => simp [Act.formedIn] at h
      | _ => exact trivial
  | _ => exact trivial

/-- So it forms them to plain roots only, where the point says what types its roots
have. -/
theorem formed_plain (laws : StateLaws σ) {st : State σ} {pos : SPos} {phase : Nat}
    (typed : Typed (Want prm sp src f pos phase) st) {a : Act σ} (h : a.formedIn st = true) :
    FormsIn (PlainRoot prm sp src f) a :=
  (formed_root laws h).mono fun r ⟨ty, found, plain⟩ => .inr ⟨pos, phase, ty, typed r ty found, plain⟩

/-! ## The code of a function -/

section Program

variable {R : Reader} {prog : SourceProgram}

/-- The roots the references of a function of the program are to. -/
abbrev RootOf (R : Reader) (prog : SourceProgram) (f : SourceFn) : String → Prop :=
  PlainRoot (R.params prog) (R.stateParams prog) (R.source prog) f

/-- Each act on a transfer of an accepted program forms references to such roots
only. -/
theorem transfer_forms (accepts : R.Accepts prog) (reads : R.Reads prog) (laws : StateLaws (R.setting prog))
    (hf : f ∈ (R.source prog).fns) {p : SPt} {st : State (R.setting prog)} {acts : List (Act (R.setting prog))}
    (mem : (p, some st, acts) ∈ (R.symbolic prog).transfers (R.derives prog)) (fn : p.fn = f.name) :
    ∀ a ∈ acts, FormsIn (RootOf R prog f) a := by
  intro a ha
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem ha
  have C := (RootTypes.coded R prog accepts reads laws hf).along p st _ pre (a :: post) mem fn rfl
  have formed := transfers_formed R prog accepts reads p st _ mem
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  exact formed_plain laws C.2 (Bool.and_eq_true_iff.1 formed.2).1

/-- A list of a function's part of the code is a transfer of the program's. -/
theorem part_transfer (hf : f ∈ (R.source prog).fns)
    {x : SPt × Option (State (R.setting prog)) × List (Act (R.setting prog))} (h : PartList R prog f x) :
    x ∈ (R.symbolic prog).transfers (R.derives prog) := by
  have starts : (R.symbolic prog).starts = (R.source prog).fns.flatMap fun f => (partOf R prog f).starts := by
    change ((R.source prog).fns.map (partOf R prog)).flatMap (·.starts) = _
    rw [List.flatMap_map]
  unfold SrcCode.transfers
  dsimp only
  rcases h with ⟨⟨q, into⟩, ht, hx⟩ | ⟨n, hn, y, hy, rfl⟩ | ⟨s, hs, rfl⟩
  · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨(q, into), ?_, ?_⟩))
    · rw [symbolic_table]
      exact List.mem_flatMap.2 ⟨f, hf, ht⟩
    · cases into <;> exact hx
  · refine List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨n, ?_, List.mem_map.2 ⟨y, hy, rfl⟩⟩))
    rw [symbolic_nexts]
    exact List.mem_flatMap.2 ⟨f, hf, hn⟩
  · refine List.mem_append_right _ (List.mem_map.2 ⟨s, ?_, rfl⟩)
    rw [starts]
    exact List.mem_flatMap.2 ⟨f, hf, hs⟩

theorem list_forms (accepts : R.Accepts prog) (reads : R.Reads prog) (laws : StateLaws (R.setting prog))
    (hf : f ∈ (R.source prog).fns) {p : SPt} {S : Option (State (R.setting prog))}
    {acts : List (Act (R.setting prog))} (h : PartList R prog f (p, S, acts)) (stated : ∃ st, S = some st) :
    ∀ a ∈ acts, FormsIn (RootOf R prog f) a := by
  obtain ⟨st, rfl⟩ := stated
  exact transfer_forms accepts reads laws hf (part_transfer hf h) ((part_coded R prog accepts reads laws hf).2 _ h).1

/-- What `Froms` says of an entry, but for what its header summarizes. -/
def ActsFrom (A : String → Prop) : Into σ SPt → Prop
  | .header _ acts _ => ∀ a ∈ acts, FormsIn A a
  | i => Froms A i

theorem ActsFrom.froms {A : String → Prop} {i : Into σ SPt} (h : ActsFrom A i)
    (sums : ∀ q acts hd, i = .header q acts hd → SumsIn A hd) : Froms A i := by
  cases i with
  | header q acts hd => exact ⟨h, sums q acts hd rfl⟩
  | _ => exact h

theorem ActsFrom.same {A : String → Prop} {i j : Into σ SPt} (same : SameActs i j) (h : ActsFrom A j) :
    ActsFrom A i := by
  cases same with
  | refl => exact h
  | header => exact h

/-- Each list of acts in a function's table forms references to such roots only. -/
theorem table_acts (accepts : R.Accepts prog) (reads : R.Reads prog) (laws : StateLaws (R.setting prog))
    (hf : f ∈ (R.source prog).fns) : ∀ t ∈ (partOf R prog f).table, ActsFrom (RootOf R prog f) t.2 := by
  rintro ⟨p, into⟩ ht
  have whole : (p, into) ∈ (R.symbolic prog).table := by
    rw [symbolic_table]
    exact List.mem_flatMap.2 ⟨f, hf, ht⟩
  have stated : ∀ q ∈ into.deps, ∃ st, stateAt (R.symbolic prog) (R.derives prog) q = some st := fun q hq =>
    accepted_stated R prog accepts reads q (table_fed R prog accepts reads _ whole q hq)
  have list : ∀ {x}, x ∈ entryLists (R.symbolic prog) (R.derives prog) into → PartList R prog f x := fun hx =>
    .inl ⟨_, ht, hx⟩
  cases into with
  | entry sig =>
    intro q hq _
    obtain ⟨_, sig', entry, _, _, tables, _⟩ := part_placed R prog accepts reads laws hf
    rw [tables] at ht
    obtain ⟨_, rfl⟩ := ClauseReads.table_entry _ _ _ f _ entry ht
    obtain ⟨sig', entry', _, names, _⟩ := reads.entry f hf
    rw [entry] at entry'
    cases entry'
    exact .inl ⟨q.1, List.mem_append_left _ (by rw [← names]; exact List.mem_map.2 ⟨q, hq, rfl⟩), rfl⟩
  | step q acts | header q acts _ | invariant q acts _ _ =>
    exact list_forms accepts reads laws hf (list (List.mem_singleton.2 rfl)) (stated q (by simp [Into.deps]))
  | join j fk ins =>
    intro x hx
    refine list_forms accepts reads laws hf (list (List.mem_map.2 ⟨x, hx, rfl⟩)) (stated x.1 ?_)
    exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨x, hx, rfl⟩)
  | continuation q before info after =>
    obtain ⟨st, here⟩ := stated q (by simp [Into.deps])
    exact ⟨list_forms accepts reads laws hf (list List.mem_cons_self) ⟨st, here⟩,
      list_forms accepts reads laws hf (list (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)))
        ⟨_, by rw [here]; rfl⟩⟩

/-- So does each list back to a header from a point of the table. -/
theorem next_acts (accepts : R.Accepts prog) (reads : R.Reads prog) (laws : StateLaws (R.setting prog))
    (hf : f ∈ (R.source prog).fns) : ∀ n ∈ (partOf R prog f).nexts, ∀ x ∈ n.2,
      (∃ i, (x.1, i) ∈ (partOf R prog f).table) → ∀ a ∈ x.2, FormsIn (RootOf R prog f) a := by
  rintro n hn x hx ⟨i, hi⟩
  obtain ⟨_, _, _, _, placed, tables, _⟩ := part_placed R prog accepts reads laws hf
  exact list_forms accepts reads laws hf (.inr (.inl ⟨n, hn, x, hx, rfl⟩)) (placed.stated _ (tables ▸ hi))

/-! ## The headers of a function -/

/-- The source gives no header a place a reference of its loop refers to. -/
theorem opened_none {q : SPos} {head : SourcePt} {edges : List (SymEdge σ)} {o : OpenHeader σ}
    (h : Kernel.headerOf prm sp src f q head edges = some o) : o.info.summaries = [] := by
  unfold Kernel.headerOf at h
  split at h
  · dsimp only at h
    split at h
    · cases h
      rfl
    · split at h
      · split at h
        · cases h
          rfl
        · cases h
      · cases h
  · cases h

theorem headers_none (entry : sp.entry f = some sig) :
    ∀ x ∈ (buildFn prm sp src f settled).headers, x.2.info.summaries = [] := by
  intro x hx
  have headers : (buildFn prm sp src f settled).headers =
      ((fnLoops prm sp src f).filterMap (fnHeaderPart prm sp src f settled)).map (·.2.2.2.2) := by
    unfold buildFn
    rw [entry]
    rfl
  rw [headers] at hx
  obtain ⟨part, hp, rfl⟩ := List.mem_map.1 hx
  obtain ⟨q, _, h⟩ := List.mem_filterMap.1 hp
  unfold fnHeaderPart headerPartOf at h
  dsimp only at h
  split at h
  · rename_i e0 vs0 entering header0 rest found
    cases o : Kernel.headerOf prm sp src f q e0.dst (liveEdges prm sp src f) with
    | none => rw [o] at h; cases h
    | some opened =>
      rw [o] at h
      simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
      subst h
      exact opened_none o
  · cases h

/-- A header of a function's code summarizes what the settled one does. -/
theorem header_sums {A : String → Prop} (entry : sp.entry f = some sig) (all : AllSums A settled) {y q : SPt}
    {acts : List (Act σ)} {h : HeaderInfo} (mem : (y, .header q acts h) ∈ (buildFn prm sp src f settled).table) :
    SumsIn A h := by
  obtain ⟨q', part, _, found, _, _, _, rfl⟩ := header_part entry mem
  unfold fnHeaderPart headerPartOf at found
  dsimp only at found
  split at found
  · rename_i e0 vs0 entering header0 rest _
    cases o : Kernel.headerOf prm sp src f q' e0.dst (liveEdges prm sp src f) with
    | none => rw [o] at found; cases found
    | some opened =>
      rw [o] at found
      simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at found
      subst found
      show SumsIn A ((settled.lookup { fn := f.name, pos := q', tag := "header" }).getD
        (opened.header fun _ _ _ => none))
      cases at_ : settled.lookup { fn := f.name, pos := q', tag := "header" } with
      | none =>
        intro x hx
        have none_ : (opened.header fun _ _ _ => none).summaries = [] := opened_none o
        have hx : x ∈ (opened.header fun _ _ _ => none).summaries := hx
        rw [none_] at hx
        cases hx
      | some hd => exact all _ (lookup_mem at_)
  · cases found

/-- Each entry of a function's table names only such roots, its headers' summaries
included. -/
theorem part_froms (accepts : R.Accepts prog) (reads : R.Reads prog) (laws : StateLaws (R.setting prog))
    (hf : f ∈ (R.source prog).fns) : ∀ t ∈ (partOf R prog f).table, Froms (RootOf R prog f) t.2 := by
  have acts := table_acts accepts reads laws hf
  have nexts := next_acts accepts reads laws hf
  obtain ⟨sig, entry, _⟩ := reads.entry f hf
  have none_ : AllSums (RootOf R prog f) [] := fun _ h => by cases h
  suffices ∃ settled, AllSums (RootOf R prog f) settled ∧ (partOf R prog f).table =
      (buildFn (R.params prog) (R.stateParams prog) (R.source prog) f settled).table by
    obtain ⟨settled, all, table⟩ := this
    rintro ⟨p, i⟩ ht
    refine (acts _ ht).froms fun q as hd eq => ?_
    have eq : i = .header q as hd := eq
    subst eq
    rw [table] at ht
    exact header_sums entry all ht
  have first : ∀ settled, partOf R prog f = buildFn (R.params prog) (R.stateParams prog) (R.source prog) f settled →
      CodeForms (RootOf R prog f) (buildFn (R.params prog) (R.stateParams prog) (R.source prog) f) := by
    intro settled same
    rw [same] at acts nexts
    refine ⟨?_, ?_⟩
    · rintro ⟨p, i⟩ ht
      obtain ⟨i', hi, alike⟩ := table_settled entry [] settled _ ht
      refine (ActsFrom.same alike (acts _ hi)).froms fun q as hd eq => ?_
      have eq : i = .header q as hd := eq
      subst eq
      exact header_sums entry none_ ht
    · rintro n hn x hx ⟨i, hi⟩
      obtain ⟨i', hi', _⟩ := table_settled entry [] settled _ hi
      exact nexts n (nexts_settled entry [] settled n hn) x hx ⟨i', hi'⟩
  have built : partOf R prog f = buildFn (R.params prog) (R.stateParams prog) (R.source prog) f ∨
      (∃ hs, (buildFn (R.params prog) (R.stateParams prog) (R.source prog) f).settle (stepBound f) = some hs ∧
        partOf R prog f = buildFn (R.params prog) (R.stateParams prog) (R.source prog) f hs) ∨
      (partOf R prog f).table = (buildFn (R.params prog) (R.stateParams prog) (R.source prog) f).table := by
    unfold partOf settledFn
    dsimp only
    split
    · exact .inl rfl
    · split
      · rename_i hs found
        exact .inr (.inl ⟨hs, found, rfl⟩)
      · exact .inr (.inr rfl)
  rcases built with same | ⟨hs, found, same⟩ | same
  · exact ⟨[], none_, congrArg FnCode.table same⟩
  · exact ⟨hs, settle_targets (first hs same) (headers_none entry) found, congrArg FnCode.table same⟩
  · exact ⟨[], none_, same⟩

/-! ## The states of a program -/

/-- Each reference of a state of an accepted program is to such a root. -/
theorem plain_states (accepts : R.Accepts prog) (reads : R.Reads prog) (laws : StateLaws (R.setting prog)) :
    ∀ p st, stateAt (R.symbolic prog) (R.derives prog) p = some st →
      ∀ f ∈ (R.source prog).fns, p.fn = f.name → Clear (RootOf R prog f) st := by
  intro p st h
  refine (RootTypes.code_induction (acceptedCodeFormed R prog accepts reads)
    (fun p st => ∀ f ∈ (R.source prog).fns, p.fn = f.name → Clear (RootOf R prog f) st)
    (fun p _ st h came f hf fn => ?_) p st h).2.2
  obtain ⟨i, mem⟩ := stated_entry reads h
  have inPart := in_part reads hf mem fn
  have I := part_froms accepts reads laws hf _ inPart
  have here : ∀ {x}, x ∈ entryLists (R.symbolic prog) (R.derives prog) i → x.1.fn = f.name := fun hx =>
    ((part_coded R prog accepts reads laws hf).2 _ (.inl ⟨_, inPart, hx⟩)).1
  rw [into_entry (table_nodup R prog reads) mem] at came
  have done := fun {s : State (R.setting prog)} (g : Clear (RootOf R prog f) s) (m : Measured s st) =>
    m (Clear (RootOf R prog f)) (fun t c => (stores_readMeasures t).clear c) g
  cases i with
  | entry sig => exact done (clear_entry sig I) came.2
  | step q acts =>
    obtain ⟨s, _, hP, _, m⟩ := came
    exact done (clear_acts (hP f hf (here (List.mem_singleton.2 rfl))) I) m
  | join j fk ins =>
    obtain ⟨fs, sts, hj, each, m⟩ := came
    have inputs : ∀ s ∈ sts, Clear (RootOf R prog f) s := by
      intro s hs
      obtain ⟨x, hx, t, _, hP, _, rfl⟩ := each s hs
      exact clear_acts (hP f hf (here (List.mem_map.2 ⟨x, hx, rfl⟩))) (I x hx)
    have B := Bounds.formed_of laws hj
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ B.nonempty
    have fork : Clear (RootOf R prog f) fs := by
      intro n hn
      rw [B.forkNodes s hs] at hn
      exact inputs s hs n (List.mem_of_mem_drop hn)
    exact done (clear_join j fork inputs) m
  | header q acts hd =>
    obtain ⟨_, s, _, hP, _, _, m⟩ := came
    have g := clear_acts (hP f hf (here (List.mem_singleton.2 rfl))) I.1
    exact done ((stores_header _ _ hd I.2).clear g) m
  | continuation q before info after =>
    obtain ⟨s, _, hP, _, _, _, m⟩ := came
    have g := clear_acts (hP f hf (here List.mem_cons_self)) I.1
    exact done (clear_acts ((stores_call _ info).clear g) I.2) m
  | invariant q acts inv site =>
    obtain ⟨s, _, hP, _, m⟩ := came
    have g := clear_acts (hP f hf (here (List.mem_singleton.2 rfl))) I
    exact done ((stores_invariant _ _ inv site).clear g) m

end Program

/-! ## The roots that hold a reference -/

/-- A root with a type the source fixes that has a referent is no such root, unless
the machine names it. -/
theorem reference_root_machine {bound : List (String × Owned)} (reads : StateReading src prm sp bound)
    (hf : f ∈ src.fns) {r : String} {ty u : σ.Ty} (plain : PlainRoot prm sp src f r) (want : Clean prm sp src f r ty)
    (refers : σ.referent ty = some u) (single : ∀ t u : σ.Ty, σ.referent t = some u → σ.referent u = none) :
    RootTypes.Machine r := by
  obtain ⟨rootTy, pageTy, map⟩ := RootTypes.map_read reads hf
  have referent : ∀ b ∈ bindingRoots f, r ≠ referentName b := by
    intro b hb eq
    obtain ⟨t, _, holds⟩ := want.referent b hb eq
    rw [single t ty holds] at refers
    cases refers
  obtain ⟨b, hb, eq⟩ | ⟨pos', phase', ty', want', none_⟩ := plain
  · exact absurd eq (referent b hb)
  rcases want.kind with binding | ⟨b, hb, eq⟩ | machine
  · obtain rfl := Option.some.inj ((want.binding binding _ _ map.toMapGiven).symm.trans
      (want'.binding binding _ _ map.toMapGiven))
    rw [none_] at refers
    cases refers
  · exact absurd eq (referent b hb)
  · exact machine

/-- No reference of the state is to a root that holds one there, but for the roots
the machine names. -/
def Unreferred (st : State σ) : Prop :=
  ∀ z ty u, ¬RootTypes.Machine z → st.rootTyOf z = some ty → σ.referent ty = some u → Clear (· ≠ z) st

/-- A reference's target is of no root that holds a reference. -/
theorem Unreferred.target {st : State σ} (h : Unreferred st) {n : Nat} {x : String} {t : RefTarget}
    (mem : t ∈ st.targetsOf n x) {ty u : σ.Ty} (typed : st.rootTyOf t.root = some ty)
    (refers : σ.referent ty = some u) :
    RootTypes.Machine t.root :=
  Classical.byContradiction fun named => targetsOf_clear (h t.root ty u named typed refers) t mem rfl

/-- Where the source fixes the type of each root, as at a function's entry and at a
loop's header. -/
theorem unreferred_clean {bound : List (String × Owned)} (reads : StateReading src prm sp bound) (laws : StateLaws σ)
    (hf : f ∈ src.fns) {st : State σ} (typed : Typed (Clean prm sp src f) st)
    (c : Clear (PlainRoot prm sp src f) st) : Unreferred st := by
  intro z ty u named found refers n hn t ht
  refine ⟨fun eq => named ?_, (c n hn t ht).2⟩
  exact reference_root_machine reads hf (eq ▸ (c n hn t ht).1) (typed z ty found) refers laws.referent_not_reference

/-- A root a state can place is one no reference of it is to. -/
theorem clear_fresh {A : String → Prop} {st : State σ} (c : Clear A st) {z : String}
    (fresh : st.placementFresh z = true) : Clear (· ≠ z) st := by
  intro n hn t ht
  refine ⟨fun eq => (placementFresh_parts fresh).2.2 n hn ?_, (c n hn t ht).2⟩
  obtain ⟨name, kind, ty⟩ := n
  cases kind with
  | val sv =>
    cases sv with
    | ref ts => exact List.mem_map.2 ⟨t, ht, eq⟩
    | summary ts => exact List.mem_map.2 ⟨t, ht, eq⟩
    | _ => cases ht
  | _ => cases ht

/-- The root of a constant has the constant's type once it is read. -/
theorem constant_type (laws : StateLaws σ) {st : State σ} (w : WF st) {name k : String} (fresh : st.fresh name = true)
    (formed : st.constantFormed k = true) {ty : σ.Ty}
    (found : (st.constRead name k).rootTyOf (State.constRootName k) = some ty) : ∃ n, σ.constant k = some (ty, n) := by
  obtain ⟨t, n, known, _, _, root, node⟩ := constantFormed_spec formed
  have S := constRoot_spec laws w.wellFormed known root node
  have grown := constant_grows st name k
  have typed : (st.constRead name k).tyOf (State.constVersion k) = some t :=
    tyOf_of_mem (constRead_wf laws w fresh formed).2.nodup (grown.nodes.subset S.node)
  have at_ := rootTyOf_some ((HeaderSummary.rootVer_of_roots grown.roots _).trans S.root) typed
  exact ⟨n, known.trans (by rw [Option.some.inj (at_.symm.trans found)])⟩

/-- An act keeps this: it gives a type only to a root it places. -/
theorem unreferred_act (laws : StateLaws σ) (constants : ∀ x ty n, σ.constant x = some (ty, n) → σ.referent ty = none)
    {A : String → Prop} {st : State σ} (w : WF st) (c : Clear A st) (h : Unreferred st) {a : Act σ}
    (formed : a.formedIn st = true) : Unreferred (st.perform a) := by
  intro z ty u named found refers
  rcases rootTyOf_perform laws w formed found with before | gives
  · have C := h z ty u named before refers
    refine (stores_act C a ((formed_root laws formed).mono fun r made => ?_)).clear C
    intro eq
    obtain ⟨t, at_, plain⟩ := made
    rw [eq, before] at at_
    cases at_
    rw [refers] at plain
    cases plain
  · cases a with
    | declare x root v ver =>
      have gives : z = root ∧ st.tyOf (st.canon v) = some ty := gives
      obtain ⟨rfl, _⟩ := gives
      simp only [Act.formedIn, Bool.and_eq_true] at formed
      have C := clear_fresh c formed.1.2
      exact (stores_act C (.declare x _ v ver) trivial).clear C
    | atomic root ver t site =>
      have gives : z = root ∧ ty = t := gives
      obtain ⟨rfl, _⟩ := gives
      simp only [Act.formedIn, Bool.and_eq_true] at formed
      have C := clear_fresh c formed.1.1.1.2
      exact (stores_act C (.atomic _ ver t site) trivial).clear C
    | constant name k =>
      have gives : z = State.constRootName k := gives
      subst gives
      simp only [Act.formedIn, Bool.and_eq_true] at formed
      obtain ⟨n, known⟩ := constant_type laws w formed.1 formed.2 found
      rw [constants _ _ _ known] at refers
      cases refers
    | _ => exact False.elim gives

/-- The saved locations of a state's targets lie below the targets' roots. -/
abbrev Saves (st : State σ) : Prop := Clear (fun _ => True) st

theorem saves_act (laws : StateLaws σ) {st : State σ} (c : Saves st) {a : Act σ} (formed : a.formedIn st = true) :
    Saves (st.perform a) :=
  (stores_act c a ((formed_root laws formed).mono fun _ _ => trivial)).clear c

theorem unreferred_acts (laws : StateLaws σ)
    (constants : ∀ x ty n, σ.constant x = some (ty, n) → σ.referent ty = none) : ∀ {acts : List (Act σ)} {st : State σ},
      WF st → Saves st → Unreferred st → st.actsFormed acts = true →
        Saves (st.applyAll acts) ∧ Unreferred (st.applyAll acts)
  | [], _, _, c, h, _ => ⟨c, h⟩
  | a :: acts, st, w, c, h, formed => by
    have formed : (a.formedIn st && (st.perform a).actsFormed acts) = true := formed
    obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.1 formed
    exact unreferred_acts laws constants (acts := acts) (perform_wf laws w one) (saves_act laws c one)
      (unreferred_act laws constants w c h one) rest

/-- So does a step that keeps the types of the roots and stores no new target. -/
theorem Unreferred.same {st T : State σ} (h : Unreferred st) (types : ∀ r, T.rootTyOf r = st.rootTyOf r)
    (stores : ∀ A : String → Prop, Stores (TargetClear A) st T) : Unreferred T :=
  fun z ty u named found refers => (stores _).clear (h z ty u named ((types z).symm.trans found) refers)

theorem Unreferred.measured (laws : StateLaws σ) {st T : State σ} (h : Unreferred st) (w : WF st) (m : Measured st T) :
    Unreferred T :=
  (m (fun t => WF t ∧ Unreferred t) (fun t ⟨w, h⟩ => ⟨(readMeasures_more laws w).wf,
    h.same (rootTyOf_measures laws w) fun _ => stores_readMeasures t⟩) ⟨w, h⟩).2

section Program

variable {R : Reader} {prog : SourceProgram}

/-- At a function's entry and at a loop's header each root's type is one the source
fixes. -/
theorem clean_typed (accepts : R.Accepts prog) (reads : R.Reads prog) (laws : StateLaws (R.setting prog))
    (hf : f ∈ (R.source prog).fns) {pos : SPos} {tag : String} (at_ : tag = "entry" ∨ tag = "header")
    {st : State (R.setting prog)}
    (h : stateAt (R.symbolic prog) (R.derives prog) { fn := f.name, pos, tag } = some st) :
    Typed (Clean (R.params prog) (R.stateParams prog) (R.source prog) f) st := by
  obtain ⟨_, _, entry, counts, P, _⟩ := part_placed R prog accepts reads laws hf
  obtain ⟨_, _, map⟩ := RootTypes.map_read reads hf
  have O := walk_ok (c := R.symbolic prog) (derives := R.derives prog) reads laws hf map entry
    (entry_formed P entry) counts
  have B := base_all laws P entry O _ st h rfl
  rcases at_ with rfl | rfl
  · exact B.2.1 tagClass_entry st h
  · exact B.2.2 tagClass_header st h

/-- No reference of a state of an accepted program is to a root that holds one there,
but for the roots the machine names. -/
theorem states_unreferred (accepts : R.Accepts prog) (reads : R.Reads prog) (laws : StateLaws (R.setting prog)) :
    ∀ p st, stateAt (R.symbolic prog) (R.derives prog) p = some st →
      ∀ f ∈ (R.source prog).fns, p.fn = f.name → Saves st ∧ Unreferred st := by
  have saves : ∀ p st, stateAt (R.symbolic prog) (R.derives prog) p = some st →
      ∀ f ∈ (R.source prog).fns, p.fn = f.name → Saves st := fun p st h f hf fn n hn t ht =>
    ⟨trivial, (plain_states accepts reads laws p st h f hf fn n hn t ht).2⟩
  intro p st h f hf fn
  refine ⟨saves p st h f hf fn, ?_⟩
  refine (RootTypes.code_induction (acceptedCodeFormed R prog accepts reads)
    (fun p st => ∀ f ∈ (R.source prog).fns, p.fn = f.name → Unreferred st)
    (fun p _ st h came f hf fn => ?_) p st h).2.2 f hf fn
  obtain ⟨_, _, entry, _, P, tables, _⟩ := part_placed R prog accepts reads laws hf
  have constants : ∀ x ty n, (R.setting prog).constant x = some (ty, n) → (R.setting prog).referent ty = none :=
    fun x ty n e => (reads.constants x ty n e).1
  obtain ⟨i, mem⟩ := stated_entry reads h
  have inPart := in_part reads hf mem fn
  have into := into_entry (table_nodup R prog reads) mem
  have clean : Typed (Clean (R.params prog) (R.stateParams prog) (R.source prog) f) st → Unreferred st := fun typed =>
    unreferred_clean reads laws hf typed (plain_states accepts reads laws p st h f hf fn)
  have here : ∀ {x}, x ∈ entryLists (R.symbolic prog) (R.derives prog) i → x.1.fn = f.name := fun hx =>
    ((part_coded R prog accepts reads laws hf).2 _ (.inl ⟨_, inPart, hx⟩)).1
  have along : ∀ {q : SPt} {s : State (R.setting prog)} {acts : List (Act (R.setting prog))},
      stateAt (R.symbolic prog) (R.derives prog) q = some s → q.fn = f.name → Unreferred s →
      s.actsFormed acts = true → WF (s.applyAll acts) ∧ Saves (s.applyAll acts) ∧ Unreferred (s.applyAll acts) :=
    fun hs at_ g formed => ⟨applyAll_wf laws (P.wf _ _ hs) formed,
      unreferred_acts laws constants (P.wf _ _ hs) (saves _ _ hs f hf at_) g formed⟩
  rw [into] at came
  cases i with
  | entry sig =>
    rw [tables] at inPart
    obtain ⟨rfl, _⟩ := ClauseReads.table_entry _ _ _ f _ entry inPart
    exact clean (clean_typed accepts reads laws hf (.inl rfl) h)
  | step q acts =>
    obtain ⟨s, hs, hP, formed, m⟩ := came
    have at_ := here (List.mem_singleton.2 rfl)
    obtain ⟨w, _, g⟩ := along hs at_ (hP f hf at_) formed
    exact g.measured laws w m
  | join j fk ins =>
    obtain ⟨fs, sts, hj, each, m⟩ := came
    intro z ty u named found refers
    have inputs : ∀ s ∈ sts, Clear (· ≠ z) s := by
      intro s hs
      obtain ⟨x, hx, t, ht, hP, formed, rfl⟩ := each s hs
      obtain ⟨n, at_⟩ := List.mem_iff_getElem?.1 hx
      obtain ⟨t', ht', _, types⟩ := P.join_input laws h into (q := x.1) (acts := x.2) at_
      obtain rfl := Option.some.inj (ht.symm.trans ht')
      have fn' := here (List.mem_map.2 ⟨x, hx, rfl⟩)
      exact (along ht fn' (hP f hf fn') formed).2.2 z ty u named (types z ty found) refers
    have B := Bounds.formed_of laws hj
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ B.nonempty
    have fork : Clear (· ≠ z) fs := by
      intro n hn
      rw [B.forkNodes s hs] at hn
      exact inputs s hs n (List.mem_of_mem_drop hn)
    exact m (Clear (· ≠ z)) (fun t c => (stores_readMeasures t).clear c) (clear_join j fork inputs)
  | header q acts hd =>
    rw [tables] at inPart
    obtain ⟨q', _, _, _, rfl, _⟩ := header_part entry inPart
    exact clean (clean_typed accepts reads laws hf (.inr rfl) h)
  | continuation q before info after =>
    obtain ⟨s, hs, hP, formed, call, rest, m⟩ := came
    have at_ := here List.mem_cons_self
    obtain ⟨w, c, g⟩ := along hs at_ (hP f hf at_) formed
    have called := (callContinuation_wf laws w call).2
    have done := unreferred_acts laws constants called ((stores_call _ info).clear c)
      (g.same (rootTyOf_call laws w call) fun _ => stores_call _ info) rest
    exact done.2.measured laws (applyAll_wf laws called rest) m
  | invariant q acts inv site =>
    obtain ⟨s, hs, hP, formed, m⟩ := came
    have at_ := here (List.mem_singleton.2 rfl)
    obtain ⟨w, _, g⟩ := along hs at_ (hP f hf at_) formed
    have next := wellFormed_iff.1 ((transfersExtend _ (R.derives prog) laws).2.2.2.2.2.1 _ inv site w.wellFormed).2
    exact (g.same (rootTyOf_invariant laws (R.derives prog) w inv site)
      fun _ => stores_invariant _ _ inv site).measured laws next m

/-- The same of each state, whichever function it is of. -/
theorem state_unreferred (accepts : R.Accepts prog) (reads : R.Reads prog) (laws : StateLaws (R.setting prog)) {p : SPt}
    {st : State (R.setting prog)} (h : stateAt (R.symbolic prog) (R.derives prog) p = some st) :
    Saves st ∧ Unreferred st := by
  obtain ⟨i, mem⟩ := stated_entry reads h
  rw [symbolic_table] at mem
  obtain ⟨f, hf, mem⟩ := List.mem_flatMap.1 mem
  exact states_unreferred accepts reads laws p st h f hf (part_named R prog reads hf _ mem)

end Program

end Kernel.DescribeProof.KnownReferents

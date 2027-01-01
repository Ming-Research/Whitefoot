module

public import Whitefoot.DescribeProof.Forms.Returning.Several
public import Whitefoot.DescribeProof.Forms.Slots

/-!
# The return of a result list whose expressions had a row each (part L8, #2124)

Where an expression of a result list enters a function or makes an object, each
expression has a row of its own, which leaves its value in a hidden slot
[GRAM-13]. The last row, at phase 17, takes the values out of the slots in order
(`does_takes`) and returns them, and the edges of its point make one value of
theirs, as those of a list evaluated in one row do (`listed_takes`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed

/-! ## The slots -/

/-- The slots of the first `n` expressions of a result list, each with whether
the type of its value has copy. -/
def listSlots (prm : RowParams) (fn : SourceFn) (n : Nat) : List (String × Option Bool) :=
  (List.range n).map fun i => (s!"#list{i}", prm.copyResult fn i)

/-- The names the edges of the rows before gave the values. -/
def listNames {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (fn : SourceFn) (pos : SPos) : List String :=
  ((stmtAt fn.body pos).map fun s =>
    listedValues prm sp src fn.name pos (scopeAt fn pos) (s.stmt.kids.filter (·.prod == "expr"))).getD []

theorem list_tag {i j : Nat} (h : s!"#list{i}" = s!"#list{j}") : i = j := Nat.repr_inj.mp (append_cancel "#list" h)

theorem listSlots_nodup (prm : RowParams) (fn : SourceFn) (n : Nat) : ((listSlots prm fn n).map (·.1)).Nodup := by
  unfold listSlots
  rw [List.map_map]
  exact List.pairwise_map.2 (List.Pairwise.imp (fun ne same => ne (list_tag same)) List.nodup_range)

theorem listSlots_length (prm : RowParams) (fn : SourceFn) (n : Nat) : (listSlots prm fn n).length = n := by
  unfold listSlots
  rw [List.length_map, List.length_range]

theorem listSlots_at {prm : RowParams} {fn : SourceFn} {n i : Nat} (lt : i < n) :
    (listSlots prm fn n)[i]? = some (s!"#list{i}", prm.copyResult fn i) := by
  unfold listSlots
  rw [List.getElem?_map, List.getElem?_range lt]
  rfl

/-- Acts that place no root give none the name of a slot of a list. -/
theorem listed_off {σ : StateSetting} {st : State σ} {acts : List (Act σ)} (rootless : Rootless acts) {i : Nat}
    (off : ¬ HasRoot st s!"#list{i}") : ¬ HasRoot (st.applyAll acts) s!"#list{i}" := by
  rintro ⟨r, mem, same⟩
  obtain ⟨r', mem', eq⟩ := rootless_roots rootless st r mem
  exact off ⟨r', mem', eq.trans same⟩

/-! ## The row and the edges -/

section Edges

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {fn : SourceFn}
  {name : String} {pos : SPos} {caller : Option SiteCaller} {s : Tree} {es : List Tree} {rd : ActReads σ} {fuel : Nat}

/-- The act that makes one value of those the slots hold. -/
def listing (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (fn : SourceFn) (pos : SPos) (ty : σ.Ty) : Act σ :=
  .construct s!"{pos}.0 {"values"}" 0 ((fn.results.zip (listNames prm sp src fn pos)).map fun (r, v) => (.field r, v)) ty

theorem listed_edges (kind : s.prod = "return_stmt") (listed : s.kids.filter (·.prod == "expr") = es)
    (several : ∀ e, es ≠ [e]) :
    stmtEdges prm sp src fn ⟨name, pos, 17, caller⟩ s rd fuel =
      returningEdges prm src fn ⟨name, pos, 17, caller⟩ s
        (((sp.declared fn.name).map (·.resultTy)).map fun _ =>
          { value := s!"{pos}.0 {"values"}", info := { mayHold := none } })
        ((((sp.declared fn.name).map (·.resultTy)).toList.map (listing prm sp src fn pos)) ++
          (listedEndsAt fn pos).map Act.leave) := by
  have test : testKind? s = none := by simp [testKind?, valueForm?, kind]
  have early17 : (leavePhase 0 ≤ 17) = False := eq_false (by decide)
  have twelve : (12 == 4) = false := rfl
  have fourteen : (14 == 4) = false := rfl
  have four : (4 == 4) = true := rfl
  unfold returningEdges listing listNames
  rcases es with _ | ⟨e1, _ | ⟨e2, rest⟩⟩
  rotate_left
  · exact absurd rfl (several e1)
  all_goals
    by_cases atomic : (atomicAround fn.body pos).isSome = true
    · simp only [stmtEdges, early17, test, kind, leavesVia, routeReturn, atomic, twelve, Option.getD_none, Option.toList_some,
        List.map_cons, List.map_nil, List.isEmpty_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        Bool.false_eq_true, ↓reduceIte]
      all_goals rfl
    · by_cases joins : startsWhole fn.body = true
      · simp only [stmtEdges, early17, test, kind, leavesVia, routeReturn, atomic, joins, fourteen, Option.getD_none, Option.toList_some,
          List.map_cons, List.map_nil, List.isEmpty_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          Bool.false_eq_true, ↓reduceIte]
        all_goals rfl
      · by_cases owes : (prm.release ⟨name, pos, 17, caller⟩ ([], 0) (returnScope posInfo fn s pos 17
            (takenAt prm src fn.name fn.body s pos 17))).isEmpty = true
        · simp only [stmtEdges, early17, test, kind, listed, leavesVia, routeReturn, atomic, joins, owes, Option.getD_none,
            Option.toList_none, List.map_nil, List.isEmpty_nil, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
          all_goals rfl
        · simp only [stmtEdges, early17, test, kind, leavesVia, routeReturn, atomic, joins, owes, four, Option.getD_none,
            Option.toList_some, List.map_cons, List.map_nil, List.isEmpty_cons, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, Bool.false_eq_true, ↓reduceIte]
          all_goals rfl

theorem listed_row {act : ActId} {pi : PosInfo} (kind : pi.stmt.prod = "return_stmt")
    (listed : pi.stmt.kids.filter (·.prod == "expr") = es) :
    stmtRow (fun q _ => q) prm src posInfo ⟨name, pos, 17, caller⟩ act fn pi =
      takeHeld ((listSlots prm fn es.length).map fun x => (Place.binding act x.1, x.2))
        (returningRow prm src fn ⟨name, pos, 17, caller⟩ act pi.stmt) := by
  have early17 : (leavePhase 0 ≤ 17) = False := eq_false (by decide)
  have zero : (17 == 0) = false := rfl
  have sixteen : (17 == 16) = false := rfl
  have slots : ((listSlots prm fn es.length).map fun x => (Place.binding act x.1, x.2)) =
      (List.range es.length).map fun i => (listSlot act i, prm.copyResult fn i) := by
    unfold listSlots
    rw [List.map_map]
    rfl
  rw [slots]
  unfold returningRow
  first
    | (simp only [stmtRow, early17, kind, listed, zero, sixteen, Bool.or_false, beq_self_eq_true, Bool.false_eq_true,
        ↓reduceIte]; done)
    | (simp only [stmtRow, early17, kind, listed, zero, sixteen, Bool.or_false, beq_self_eq_true, Bool.false_eq_true,
        ↓reduceIte]; rfl)

end Edges

/-- The values of named fields, read in the order of the fields. -/
theorem listed_values (memo : List (String × Option Held)) (canon : String → String) :
    ∀ (rs names : List String) (ws : List Owned), rs.length = names.length → ws.length = names.length →
      (∀ (i : Nat) (x : String) (w : Owned), names[i]? = some x → ws[i]? = some w →
        contentIn memo (canon x) = some (.owned w)) →
      (((rs.zip names).map fun (r, v) => ((SStep.field r, v) : SStep × String)).map fun f => canon f.2).mapM
        (contentValue memo) = some ws
  | [], [], [], _, _, _ => rfl
  | r :: rs, x :: names, w :: ws, one, two, each => by
    have here := StateProof.Growing.contentValue_of (each 0 x w rfl rfl)
    have rest := listed_values memo canon rs names ws (Nat.succ.inj one) (Nat.succ.inj two)
      fun i x w atx atw => each (i + 1) x w atx atw
    rw [List.zip_cons_cons, List.map_cons, List.map_cons, List.mapM_cons]
    show (contentValue memo (canon x)).bind _ = _
    rw [here, Option.bind_some, rest]
    rfl
  | [], _ :: _, _, one, _, _ => by cases one
  | _ :: _, [], _, one, _, _ => by cases one
  | _, [], _ :: _, _, two, _ => by cases two
  | _, _ :: _, [], _, two, _ => by cases two

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt} {fn : SourceFn}
  {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {name : String} {pos : SPos}
  {s0 : Tree}

/-! ## Several values taken out of their slots -/

/-- Values taken out of the slots `l` in order, each the one the arrival's store
has there: the row's store lacks at most what the slots held. -/
theorem does_takes (plain : strand.reach.redirect = []) {Site : Prop}
    {Post : Store → List RowEvent → Control SourcePt → Prop} :
    ∀ (l : List (String × Option Bool)) {aside : List String} {t : Store} {acc : List RowEvent} {k : List Held → Row SourcePt},
    (∀ x ∈ l, SlotFree R src m f strand x.1) →
    (l.map (·.1)).Nodup → (∀ x ∈ l, x.1 ∉ aside) →
    RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (takeHeld (l.map fun x => (Place.binding f.readAct x.1, x.2)) k) t acc →
    Beside f.readAct aside a.store t → ValidAs m s f.readAct acc (st0.applyAll done) a →
    EntriesValidAs m s f.readAct acc (st0.applyAll done) a →
    (∀ hs t' acc', hs.length = l.length →
      (∀ (i : Nat) (x : String × Option Bool) (h : Held), l[i]? = some x → hs[i]? = some h →
        a.store.get? (Place.binding f.readAct x.1) = some h) →
      RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store (k hs) t' acc' →
      Beside f.readAct (aside ++ l.map (·.1)) a.store t' → ValidAs m s f.readAct acc' (st0.applyAll done) a →
      EntriesValidAs m s f.readAct acc' (st0.applyAll done) a → Does strand.reach Post Site (k hs) t' acc') →
    Does strand.reach Post Site (takeHeld (l.map fun x => (Place.binding f.readAct x.1, x.2)) k) t acc
  | [], aside, t, acc, k, _, _, _, path, beside, valid, entries, rest =>
    rest [] t acc rfl (fun _ _ _ at_ _ => by simp at at_) path
      (sameOn_fewer beside fun _ off x mem => off x (List.mem_append_left _ mem)) valid entries
  | (x, copy) :: l, aside, t, acc, k, free, nodup, fresh, path, beside, valid, entries, rest => by
    have stood : Stood R src m s f st0 strand (takeOne (Place.binding f.readAct x) copy fun h =>
        takeHeld (l.map fun x => (Place.binding f.readAct x.1, x.2)) fun hs => k (h :: hs)) acc done
          { a with store := t } := ⟨path, valid, entries⟩
    have new : x ∉ aside := fresh (x, copy) List.mem_cons_self
    have holds : ∀ h, t.get? (Place.binding f.readAct x) = some h →
        a.store.get? (Place.binding f.readAct x) = some h := fun h got => by
      have same : t.root? (.binding f.readAct x) = a.store.root? (.binding f.readAct x) :=
        beside.root (.binding f.readAct x) fun y mem is => new (by rw [(Root.binding.inj is).2]; exact mem)
      have got : t.root? (.binding f.readAct x) = some h := got
      exact same.symm.trans got
    refine does_take_slot (a := { a with store := t }) plain (free _ List.mem_cons_self)
      stood fun h t1 acc1 got past => ?_
    have nodup : (x :: l.map (·.1)).Nodup := nodup
    obtain ⟨here, nodup⟩ := List.nodup_cons.1 nodup
    have was : a.store.get? (Place.binding f.readAct x) = some h := holds h got
    have next : Beside f.readAct (aside ++ [x]) a.store t1 :=
      (sameOn_fewer beside fun _ off y mem => off y (List.mem_append_left _ mem)).trans
        (sameOn_fewer past.aside fun _ off y mem => off y (List.mem_append_right _ mem))
    refine does_takes plain l (aside := aside ++ [x]) (fun y mem => free y (List.mem_cons_of_mem _ mem))
      nodup
      (fun y mem inside => ?_) past.path next past.valid past.entries
      fun hs t' acc' len each path' beside' valid' entries' => ?_
    · rcases List.mem_append.1 inside with inside | inside
      · exact fresh y (List.mem_cons_of_mem _ mem) inside
      · exact here (List.mem_map.2 ⟨y, mem, List.mem_singleton.1 inside⟩)
    · refine rest (h :: hs) t' acc' (by rw [List.length_cons, List.length_cons, len]) (fun i z h' atl ath => ?_) path'
        ?_ valid' entries'
      · cases i with
        | zero =>
          rw [List.getElem?_cons_zero] at atl ath
          obtain rfl := Option.some.inj atl
          obtain rfl := Option.some.inj ath
          exact was
        | succ i =>
          rw [List.getElem?_cons_succ] at atl ath
          exact each i z h' atl ath
      · rw [List.append_assoc] at beside'
        exact beside'

/-- **The return of a result list whose expressions had a row each.**

- `free`, `off`: no reference selects a place of a slot, and the state has none
  as a root.
- `slot`: each slot holds what the acts of its expression's edge named [EXEC].
- `whole`: one value of the owned components is of the type the
  function returns. -/
theorem listed_takes (h : Returns R src m prior s f st0 inputs strand fn pi rd fuel name pos 17 s0)
    (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 17, none⟩ pi rd fuel written)
    (kind : pi.stmt.prod = "return_stmt") {es : List Tree} (listed : pi.stmt.kids.filter (·.prod == "expr") = es)
    (several : ∀ e, es ≠ [e]) (count : (listNames (R.params src) (R.stateParams src) (R.source src) fn pos).length = es.length)
    (free : ∀ i : Nat, SlotFree R src m f strand s!"#list{i}") (off : ∀ i : Nat, ¬ HasRoot st0 s!"#list{i}")
    (slot : ∀ (i : Nat) (x : String), (listNames (R.params src) (R.stateParams src) (R.source src) fn pos)[i]? = some x →
      ∀ h, a.store.get? (Place.binding f.readAct s!"#list{i}") = some h → ∀ v, held v →
        CoversUnder (R.setting src) st0 a v → contentIn (evalAll (R.setting src) v st0) (st0.canon x) = some h)
    (owned : StoredResults R src m f strand fn pos)
    (whole : ∀ ws : List Owned, ws.length = es.length → ws.length = fn.results.length →
      (∀ (i : Nat) w, ws[i]? = some w → a.store.get? (listSlot f.readAct i) = some (.owned w)) →
      ∀ ty, ((R.stateParams src).declared fn.name).map (·.resultTy) = some ty →
        (R.setting src).typed (.agg false 0 (Parts.ofList (ws.map some))) ty = true)
    {acc : List RowEvent} (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 17, none⟩ pi acc a held) :
    Does strand.reach
      (Reached R src m prior s f st0 inputs strand.reach
        (stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, 17, none⟩ pi.stmt rd fuel))
      (R.SiteReached src)
      (stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo ⟨name, pos, 17, none⟩ f.readAct fn pi) a.store
      acc := by
  have edges := listed_edges (prm := R.params src) (sp := R.stateParams src) (src := R.source src) (fn := fn)
    (name := name) (pos := pos) (caller := none) (rd := rd) (fuel := fuel) kind listed several
  have stood := begun.stood
  rw [listed_row kind listed] at stood ⊢
  refine does_takes (a := a) (st0 := st0) (done := []) (aside := []) row.plain _ (fun x mem => ?_)
    (listSlots_nodup _ _ _) (fun _ _ mem => by cases mem) stood.path (.refl _) stood.valid stood.entries
    fun hs t acc len each path beside valid entries => ?_
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 mem
    exact free i
  rw [listSlots_length] at len
  by_cases results : hs.length = fn.results.length
  case neg =>
    unfold returningRow
    rw [ite_eq_left (by rw [List.length_map, List.length_range]; exact bne_iff_ne.2 results)]
    exact does_outside fun owner => absurd owner count_apart
  have inside : ∀ (i : Nat) (h : Held), hs[i]? = some h →
      a.store.get? (Place.binding f.readAct s!"#list{i}") = some h := fun i h at_ =>
    each i _ h (listSlots_at (by
      obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.1 at_
      omega)) at_
  -- The bindings the statement keeps values in.
  obtain ⟨names, isNames⟩ : ∃ names, (listSlots (R.params src) fn es.length).map (·.1) = names := ⟨_, rfl⟩
  have ofList : ∀ x ∈ names, ∃ i : Nat, x = s!"#list{i}" := by
    intro x mem
    rw [← isNames] at mem
    obtain ⟨y, among, rfl⟩ := List.mem_map.1 mem
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 among
    exact ⟨i, rfl⟩
  rw [isNames] at beside
  obtain ⟨own, isOwn⟩ : ∃ own,
    slotNames fn pos ++ takenNames (R.params src) (R.source src) name pi.stmt pos = own := ⟨_, rfl⟩
  have wide : ∀ x ∈ slotNames fn pos ++ takenNames (R.params src) (R.source src) name pi.stmt pos, x ∈ own ++ names :=
    fun x mem => List.mem_append_left _ (by rw [← isOwn]; exact mem)
  have kept : ∀ x ∈ own ++ names, Kept pos x := fun x mem => (List.mem_append.1 mem).elim
    (fun mem => kept_own (by rw [isOwn]; exact mem)) fun mem => .inr (.inr (.inr (ofList x mem)))
  have absent : ∀ {acts : List (Act (R.setting src))}, Rootless acts →
      ∀ x ∈ own ++ names, ¬ HasRoot (st0.applyAll acts) x := by
    intro acts rootless x mem
    rcases List.mem_append.1 mem with mem | mem
    · exact h.absent rootless x (by rw [isOwn]; exact mem)
    · obtain ⟨i, rfl⟩ := ofList x mem
      exact listed_off rootless (off i)
  have beside : Beside f.readAct (own ++ names) a.store t :=
    sameOn_fewer beside fun _ away x mem => away x (List.mem_append_right _ mem)
  cases declared : ((R.stateParams src).declared fn.name).map (·.resultTy) with
  | none =>
    rw [declared] at edges
    exact h.does_wide row (.inr (.inr rfl)) edges (by rw [several_exit kind listed several, declared]) rootless_nil begun.along path wide kept (absent rootless_nil) beside
      valid entries fun _ is => by cases is
  | some ty =>
    rw [declared] at edges
    change _ = returningEdges _ _ _ _ _ _ [listing (R.params src) (R.stateParams src) (R.source src) fn pos ty] at edges
    have rootless : Rootless [listing (R.params src) (R.stateParams src) (R.source src) fn pos ty] := rootless_one rfl
    have edge : OnEdge R src f st0 [listing (R.params src) (R.stateParams src) (R.source src) fn pos ty] :=
      returning_onEdge (fun e mem => row.listed e (by rw [edges]; exact mem)) (by rw [← edges]; exact row.some_) rootless
    obtain ⟨after, there⟩ := edge
    have one := row.formed _ after there
    simp only [State.actsFormed, Bool.and_true] at one
    have severalResults : fn.results.length ≠ 1 := by
      intro single
      obtain ⟨e, eq⟩ := List.length_eq_one_iff.1 (show es.length = 1 by omega)
      exact several e eq
    refine return_components (pt := ⟨name, pos, 17, none⟩) (stmt := pi.stmt) (hs := hs)
      row.plain (h.apart.fewer fun _ mem => List.mem_append_left _ mem)
      owned results severalResults path fun ws values => ?_
    have sizes : ws.length = hs.length := by rw [values, List.length_map]
    have typed := whole ws (sizes.trans len) (sizes.trans results) fun i w atw =>
      inside i (.owned w) (by rw [values, List.getElem?_map, atw]; rfl)
    obtain ⟨taken, content⟩ := construct_taken (a := a) (prior := held) row.laws row.wellFormed one (typed ty declared)
      fun v holds covers => listed_values _ _ fn.results _ ws (by omega) (by omega) fun i x w atx atw =>
        slot i x atx _ (inside i (.owned w) (by rw [values, List.getElem?_map, atw]; rfl)) v holds covers
    have roots : (st0.applyAll [listing (R.params src) (R.stateParams src) (R.source src) fn pos ty]).roots = st0.roots :=
      StateProof.addValue_roots _ _ _ _
    have along : Along R src m prior s f st0 inputs [listing (R.params src) (R.stateParams src) (R.source src) fn pos ty] a _ :=
      begun.along.step taken fun _ => rfl
    refine h.does_wide row (.inr (.inr rfl)) edges (by rw [several_exit kind listed several, declared]) rootless along path wide kept (absent rootless) beside
      (fun r mem => valid r (by rw [roots] at mem; exact mem)) (fun r mem => entries r (by rw [roots] at mem; exact mem))
      fun x is v holds _ => ?_
    obtain rfl := Option.some.inj is
    refine .packed values ?_
    have many : es.length ≠ 1 := fun eq => by
      obtain ⟨e, is⟩ := List.length_eq_one_iff.1 eq
      exact several e is
    rw [pack_many (ws := ws) (by omega)]
    exact content v holds

end FormsProof

end Kernel

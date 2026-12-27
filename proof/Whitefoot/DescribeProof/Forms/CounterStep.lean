import Whitefoot.DescribeProof.Expressions.OperationRow
import Whitefoot.DescribeProof.Forms.Counted
import Whitefoot.DescribeProof.Forms.MovedRead

/-!
# The update of a counted loop (part L8, #2122)

A counted loop's update adds one to the binder [GRAM-13]. Its edge reads the
binder, names the one and the sum, and writes the sum (`for_next_takes`). The
machine computes the sum in its own integers, so the row stops nowhere where
the sum is past the counter's type; there the act of the sum is an undefined
site, which acceptance excludes (`acceptedOperationsDefined`).
-/

namespace Kernel

namespace FormsProof

open StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend DescribeProof

section Acts

variable {σ : StateSetting}

/-- An act is taken where each valuation that covers the arrival, with the
contents of one that covers it too, takes it, and its name stands for the value
after it. -/
theorem named_covering {st : State σ} {act : Act σ} {name : String} {a : ArrivalAt σ} {prior : SValuation → Prop}
    {h : Held} (named : ∀ v, (∃ u, prior u ∧ CoversUnder σ st a u ∧ KeepsInputs st u v) → CoversUnder σ st a v →
      Named st act name a v h) :
    ActsTaken σ st [act] a a prior (FromAct st act a a prior) ∧
      ∀ w, FromAct st act a a prior w →
        contentIn (evalAll σ w (st.perform act)) ((st.perform act).canon name) = some h := by
  refine ⟨taken_here fun v holds covers => (named v ⟨v, holds, covers, fun _ _ => rfl⟩ covers).taken, ?_⟩
  rintro w ⟨v, batch, holds, covers, fresh, _, _, keeps⟩
  have one := named (v.supply batch) ⟨v, holds, covers, fun n _ => by rw [evalAll_supply v st batch fresh]⟩
    (coversUnder_supply batch fresh covers)
  rw [← keeps _ one.value]
  exact one.content

/-- The version of a root whose whole read is formed. -/
private theorem read_version {st : State σ} {name root : String} (formed : (Act.read name root [] : Act σ).formedIn st = true) :
    st.fresh name = true ∧ ∃ ver, st.rootVer root = some ver := by
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨fresh, capture⟩, _⟩ := formed
  refine ⟨fresh, ?_⟩
  cases now : st.rootVer root with
  | some ver => exact ⟨ver, rfl⟩
  | none => simp [State.capturePath, State.versionType, now] at capture

/-- The read of a counter and the one it goes on by: after both, at any
valuation, their names hold what the store holds there and one, each at the
counter's type. -/
theorem operands_taken (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {a : ArrivalAt σ}
    {prior : SValuation → Prop} {n1 n2 root : String} {ty : σ.Ty} {i : Int}
    (formed : st.actsFormed [.read n1 root [], .lit n2 (.int 64 false 1) ty] = true) (plain : st.formal? root = none)
    {q : Place} (at_ : a.place root = some q) (got : a.store.get? q = some (.owned (.int 64 false i)))
    (type : ∀ ver, st.rootVer root = some ver → st.tyOf ver = some ty) (one : σ.typed (.int 64 false 1) ty = true)
    (fits : σ.typed (.int 64 false i) ty = true) :
    ∃ out, ActsTaken σ st [.read n1 root [], .lit n2 (.int 64 false 1) ty] a a prior out ∧
      ∀ w, out w → CoversUnder σ (st.applyAll [.read n1 root [], .lit n2 (.int 64 false 1) ty]) a w →
        OperandHolds σ (st.applyAll [.read n1 root [], .lit n2 (.int 64 false 1) ty]) w n1 (.owned (.int 64 false i)) ∧
        OperandHolds σ (st.applyAll [.read n1 root [], .lit n2 (.int 64 false 1) ty]) w n2
          (.owned (.int 64 false 1)) := by
  simp only [State.actsFormed, Bool.and_eq_true, and_true] at formed
  obtain ⟨reads, lits⟩ := formed
  have wf1 := (perform_wf transfersExtend laws wf reads).2
  have wf2 := (perform_wf transfersExtend laws wf1 lits).2
  obtain ⟨fresh, ver, at_ver⟩ := read_version reads
  have typed := type ver at_ver
  have place : ∀ v, CoversUnder σ st a v → placeUnder σ st v root [] = some q := fun v covers =>
    whole_place covers plain (by rw [at_ver]; rfl) at_
  obtain ⟨t1, v1⟩ := named_covering (prior := prior) (a := a) (act := .read n1 root []) (name := n1)
    (h := .owned (.int 64 false i)) fun v _ covers => by
      obtain ⟨taken, content, value, t, type, typed⟩ := read_taken laws wf reads covers plain (place v covers) got
      refine ⟨taken, value, content, fun t' eq => ?_⟩
      cases Option.some.inj (type.symm.trans eq)
      exact typed
  obtain ⟨t2, v2⟩ := named_covering (prior := FromAct st (.read n1 root []) a a prior) (a := a) fun v _ _ =>
    lit_named laws wf1 lits (holds_typed laws one) a v
  have type1 : (st.perform (.read n1 root [])).tyOf ((st.perform (.read n1 root [])).canon n1) = some ty := by
    obtain ⟨n, mem, called, ofType, _⟩ := readPlace_found (path := []) (ty := ty) laws (readable_of_wf wf)
      (fresh_parts fresh).1 (fresh_alias fresh) at_ver (by rw [typed]; rfl)
    have eq : n.name = (st.perform (.read n1 root [])).canon n1 := called
    rw [← eq, ← ofType]
    exact tyOf_of_mem (wf_parts wf1).1 mem
  have formed2 : (st.perform (.read n1 root [])).actsFormed [.lit n2 (.int 64 false 1) ty] = true := by
    simp only [State.actsFormed, Bool.and_eq_true, and_true]
    exact lits
  refine ⟨_, t1.append t2, fun w holds covers => ?_⟩
  refine ⟨⟨value_kept laws t2 wf1 formed2 (fun act mem => by rw [List.mem_singleton.1 mem]; rfl)
      (fun v holds _ => v1 v holds) w holds covers, ty,
    type_kept laws wf1 formed2 (fun act mem => by rw [List.mem_singleton.1 mem]; rfl) type1, holds_typed laws fits⟩,
    ⟨v2 w holds, ty, ?_, holds_typed laws one⟩⟩
  have fresh2 : (st.perform (.read n1 root [])).fresh n2 = true := lits
  show ((st.perform (.read n1 root [])).addValue n2 (.lit (.int 64 false 1)) ty).tyOf
    (((st.perform (.read n1 root [])).addValue n2 (.lit (.int 64 false 1)) ty).canon n2) = some ty
  rw [addValue_canon_self (fresh_alias fresh2)]
  refine tyOf_of_mem (n := ⟨n2, .val (.lit (.int 64 false 1)), ty⟩) (wf_parts wf2).1 ?_
  show _ ∈ ((st.perform (.read n1 root [])).addValue n2 (.lit (.int 64 false 1)) ty).nodes
  rw [addValue_new_nodes _ n2 _ ty (fresh_parts fresh2).1]
  exact List.mem_cons_self

/-- What the store holds at a whole root has the type of the root's version. -/
theorem counter_fits (laws : StateLaws σ) {st : State σ} {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v)
    {root ver : String} {ty : σ.Ty} (plain : st.formal? root = none) (at_ver : st.rootVer root = some ver)
    (typed : st.tyOf ver = some ty) {q : Place} (at_ : a.place root = some q) {u : Owned}
    (got : a.store.get? q = some (.owned u)) : σ.typed u ty = true :=
  (version_holds (path := []) (el := ty) laws covers plain at_ver typed rfl
    (whole_place covers plain (by rw [at_ver]; rfl) at_) got).2.1

/-- The act of a row after acts that name its operands. -/
theorem row_after (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {a : ArrivalAt σ}
    {prior : SValuation → Prop} {name r : String} {args : List String} {ty : σ.Ty} {ws : List Owned}
    (formed : (Act.row name r args ty).formedIn st = true) (len : args.length = ws.length)
    (holds : ∀ w, prior w → CoversUnder σ st a w → ∀ x o, (x, o) ∈ args.zip ws → OperandHolds σ st w x (.owned o))
    {z : Owned} (gives : σ.apply r ws = some z) (typed : σ.typed z ty = true) :
    (∃ out, ActsTaken σ st [.row name r args ty] a a prior out ∧ ∀ w, out w →
      contentIn (evalAll σ w (st.perform (.row name r args ty))) ((st.perform (.row name r args ty)).canon name) =
        some (.owned z)) ∧
      (st.perform (.row name r args ty)).tyOf ((st.perform (.row name r args ty)).canon name) = some ty := by
  refine ⟨?_, ?_⟩
  · refine ⟨_, named_covering fun v from_ _ => ?_⟩
    obtain ⟨u, prior_, covers, keeps⟩ := from_
    refine row_named laws wf formed a len (fun x o mem => ?_) gives (holds_typed laws typed)
    have content := (holds u prior_ covers x o mem).1
    obtain ⟨n, inside, called⟩ := node_of_content content
    have same := keeps n inside
    rw [called, content] at same
    exact same.symm
  · have fresh : st.fresh name = true := by
      have parts : (st.fresh name && args.all st.readsVal && st.truthOperands r (args.map st.canon)) = true := formed
      simp only [Bool.and_eq_true] at parts
      exact parts.1.1
    obtain ⟨m, ys, found⟩ := applyRow_found laws wf fresh r args ty
    have eq : m.name = (st.perform (.row name r args ty)).canon name := found.called
    have typed := tyOf_of_mem (wf_parts (perform_wf transfersExtend laws wf formed).2).1 found.mem
    rw [found.type] at typed
    rw [← eq]
    exact typed

/-- A read of a whole root, a literal and a row leave the roots, their names and
the nodes as they were. -/
theorem sum_kept (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {n1 n2 n3 root r : String}
    {w : Owned} {args : List String} {ty : σ.Ty}
    (formed : st.actsFormed [.read n1 root [], .lit n2 w ty, .row n3 r args ty] = true) :
    Kept st (st.applyAll [.read n1 root [], .lit n2 w ty, .row n3 r args ty]) ∧
      ∀ n ∈ st.nodes, n ∈ (st.applyAll [.read n1 root [], .lit n2 w ty, .row n3 r args ty]).nodes := by
  simp only [State.actsFormed, Bool.and_eq_true, and_true] at formed
  obtain ⟨reads, lits, rows⟩ := formed
  have wf1 := (perform_wf transfersExtend laws wf reads).2
  have wf2 := (perform_wf transfersExtend laws wf1 lits).2
  have fresh1 := (read_version reads).1
  have fresh2 : (st.perform (.read n1 root [])).fresh n2 = true := lits
  have fresh3 : ((st.perform (.read n1 root [])).perform (.lit n2 w ty)).fresh n3 = true := by
    have parts : (((st.perform (.read n1 root [])).perform (.lit n2 w ty)).fresh n3 &&
        args.all ((st.perform (.read n1 root [])).perform (.lit n2 w ty)).readsVal &&
        ((st.perform (.read n1 root [])).perform (.lit n2 w ty)).truthOperands r
          (args.map ((st.perform (.read n1 root [])).perform (.lit n2 w ty)).canon)) = true := rows
    simp only [Bool.and_eq_true] at parts
    exact parts.1.1
  have one := (readPlace_named laws (readable_of_wf wf) (fresh_parts fresh1).1 (fresh_alias fresh1)
    (fresh_ne_entry fresh1) root []).spec
  have two := (readNamed_addValue (fresh_parts fresh2).1 (fresh_alias fresh2) (fresh_ne_entry fresh2) (.lit w) ty).spec
  have three := applyRow_spec _ n3 r args ty (fresh_parts fresh3).1 (fresh_ne_entry fresh3)
  obtain ⟨_, _, found⟩ := applyRow_found laws wf2 fresh3 r args ty
  exact ⟨(one.kept.trans two.kept).trans three.kept, fun n mem => found.kept n (two.sub n (one.sub n mem))⟩

end Acts

section Update

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt} {fn : SourceFn} {pi : PosInfo}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {name : String} {pos : SPos}
  {acc : List RowEvent}

/-- **The update of a counted loop.** Phase 3 of a `for` statement. -/
theorem for_next_takes (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 3, none⟩ pi rd fuel written)
    (kind : pi.stmt.prod = "for_stmt") {s0 : Tree} (stands : stmtAt fn.body pos = some s0) (is : s0.stmt = pi.stmt)
    {x : String} (binds : bindsIn pi.stmt 0 = [x]) {bound : List (String × Owned)}
    (reading : StateReading (R.source src) (R.params src) (R.stateParams src) bound)
    (plain : st0.formal? (binderName x (pos ++ [0])) = none)
    (type : ∀ ty, (R.stateParams src).litTy (.int 64 false 1) = some ty → ∀ ver,
      st0.rootVer (binderName x (pos ++ [0])) = some ver → st0.tyOf ver = some ty)
    (counts : ∀ i, a.store.get? (Place.binding f.readAct (binderName x (pos ++ [0]))) =
      some (.owned (.int 64 false i)) → IntTy.u64.mem i = true)
    (spare : Spare R src m f strand) (unnamed : ∀ r ∈ st0.roots, r.1 ≠ displacedName)
    (defined : ¬ R.SiteReached src)
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 3, none⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 3, none⟩ pi rd fuel a.store acc := by
  have early3 : (leavePhase 0 ≤ 3) = False := eq_false (by decide)
  have test : testKind? pi.stmt = none := by simp [testKind?, valueForm?, kind]
  have quiet := leaving_header stands (by rw [is]; exact kind) (.inr rfl)
  cases lit : (R.stateParams src).litTy (.int 64 false 1) with
  | none =>
    refine absurd ?_ row.some_
    simp only [stmtEdges, early3, test, kind, binds, lit, Option.getD_none, ↓reduceIte]
  | some ty =>
    have type := type ty lit
    have edges : stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, 3, none⟩ pi.stmt rd
        fuel = mkEdge fn ⟨name, pos, 3, none⟩ [] 0 (some ((pos, 2), [.header pos]))
          [.read s!"{pos}.{3} {"binder"}" (binderName x (pos ++ [0])) [],
            .lit s!"{pos}.{3} {"one"}" (.int 64 false 1) ty,
            .row s!"{pos}.{3} {"next"}" (rowKeyOf "+" []) [s!"{pos}.{3} {"binder"}", s!"{pos}.{3} {"one"}"] ty,
            .write (binderName x (pos ++ [0])) [] (.value s!"{pos}.{3} {"next"}") s!"{pos}.{3} {"binder next"}"]
          none [] := by
      simp only [stmtEdges, early3, test, kind, binds, lit, Option.getD_none, ↓reduceIte]
    generalize s!"{pos}.{3} {"binder"}" = n1 at edges
    generalize s!"{pos}.{3} {"one"}" = n2 at edges
    generalize s!"{pos}.{3} {"next"}" = n3 at edges
    generalize s!"{pos}.{3} {"binder next"}" = n4 at edges
    have own : referentBinding (binderName x (pos ++ [0])) = none := binder_own _ _
    generalize hroot : binderName x (pos ++ [0]) = root at edges own plain type counts
    have rootless : DescribeProof.Formed.Rootless [(.read n1 root [] : Act (R.setting src)), .lit n2 (.int 64 false 1) ty,
        .row n3 (rowKeyOf "+" []) [n1, n2] ty, .write root [] (.value n3) n4] := by
      intro act mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl <;> rfl
    have edge4 : OnEdge R src f st0 ([.read n1 root [], .lit n2 (.int 64 false 1) ty,
        .row n3 (rowKeyOf "+" []) [n1, n2] ty] ++ [.write root [] (.value n3) n4]) :=
      onEdge_of_made (fun e mem => row.listed e (by rw [edges]; exact mem)) (fun none_ => row.some_ (edges.trans none_))
        rootless.plain
    have edge3 := edge4.before
    have formed3 : st0.actsFormed [.read n1 root [], .lit n2 (.int 64 false 1) ty,
        .row n3 (rowKeyOf "+" []) [n1, n2] ty] = true := by
      obtain ⟨after, mem⟩ := edge3
      exact row.formed _ after mem
    have formed2 : st0.actsFormed [.read n1 root [], .lit n2 (.int 64 false 1) ty] = true ∧
        (Act.row n3 (rowKeyOf "+" []) [n1, n2] ty).formedIn
          (st0.applyAll [.read n1 root [], .lit n2 (.int 64 false 1) ty]) = true := by
      have parts := formed3
      rw [show ([.read n1 root [], .lit n2 (.int 64 false 1) ty, .row n3 (rowKeyOf "+" []) [n1, n2] ty] :
          List (Act (R.setting src))) = [.read n1 root [], .lit n2 (.int 64 false 1) ty] ++
            [.row n3 (rowKeyOf "+" []) [n1, n2] ty] from rfl, actsFormed_append, Bool.and_eq_true] at parts
      refine ⟨parts.1, ?_⟩
      simpa only [State.actsFormed, Bool.and_true] using parts.2
    have wf2 := acts_wellFormed row.laws row.wellFormed formed2.1
    obtain ⟨kept, sub⟩ := sum_kept row.laws row.wellFormed formed3
    unfold Takes
    have stood := begun.stood
    have place : a.place root = some (Place.binding f.readAct root) := by
      rw [begun.along.begins]
      exact reading_place own
    revert stood
    rw [edges]
    simp only [stmtRow, early3, kind, binds, List.headD_cons, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    rw [hroot]
    intro stood
    refine does_read row.plain stood fun h acc1 got stood => ?_
    revert stood
    split
    rotate_left
    · exact fun _ => does_outside fun owner => absurd owner (by decide +kernel)
    rename_i i
    intro stood
    have low := counts i got
    obtain ⟨_, ver, at_ver⟩ := read_version (st := st0) (name := n1) (root := root) (by
      have parts := formed2.1
      simp only [State.actsFormed, Bool.and_eq_true] at parts
      exact parts.1)
    have fits : (R.setting src).typed (.int 64 false i) ty = true := by
      obtain ⟨v, _, covers⟩ := begun.along.admits
      rw [← begun.along.begins] at covers
      exact counter_fits row.laws covers plain at_ver (type ver at_ver) place got
    obtain ⟨out2, taken2, ops⟩ := operands_taken (prior := held) row.laws row.wellFormed formed2.1 plain place got type
      (reading.types.one ty lit) fits
    have along2 : Along R src m prior s f st0 inputs [.read n1 root [], .lit n2 (.int 64 false 1) ty] a out2 :=
      begun.along.step taken2 fun _ => rfl
    have operands : ∀ w, out2 w →
        CoversUnder (R.setting src) (st0.applyAll [.read n1 root [], .lit n2 (.int 64 false 1) ty]) a w →
        ∀ y o, (y, o) ∈ [n1, n2].zip [Owned.int 64 false i, Owned.int 64 false 1] →
          OperandHolds (R.setting src) (st0.applyAll [.read n1 root [], .lit n2 (.int 64 false 1) ty]) w y
            (.owned o) := by
      intro w holds covers y o mem
      obtain ⟨first, second⟩ := ops w holds covers
      have mem : (y, o) ∈ [(n1, Owned.int 64 false i), (n2, Owned.int 64 false 1)] := mem
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
      rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact first
      · exact second
    cases sum : IntTy.u64.mem (i + 1) with
    | false =>
      have applies : (R.setting src).apply (rowKeyOf "+" []) [.int 64 false i, .int 64 false 1] = none := by
        rw [count_applies reading low, sum]
        rfl
      refine absurd (along2.site (rest := []) (act := .row n3 (rowKeyOf "+" []) [n1, n2] ty) edge3
        fun v holds covers => Or.inl ⟨rfl, Or.inl ⟨n3, rowKeyOf "+" [], [n1, n2], ty,
          [.int 64 false i, .int 64 false 1], rfl, rfl, operands v holds covers, applies, fun o ts spelled targs => ?_⟩⟩)
        defined
      rw [count_parts] at spelled targs
      have spelled : OpFamily.ofSpelling? "+" = some (.op o) := spelled
      rw [spell_add] at spelled
      cases spelled
      have targs : some [] = some ts := targs
      cases targs
      rw [count_domain low, sum]
    | true =>
      have applies : (R.setting src).apply (rowKeyOf "+" []) [.int 64 false i, .int 64 false 1] =
          some (.int 64 false (i + 1)) := by
        rw [count_applies reading low, sum]
        rfl
      have typed3 := reading.types.next ty _ _ lit fits applies
      obtain ⟨⟨out3, taken3, value3⟩, type3⟩ := row_after (prior := out2) (a := a) row.laws wf2 formed2.2
        (ws := [.int 64 false i, .int 64 false 1]) rfl operands applies typed3
      have along3 : Along R src m prior s f st0 inputs [.read n1 root [], .lit n2 (.int 64 false 1) ty,
          .row n3 (rowKeyOf "+" []) [n1, n2] ty] a out3 := along2.step taken3 fun _ => rfl
      have wf3 := acts_wellFormed row.laws row.wellFormed formed3
      have ver3 : (st0.applyAll [.read n1 root [], .lit n2 (.int 64 false 1) ty,
          .row n3 (rowKeyOf "+" []) [n1, n2] ty]).rootVer root = some ver := by
        unfold State.rootVer
        rw [kept.roots]
        exact at_ver
      have fit : (Act.write root [] (.value n3) n4).WritesTyped (st0.applyAll [.read n1 root [],
          .lit n2 (.int 64 false 1) ty, .row n3 (rowKeyOf "+" []) [n1, n2] ty]) := by
        intro t there
        obtain ⟨n, found, ofType⟩ := Extend.node?_of_tyOf (type ver at_ver)
        obtain ⟨mem, called⟩ := node?_mem found
        have node3 := node?_of_mem (wf_parts wf3).1 (sub n mem)
        rw [called] at node3
        unfold State.versionType at there
        rw [ver3, Option.bind_some, node3] at there
        obtain ⟨_, kind, _⟩ := n
        cases kind with
        | val _ => cases there
        | ver _ =>
          have there : some _ = some t := there
          cases there
          cases ofType
          exact type3
      have written3 : a.store.placeExists (Place.binding f.readAct root) = true → ∀ v, out3 v →
          CoversUnder (R.setting src) (st0.applyAll [.read n1 root [], .lit n2 (.int 64 false 1) ty,
            .row n3 (rowKeyOf "+" []) [n1, n2] ty]) a v →
          WrittenAt (st0.applyAll [.read n1 root [], .lit n2 (.int 64 false 1) ty,
            .row n3 (rowKeyOf "+" []) [n1, n2] ty]) v a (Place.binding f.readAct root)
            (some (.owned (.int 64 false (i + 1)))) (.write root [] (.value n3) n4) ∧
          WriteStands (st0.applyAll [.read n1 root [], .lit n2 (.int 64 false 1) ty,
            .row n3 (rowKeyOf "+" []) [n1, n2] ty]) v a (.write root [] (.value n3) n4) := fun _ v holds covers =>
        ⟨⟨whole_place covers (by rw [kept.formal?]; exact plain) (by rw [ver3]; rfl) place,
          (value3 v holds).symm, rfl⟩, own, (fun _ => rfl), fun y same => by
            cases same
            exact (valued_at (value3 v holds) type3 (holds_typed row.laws typed3)).2⟩
      have stood : Stood R src m s f st0 strand _ acc1 [.read n1 root [], .lit n2 (.int 64 false 1) ty,
          .row n3 (rowKeyOf "+" []) [n1, n2] ty] a :=
        ⟨stood.path, fun r mem => stood.valid r (by rw [kept.roots] at mem; exact mem),
          fun r mem => stood.entries r (by rw [kept.roots] at mem; exact mem)⟩
      revert stood
      split
      · exact fun _ => does_outside fun owner => absurd owner (by decide +kernel)
      · intro stood
        refine does_write row.writes row.ready row.at_ row.plain along3 edge4 fit written3 stood
          fun d out4 acc2 along4 stood _ _ => ?_
        have goes := row.goes (k := 0) (target := some ((pos, 2), [.header pos])) (owns := []) rootless.within
          (row.places along4 edge4 rootless) along4 stood.valid
        rw [header_row row.toAtPoint stands quiet] at goes
        exact goes
      · rename_i walk _
        intro stood
        refine does_displaced row along3 edge4 fit written3 spare
          (unnamed_after (fun act mem => rootless act (List.mem_append_left [_] mem)) unnamed)
          (unnamed_after rootless unnamed) stood fun d out4 t acc2 along4 left => ?_
        have goes := row.goesWith (k := 0) (target := some ((pos, 2), [.header pos])) (owns := [])
          (first := [(Place.binding f.readAct displacedName, walk)]) (fun y mem q ph n hn same => by
            rw [List.mem_singleton.1 mem] at same
            exact (row.bindings q ph n hn).2 (Root.binding.inj same).2.symm)
          rootless.within (row.places along4 edge4 rootless) along4 (left walk)
        rw [header_row row.toAtPoint stands quiet] at goes
        exact goes

end Update

end FormsProof

end Kernel

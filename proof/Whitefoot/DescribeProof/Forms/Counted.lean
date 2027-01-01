module

public import Whitefoot.DescribeProof.Expressions.RowReads
public import Whitefoot.DescribeProof.Forms.Scopes
public import Whitefoot.DescribeProof.Forms.Emptied
public import Whitefoot.DescribeProof.Forms.Names

/-!
# The preheader of a counted loop (part L8, #2122)

A counted loop's first row evaluates both endpoints, keeps them in the hidden
captures and sets the binder from the lower one, which it reads back
[GRAM-13]. Its edge has an act for each of the three bindings and none for that
read: a read changes neither the store nor which references are valid
(`does_read`). The row ends at the loop's header, where the bindings the edge
leaves are still in scope (`leaving_header`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof.Formed

/-! ## A read that no act makes -/

section Read

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt}
  {st0 : State (R.setting src)} {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)}
  {strand : Strand SourcePt} {acc : List RowEvent}

/-- A read of the row beside no act: the arrival stays, and the row goes on with
what its store holds there. -/
theorem does_read (plain : strand.reach.redirect = []) {p : Place} {k : Held → Row SourcePt} {Site : Prop}
    {Post : Store → List RowEvent → Control SourcePt → Prop}
    (stood : Stood R src m s f st0 strand (.read p k) acc done a)
    (rest : ∀ h acc, a.store.get? p = some h → Stood R src m s f st0 strand (k h) acc done a →
      Does strand.reach Post Site (k h) a.store acc) :
    Does strand.reach Post Site (.read p k) a.store acc := by
  have same : p.redirectBy strand.reach.redirect = p := by rw [plain]; rfl
  have unread : ∀ why, "a read of a place that does not exist, holds no value or does not admit it" = why →
      stuckOwner why = some .operations → Site := by
    intro why eq owner
    rw [← eq, read_owned] at owner
    cases owner
  cases hd : ({ kind := .read, place := p } : Access).defined a.store strand.reach.holding with
  | false =>
    refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, same, hd] at eq
    · cases eq
    · exact unread why (RowResult.stuck.inj eq)
  | true =>
    cases hg : a.store.get? p with
    | none =>
      refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, same, hd, hg] at eq
      · cases eq
      · exact unread why (RowResult.stuck.inj eq)
    | some h =>
      have move : RowAdvance strand.reach (.read p k) a.store { kind := .read, place := p }
          [.access { kind := .read, place := p } none] (k h) a.store := .read (by rw [same]) hd hg
      have rest := rest h (acc ++ [.access { kind := .read, place := p } none]) hg
        ⟨.step stood.path move,
          (DescribeProof.validAs_reads fun e mem => by
            rw [List.mem_singleton.1 mem]
            exact rfl).2 stood.valid,
          (DescribeProof.entriesValidAs_reads fun e mem => by
            rw [List.mem_singleton.1 mem]
            exact rfl).2 stood.entries⟩
      refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, same, hd, hg] at eq
      · exact rest.1 t' events c eq
      · exact rest.2 why eq

end Read

/-! ## The loop's bindings -/

theorem binder_apart {x y : String} (pos : SPos) (ne : x ≠ y) : binderName x pos ≠ binderName y pos := by
  intro e
  have e := congrArg String.toList e
  unfold binderName at e
  rw [String.toList_append, String.toList_append, String.toList_append, String.toList_append] at e
  exact ne (String.toList_inj.1 (List.append_cancel_right (List.append_cancel_right e)))

theorem captures_apart (pos : SPos) : hiddenName "lower" pos ≠ hiddenName "upper" pos :=
  binder_apart pos (by decide +kernel)

/-- A binding written whole holds the value, and every other root what it held. -/
theorem put_binding {s t : Store} {act : ActId} {x : String} {h : Held}
    (put : s.put (Place.binding act x) (some h) = some t) :
    t.get? (Place.binding act x) = some h ∧
      ∀ y, y ≠ x → t.get? (Place.binding act y) = s.get? (Place.binding act y) := by
  have eq : some (s.setRoot (.binding act x) (some h)) = some t := put
  cases eq
  exact ⟨Store.root?_setRoot_self _ _ _, fun y ne =>
    Store.root?_setRoot_other _ _ fun e => ne (Root.binding.inj e).2⟩

/-- An act of a binding writes at the binding, after acts that place it not. -/
theorem declares_after {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {held : SValuation → Prop}
    {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)}
    (places : ∀ r, a.place r = (R.reading src m prior s f).place r) {x root v ver : String}
    (own : referentBinding root = none) {h : Held}
    (value : ∀ w, held w → CoversUnder (R.setting src) (st0.applyAll done) a w →
      contentIn (evalAll (R.setting src) w (st0.applyAll done)) ((st0.applyAll done).canon v) = some h ∧
        ValueTyped (st0.applyAll done) w v) :
    ∀ w, held w → CoversUnder (R.setting src) (st0.applyAll done) a w →
      WrittenAt (st0.applyAll done) w a (Place.binding f.readAct root) (some h) (.declare x root v ver) ∧
        WriteStands (st0.applyAll done) w a (.declare x root v ver) :=
  fun w holds covers => ⟨⟨own, (places root).trans (reading_place own), (value w holds covers).1.symm, rfl⟩,
    (value w holds covers).2⟩

/-! ## The way to the header -/

/-- No binding leaves scope on the way to a counted loop's header from its
preheader or its update. -/
theorem leaving_header {fn : SourceFn} {pos : SPos} {s0 : Tree} (stands : stmtAt fn.body pos = some s0)
    (kind : s0.stmt.prod = "for_stmt") {phase : Nat} (from_ : phase = 0 ∨ phase = 3) :
    leavingRootsBy posInfo fn pos phase pos 2 [] = [] := by
  have form : valueForm? s0.stmt = none := by simp [valueForm?, kind]
  have binds : bindsAfter s0 = [] := by simp [bindsAfter, kind]
  have within : ∀ b ∈ scopeOfPoint fn pos 0, b ∈ scopeOfPoint fn pos 2 := by
    intro b mem
    unfold scopeOfPoint at mem ⊢
    simp only [stands, kind, binds, List.reverse_nil, List.map_nil] at mem ⊢
    exact List.mem_append_right _ (by simpa using mem)
  unfold leavingRootsBy pointScopeBy posInfo
  rcases from_ with rfl | rfl
  · simp only [stands, Option.map_some, form, kind]
    simpa [leavePhase] using within
  · simp only [stands, Option.map_some, form, kind]
    simp [leavePhase]

section Counted

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt} {fn : SourceFn} {pi : PosInfo}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {name : String} {pos : SPos}
  {acc : List RowEvent}

/-- Where nothing leaves scope on the way to the header, the row that goes there
is this one. -/
theorem header_row {phase : Nat} (row : AtPoint R src m s f st0 strand fn ⟨name, pos, phase, none⟩ pi rd fuel)
    {s0 : Tree} (stands : stmtAt fn.body pos = some s0) (quiet : leavingRootsBy posInfo fn pos phase pos 2 [] = [])
    (first : List (Place × (Owned → List ObjId))) :
    edge (fun q _ => q) (R.params src) posInfo fn f.readAct pos phase [] (some ((pos, 2), [.header pos])) first =
      .finish (match first with
        | [] => .goto ⟨name, pos, 2, none⟩
        | _ => .scopeExit [] first ⟨name, pos, 2, none⟩) := by
  have none_ : ∀ pt, (R.params src).release pt f.readAct [] = [] := fun pt =>
    List.eq_nil_iff_forall_not_mem.2 fun e mem => by
      obtain ⟨_, no, _⟩ := row.released pt [] e mem
      cases no
  have named : name = fn.name := row.named
  unfold edge
  rw [Option.map_some, stays_here stands]
  dsimp only
  rw [quiet, none_, List.append_nil, named]
  cases first <;> simp

/-- An atom on its own is evaluated as the expression it is. -/
theorem atom_row {P : Type} {prm : RowParams} {source : Source} {act : ActId} {scope : List (String × String)}
    {n : Tree} (is : n.prod = "atom") (k : Held → Row P) :
    withAtom prm source act scope fuel n k = withExpr prm source act scope fuel (atomExpr n) k := by
  cases n with
  | leaf t => exact absurd is (by simp [Tree.prod])
  | node p ks =>
    have is : p = "atom" := is
    subst is
    simp [withExpr, atomExpr, Tree.kids]

theorem endpoint_atom_acts {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {source : Source} {rd : ActReads σ}
    {tag : String} {n : Tree} (is : n.prod = "atom") :
    atomActs rd tag fuel n = exprActs prm sp source rd σ.truth fuel tag (atomExpr n) := by
  cases n with
  | leaf t => exact absurd is (by simp [Tree.prod])
  | node p ks =>
    have is : p = "atom" := is
    subst is
    simp [exprActs, atomExpr, Tree.kids]

/-- The acts of a binding name nothing. -/
theorem names_declare {σ : StateSetting} {x root v ver : String} :
    ∀ act ∈ [(.declare x root v ver : Act σ)], naming act = true := fun act mem => by
  rw [List.mem_singleton.1 mem]
  rfl

theorem for_takes (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 0, none⟩ pi rd fuel written)
    (first : f.point.phase = 0) (kind : pi.stmt.prod = "for_stmt") {s0 : Tree} (stands : stmtAt fn.body pos = some s0) (is : s0.stmt = pi.stmt)
    {b lo hi : Tree} {x : String} (binding : pi.stmt.kids.find? (·.prod == "for_binding") = some b)
    (atoms : b.kids.filter (·.prod == "atom") = [lo, hi]) (binds : bindsIn pi.stmt 0 = [x])
    (inside : ∀ e ∈ [lo, hi], (f.point.pos, written (atomExpr e)) ∈ typedExprs fn)
    (given : ∀ e ∈ [lo, hi], (rd.exprTy (atomExpr e)).isSome = true)
    (direct : ∀ e ∈ [lo, hi], borrowedOutright (atomExpr e) = none)
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 0, none⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 0, none⟩ pi rd fuel a.store acc := by
  have test : testKind? pi.stmt = none := by simp [testKind?, valueForm?, kind]
  have quiet := leaving_header stands (by rw [is]; exact kind) (.inl rfl)
  have isLo : lo.prod = "atom" := by
    have mem : lo ∈ b.kids.filter (·.prod == "atom") := by rw [atoms]; exact List.mem_cons_self
    simpa using (List.mem_filter.1 mem).2
  have isHi : hi.prod = "atom" := by
    have mem : hi ∈ b.kids.filter (·.prod == "atom") := by
      rw [atoms]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    simpa using (List.mem_filter.1 mem).2
  cases lower : atomActs rd s!"{pos}.{0} {"lower value"}" fuel lo with
  | none =>
    refine absurd ?_ row.some_
    simp only [stmtEdges, early0, test, kind, binding, binds, atoms, lower, Option.getD_none, ↓reduceIte]
  | some found =>
    obtain ⟨las, l⟩ := found
    cases upper : atomActs rd s!"{pos}.{0} {"upper value"}" fuel hi with
    | none =>
      refine absurd ?_ row.some_
      simp only [stmtEdges, early0, test, kind, binding, binds, atoms, lower, upper, Option.getD_none, ↓reduceIte]
    | some found =>
      obtain ⟨uas, u⟩ := found
      have edges : stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, 0, none⟩ pi.stmt rd
          fuel = mkEdge fn ⟨name, pos, 0, none⟩ [] 0 (some ((pos, 2), [.header pos]))
            (las ++ uas ++ [.declare "#lower" (hiddenName "lower" pos) l s!"{pos}.{0} {"lower"}",
              .declare "#upper" (hiddenName "upper" pos) u s!"{pos}.{0} {"upper"}",
              .declare x (binderName x (pos ++ [0])) l s!"{pos}.{0} {"binder"}"]) none [] := by
        simp only [stmtEdges, early0, test, kind, binding, binds, atoms, lower, upper, Option.getD_none, ↓reduceIte]
      rw [endpoint_atom_acts (prm := R.params src) (sp := R.stateParams src) (source := R.source src) isLo] at lower
      rw [endpoint_atom_acts (prm := R.params src) (sp := R.stateParams src) (source := R.source src) isHi] at upper
      have rootlessLo := expr_rootless lower
      have rootlessHi := expr_rootless upper
      have rootless := rootless_append rootlessLo rootlessHi
      generalize hd1 : (.declare "#lower" (hiddenName "lower" pos) l s!"{pos}.{0} {"lower"}" : Act (R.setting src)) =
        d1 at edges
      generalize hd2 : (.declare "#upper" (hiddenName "upper" pos) u s!"{pos}.{0} {"upper"}" : Act (R.setting src)) =
        d2 at edges
      generalize hd3 : (.declare x (binderName x (pos ++ [0])) l s!"{pos}.{0} {"binder"}" : Act (R.setting src)) =
        d3 at edges
      have edge3 : OnEdge R src f st0 (las ++ uas ++ [d1] ++ [d2] ++ [d3]) := by
        have made := onEdge_of_made (fun e mem => row.listed e (by rw [edges]; exact mem))
          (by rw [← edges]; exact row.some_) (plain_append rootless.plain
            (plain_cons (by rw [← hd1]; rfl) (plain_cons (by rw [← hd2]; rfl)
              (plain_cons (by rw [← hd3]; rfl) plain_nil))))
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using made
      have edge2 := edge3.before
      have edge1 := edge2.before
      have edgeHi := edge1.before
      have edgeLo := edgeHi.before
      -- The states along the edge are formed.
      have along_ : ∀ {xs ys : List (Act (R.setting src))}, OnEdge R src f st0 (xs ++ ys) →
          (st0.applyAll xs).WellFormed = true ∧ (st0.applyAll xs).actsFormed ys = true := by
        intro xs ys on
        obtain ⟨after, mem⟩ := on
        have formed := row.formed _ after mem
        rw [actsFormed_append, Bool.and_eq_true] at formed
        exact ⟨acts_wellFormed row.laws row.wellFormed formed.1, formed.2⟩
      unfold Takes
      have stood := begun.stood
      revert stood
      rw [edges]
      simp only [stmtRow, early0, kind, binding, binds, atoms, row.scope, row.fuels, BEq.rfl, List.headD_cons,
        ↓reduceIte]
      rw [atom_row isLo]
      intro stood
      refine does_expr row.expressions row.ordinary row.ready row.at_ row.fn_ row.reads (inside lo List.mem_cons_self)
        (by rw [row.whole rfl first]; exact .plain) lower
        begun.along edgeLo stood (fun borrow => absurd (direct lo List.mem_cons_self) borrow) ?_
      intro h1 a1 out1 acc1 along1 _ stood value1
      rw [List.nil_append] at along1 stood value1
      rw [atom_row isHi] at stood ⊢
      refine does_expr row.expressions row.ordinary row.ready row.at_ row.fn_ row.reads
        (inside hi (List.mem_cons_of_mem _ List.mem_cons_self)) (by rw [row.whole rfl first]; exact .plain) upper along1 edgeHi stood
        (fun borrow => absurd (direct hi (List.mem_cons_of_mem _ List.mem_cons_self)) borrow) ?_
      intro h2 a2 out2 acc2 along2 walked stood value2
      have value1 := valued_kept row.laws walked (along_ edgeHi).1 (along_ edgeHi).2 rootlessHi
        fun v holds covers => ⟨(value1 v holds covers).1, (value1 v holds covers).2 (given lo List.mem_cons_self)⟩
      have value2 := fun v holds covers => And.intro (value2 v holds covers).1
        ((value2 v holds covers).2 (given hi (List.mem_cons_of_mem _ List.mem_cons_self)))
      rw [← State.applyAll_append] at value1
      have places2 := row.places along2 edgeHi rootless
      revert stood
      split
      rotate_left
      · exact fun _ => does_outside fun owner => absurd owner (by decide +kernel)
      intro stood
      -- The lower endpoint's capture.
      refine does_write_taken row.writes row.ready row.at_ row.plain along2 edge1 (by rw [← hd1]; trivial)
        (fun _ => by rw [← hd1]; exact declares_after places2 (binder_own _ _) value1) stood
        fun a3 out3 acc3 along3 taken3 stood put3 kept3 => ?_
      have places3 : ∀ r, a3.place r = (R.reading src m prior s f).place r := fun r =>
        (congrFun kept3 r).trans (places2 r)
      have value2 := named_valued_kept row.laws taken3 (along_ edge1).1 (along_ edge1).2
        (by rw [← hd1]; exact names_declare) value2
      have value1 := named_valued_kept row.laws taken3 (along_ edge1).1 (along_ edge1).2
        (by rw [← hd1]; exact names_declare) value1
      rw [← State.applyAll_append] at value1 value2
      -- The upper endpoint's.
      refine does_write_taken row.writes row.ready row.at_ row.plain along3 edge2 (by rw [← hd2]; trivial)
        (fun _ => by rw [← hd2]; exact declares_after places3 (binder_own _ _) value2) stood
        fun a4 out4 acc4 along4 taken4 stood put4 kept4 => ?_
      have places4 : ∀ r, a4.place r = (R.reading src m prior s f).place r := fun r =>
        (congrFun kept4 r).trans (places3 r)
      have value1 := named_valued_kept row.laws taken4 (along_ edge2).1 (along_ edge2).2
        (by rw [← hd2]; exact names_declare) value1
      rw [← State.applyAll_append] at value1
      -- The binder takes what the lower endpoint's capture holds.
      refine does_read row.plain stood fun h acc5 got stood => ?_
      rw [(put_binding put4).2 _ (captures_apart pos), (put_binding put3).1] at got
      obtain rfl := Option.some.inj got
      refine does_write row.writes row.ready row.at_ row.plain along4 edge3 (by rw [← hd3]; trivial)
        (fun _ => by rw [← hd3]; exact declares_after places4 (binder_own _ _) value1) stood
        fun a5 out5 acc6 along5 stood _ kept5 => ?_
      have goes := row.goes (k := 0) (target := some ((pos, 2), [.header pos])) (owns := [])
        (within_append (within_append (within_append rootless.within (within_one (by rw [← hd1]; rfl)))
          (within_one (by rw [← hd2]; rfl))) (within_one (by rw [← hd3]; rfl)))
        (fun r => (congrFun kept5 r).trans (places4 r)) along5 stood.valid
      rw [header_row row.toAtPoint stands quiet] at goes
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using goes

end Counted

end FormsProof

end Kernel

module

public import Whitefoot.DescribeProof.Forms.PlaceMatched

/-!
# A match on a value a reference goes to (part L8, #2122)

A scrutinee that is a reference, or whose place steps through one, stays where it
is [OWN-13]. The row finds the place, reads its value to choose the arm, and
binds the arm's names to references to the payloads. The acts read the value, say
what the arm's pattern says of it, form a reference to each payload and declare
the binders (`reference_match_takes`).

That forming a reference to a payload of a place the row has found is taken, and
gives what the row binds, is a fact of the evaluation of places as a read's is
(`PlaceReads`): `PlaceForms` states it, and `FoundPlacesForm`
(`Forms/PlacePremises.lean`) of every machine an execution reaches.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed StateProof.Extend StateProof.ValueActs

section Part

variable {σ : StateSetting}

/-- The act that forms a reference of the type `ty` to the part a step leads to
below the place. -/
def _root_.Kernel.PlaceAt.partForm (q : PlaceAt) (name : String) (step : SStep) (ty : σ.Ty) : Option (Act σ) :=
  match q.root with
  | some root => some (.form name root (q.path ++ [step]) ty none)
  | none => q.through.map fun ref => .refPart name ref (q.path ++ [step]) ty

theorem partForm_quiet {q : PlaceAt} {name : String} {step : SStep} {ty : σ.Ty} {act : Act σ}
    (h : q.partForm name step ty = some act) : act.quiet = true ∧ naming act = true ∧ rooting act = false := by
  unfold PlaceAt.partForm at h
  split at h
  · cases h
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨rfl, rfl, rfl⟩

/-- An arm of a match through a reference takes a payload by forming a reference
to it at the place. -/
theorem through_payloads {rd : ActReads σ} {fuel : Nat} {v : String} {c : Tree} {ps : List Tree}
    (is : scrutineeThrough? c = some (.node "place" ps)) {as : List (Act σ)} {q : PlaceAt} {value : Act σ}
    (place : placeActs rd v fuel (.node "place" ps) = some (as, q)) (whole : q.reading v = some value)
    {refOf : σ.Ty → Option σ.Ty} {tmp : String} {m : Matched σ} (from_ : matchedOf rd refOf fuel tmp v c = some m) :
    m.hold = [] ∧ m.drop = [] ∧ ∀ name variant field take, m.payload name variant field = some take →
      ∃ ty, q.partForm name (.payload variant field) ty = some take := by
  have dis : dispatchedExpr c = .node "expr" [.node "atom" [.node "place" ps]] := by
    unfold dispatchedExpr
    rw [is]
  unfold matchedOf at from_
  rw [dis] at from_
  simp only [Tree.kids, Tree.prod, is, Option.isSome_some, BEq.rfl, place, Option.bind_some, ↓reduceIte] at from_
  cases root : q.root with
  | some r =>
    cases thr : q.through with
    | none =>
      simp only [root, thr, Option.none_or, Option.some.injEq] at from_
      subst from_
      refine ⟨rfl, rfl, fun name variant field take h => ?_⟩
      obtain ⟨ty, _, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨ty, by simp only [PlaceAt.partForm, root]⟩
    | some ref =>
      simp only [root, thr, Option.some_or, Option.some.injEq] at from_
      subst from_
      refine ⟨rfl, rfl, fun name variant field take h => ?_⟩
      obtain ⟨ty, _, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨ty, by simp only [PlaceAt.partForm, root]⟩
  | none =>
    cases thr : q.through with
    | none => simp [PlaceAt.reading, root, thr] at whole
    | some ref =>
      simp only [root, thr, Option.some_or, Option.some.injEq] at from_
      subst from_
      refine ⟨rfl, rfl, fun name variant field take h => ?_⟩
      obtain ⟨ty, _, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨ty, by simp only [PlaceAt.partForm, root, thr, Option.map_some]⟩

/-- An arm of a value that stays at `h` has each binder written with a reference
to the payload there. -/
theorem armWrites_through {prm : RowParams} {src : Source} {act : ActId} {pos : SPos} {k : Nat} {a : Tree} {t : Tok}
    {rest : List Tree} {tag : Nat} {fields : List String} {v : Owned} {h : KeyedPlace} (kids : a.kids = .leaf t :: rest)
    (arm : prm.arm src a = some (tag, fields)) :
    armWrites prm src act pos k (some a) (some h) v = (armBinders a).filterMap fun x =>
      (fields.findIdx? (· == x.1)).bind fun i =>
        ((partsOf v)[i]?.bind id).map fun _ =>
          (Place.binding act (binderName x.2 (pos ++ [k])), (h.below [i]).borrowed) := by
  simp only [armWrites, Option.bind_some, kids, firstLeaf?, arm]

end Part

section Step

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {m : Machine SourcePt}
  {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {a b : ArrivalAt (R.setting src)} {strand : Strand SourcePt} {fn : SourceFn} {pi : PosInfo}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {name : String} {pos : SPos}
  {caller : Option SiteCaller} {acc : List RowEvent} {done : List (Act (R.setting src))}

variable (R src m prior s f st0 inputs strand fn rd fuel written) in
/-- The forming of a reference to a part of the value at a found place is taken,
after other acts that place no root, give none a new version and change no store.
The value has the part. The name stands for a reference of its type to that
part, with the keys the walk carried to the place. -/
structure PlaceForms : Prop where
  part : ∀ {p tag acts q place done b held acc},
    Found R src m prior s f st0 inputs strand fn rd fuel written p tag acts q place done b held acc →
    ∀ {mid out}, Steady mid → ActsTaken (R.setting src) (st0.applyAll done) mid b b held out →
    ∀ {t}, q.ReadAs (st0.applyAll done) t → ∀ {v}, b.store.get? place.place = some (.owned v) →
    ∀ {step i}, StepsTo (R.setting src) t v step i → ∀ {name ty act}, q.partForm name step ty = some act →
    OnEdge R src f st0 (done ++ mid ++ [act]) →
    (∃ u, (partsOf v)[i]? = some (some u)) ∧
      ∃ last, ActsTaken (R.setting src) (st0.applyAll (done ++ mid)) [act] b b out last ∧
        ∀ w, last w → CoversUnder (R.setting src) (st0.applyAll (done ++ mid ++ [act])) b w →
          contentIn (evalAll (R.setting src) w (st0.applyAll (done ++ mid ++ [act])))
              ((st0.applyAll (done ++ mid ++ [act])).canon name) =
                some (place.below [i]).borrowed ∧
            ValueTyped (st0.applyAll (done ++ mid ++ [act])) w name

/-- Acts that each name a value are taken one after the other, and at the end
each name has its value, one of the name's type. -/
theorem named_taken {stmt : Tree} (row : AtReads R src env entryStart m prior s f st0 strand fn stmt rd fuel written)
    {b : ArrivalAt (R.setting src)} (given : PartTaken (R.setting src) → Held) :
    ∀ (xs : List (PartTaken (R.setting src))) (mid : List (Act (R.setting src))) {out : SValuation → Prop},
      Steady mid →
      ActsTaken (R.setting src) (st0.applyAll done) mid b b held out →
      (∀ y ∈ xs, y.act.quiet = true ∧ naming y.act = true ∧ rooting y.act = false) →
      (∀ y ∈ xs, ∀ mid out, Steady mid → ActsTaken (R.setting src) (st0.applyAll done) mid b b held out →
        OnEdge R src f st0 (done ++ mid ++ [y.act]) →
        ∃ last, ActsTaken (R.setting src) (st0.applyAll (done ++ mid)) [y.act] b b out last ∧
          ∀ w, last w → CoversUnder (R.setting src) (st0.applyAll (done ++ mid ++ [y.act])) b w →
            contentIn (evalAll (R.setting src) w (st0.applyAll (done ++ mid ++ [y.act])))
                ((st0.applyAll (done ++ mid ++ [y.act])).canon y.name) = some (given y) ∧
              ValueTyped (st0.applyAll (done ++ mid ++ [y.act])) w y.name) →
      OnEdge R src f st0 (done ++ mid ++ xs.map PartTaken.act) →
      ∃ last, ActsTaken (R.setting src) (st0.applyAll (done ++ mid)) (xs.map PartTaken.act) b b out last ∧
        ∀ y ∈ xs, ∀ w, last w → CoversUnder (R.setting src) (st0.applyAll (done ++ mid ++ xs.map PartTaken.act)) b w →
          contentIn (evalAll (R.setting src) w (st0.applyAll (done ++ mid ++ xs.map PartTaken.act)))
              ((st0.applyAll (done ++ mid ++ xs.map PartTaken.act)).canon y.name) = some (given y) ∧
            ValueTyped (st0.applyAll (done ++ mid ++ xs.map PartTaken.act)) w y.name
  | [], _, out, _, _, _, _, _ => ⟨out, .nil _ _ _, fun _ mem => nomatch mem⟩
  | y :: xs, mid, out, steady, taken, shapes, each, edge => by
    have one_ : done ++ mid ++ [y.act] = done ++ (mid ++ [y.act]) := List.append_assoc _ _ _
    have all_ : done ++ mid ++ (y :: xs).map PartTaken.act = done ++ (mid ++ [y.act]) ++ xs.map PartTaken.act := by simp
    rw [all_] at edge
    have first := edge.before
    obtain ⟨quiet, names, _⟩ := shapes y List.mem_cons_self
    obtain ⟨l1, one, value⟩ := each y List.mem_cons_self mid out steady taken (by rw [one_]; exact first)
    have still : Steady (mid ++ [y.act]) := steady_append steady (steady_one (by rw [quiet, names]; rfl))
    have after : ActsTaken (R.setting src) (st0.applyAll done) (mid ++ [y.act]) b b held l1 := by
      refine taken.append ?_
      rw [State.applyAll_append] at one
      exact one
    obtain ⟨last, rest, values⟩ := named_taken row given xs (mid ++ [y.act]) still after
      (fun z mem => shapes z (List.mem_cons_of_mem _ mem)) (fun z mem => each z (List.mem_cons_of_mem _ mem)) edge
    have state : st0.applyAll (done ++ (mid ++ [y.act])) = (st0.applyAll (done ++ mid)).applyAll [y.act] := by
      rw [← List.append_assoc, State.applyAll_append]
    refine ⟨last, ?_, fun z mem => ?_⟩
    · refine one.append ?_
      rw [state] at rest
      exact rest
    · rw [all_]
      rcases List.mem_cons.1 mem with rfl | mem
      · obtain ⟨more, listed⟩ := edge
        have formed := row.formed _ more listed
        rw [actsFormed_append, Bool.and_eq_true] at formed
        rw [one_] at value
        intro w holds covers
        rw [State.applyAll_append] at covers ⊢
        exact valued_kept row.laws rest (acts_wellFormed row.laws row.wellFormed formed.1) formed.2
          (fun act mem => by
            obtain ⟨z, inside, eq⟩ := List.mem_map.1 mem
            rw [← eq]
            exact (shapes z (List.mem_cons_of_mem _ inside)).2.2) value w holds covers
      · exact values z mem

set_option maxHeartbeats 1000000 in
/-- The row of a match on a value a reference goes to goes on by the edge of the
arm it enters. -/
theorem reference_match_takes
    (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 0, caller⟩ pi rd fuel written)
    (reads : PlaceReads R src m prior s f st0 inputs strand fn rd fuel written)
    (forms : PlaceForms R src m prior s f st0 inputs strand fn rd fuel written)
    (self : pi.stmt.stmt = pi.stmt) (loops : pi.stmt.prod ≠ "for_stmt") (holds : pi.stmt.prod ≠ "atomic_stmt")
    (test : (testKind? pi.stmt).getD pi.stmt.prod = "match_stmt") {c : Tree}
    (expr : ((valueForm? pi.stmt).getD pi.stmt).kids.find? (·.prod == "expr") = some c)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name c = none)
    {ps : List Tree} (is : scrutineeThrough? c = some (.node "place" ps))
    (origin : RowOrigin R src f fn rd f.point.pos written (.node "place" ps))
    (steps : stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo ⟨name, pos, 0, caller⟩ f.readAct fn pi =
      withPlace (R.params src) (R.source src) f.readAct pi.scope pi.fuel (.node "place" ps) fun q =>
        .read q.place (dispatched (R.params src) (R.source src) f.readAct fn ⟨name, pos, 0, caller⟩ pi.stmt [] pi.next
          (some q)))
    (measure : rd.measure (.node "place" ps) = none)
    (within : Walked fn f.point.pos written (.node "place" ps))
    (inside : (f.point.pos, written (placeExpr (.node "place" ps))) ∈ typedExprs fn) {ty : (R.setting src).Ty}
    (typed : rd.exprTy (placeExpr (.node "place" ps)) = some ty)
    (fits : ∀ v, (R.setting src).typed v ty = true →
      SelectsArm (R.setting src) (R.params src) (R.source src) (armsOf pi.stmt) ty v)
    (arms : ArmsRead (R.setting src) (R.params src) (R.source src) (armsOf pi.stmt) ty)
    (stays : ∀ k, leavesAtomic fn.body pos pos (leavePhase k) = false)
    (quiet : ∀ k, leavingRootsBy posInfo fn pos 0 pos (leavePhase k)
      ((boundIn pi.stmt k (pos ++ [k])).map (·.2)) = [])
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 0, caller⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 0, caller⟩ pi rd fuel a.store acc := by
  rcases matched_edges (prm := R.params src) (sp := R.stateParams src) (src := R.source src) (fn := fn) (name := name)
    (pos := pos) (caller := caller) (rd := rd) (fuel := fuel) test expr declared with none_ | ⟨acts, v0, gives, all_⟩
  · exact absurd none_ row.some_
  have next : pi.next = followingWith fn.body pos := row.next
  have dis : dispatchedExpr c = placeExpr (.node "place" ps) := by
    unfold dispatchedExpr
    rw [is]
    rfl
  obtain ⟨tag, isTag⟩ : ∃ tag, tag = s!"{pos}.{0} {"scrutinee"}" := ⟨_, rfl⟩
  rw [dis, ← isTag] at gives
  have atom : atomActs rd tag fuel (.node "atom" [.node "place" ps]) = some (acts, v0) := by
    unfold exprActs at gives
    exact gives
  obtain ⟨n, as, q, value, isFuel, place0, whole, rfl, rfl⟩ := atomActs_place measure atom
  have place : placeActs rd v0 fuel (.node "place" ps) = some (as, q) := by
    rw [isFuel]
    exact (RootTypes.walks_more rd n).place _ _ _ place0
  obtain ⟨last, first_⟩ := cut_ends (moved := false) (as := as) (ends := []) whole (.inl ⟨rfl, rfl⟩)
  have edges := all_ [] last
  rw [first_] at edges
  -- What the edge of an arm adds.
  obtain ⟨armed, isArmed⟩ : ∃ armed, armed = armedSteps (R.params src) (R.source src) pi.stmt pos
      (fun tag => s!"{pos}.{0} {tag}") [] v0
      (matchedOf rd (R.stateParams src).refOf fuel (binderName "%scrutinee" pos) v0 c) := ⟨_, rfl⟩
  rw [← isArmed] at edges
  have some_ : armed ≠ [] := fun nil => row.some_ (by rw [edges, nil]; rfl)
  rw [isArmed] at some_
  obtain ⟨pats, patterns, has, adds⟩ := armed_at self loops holds some_
  rw [← isArmed] at has adds
  have shape : ∀ (k : Nat) (x : _), armed[k]? = some x → ∃ (b : Tree)
      (zs : List ((String × String) × Act (R.setting src) × Act (R.setting src))),
      (armsOf pi.stmt)[k]? = some b ∧
      x.1 = .arm v0 pats k s!"{pos}.{0} {s!"arm {k}"}" :: (zs.map (·.2.1) ++ zs.map (·.2.2)) ∧
      armBinders b = zs.map Prod.fst ∧ x.2 = (boundIn pi.stmt k (pos ++ [k])).map (·.2) ∧
      ∀ z ∈ zs, ∃ t rest, b.kids = .leaf t :: rest ∧
        (∃ ty, q.partForm (armName pos k s!"payload {z.1.2}") (.payload t.text z.1.1) ty = some z.2.1) ∧
        z.2.2 = .declare z.1.2 (binderName z.1.2 (pos ++ [k])) (armName pos k s!"payload {z.1.2}")
          (armName pos k s!"version {z.1.2}") := by
    intro k x at_
    obtain ⟨b, hold, drop, zs, there, add⟩ := adds k x at_
    by_cases bare : zs = []
    · obtain ⟨rfl, rfl⟩ := add.bare bare
      refine ⟨b, zs, there, ?_, add.binders, add.established, fun z mem => ?_⟩
      · rw [add.steps]
        simp
      · rw [bare] at mem
        cases mem
    · obtain ⟨m', t, rest, from_, kids, rfl, rfl, each⟩ := add.binds bare
      obtain ⟨hold, drop, form⟩ := through_payloads is place whole from_
      refine ⟨b, zs, there, ?_, add.binders, add.established, fun z mem => ⟨t, rest, kids, ?_, (each z mem).2⟩⟩
      · rw [add.steps, hold, drop]
        simp
      · exact form _ _ _ _ (each z mem).1
  have member : ∀ (k : Nat) (x : _), armed[k]? = some x → ∀ e ∈ mkEdge fn ⟨name, pos, 0, caller⟩ x.2 k
      (testTarget posInfo fn pos 0 (x.2 ++ []) pi.stmt k (testEdge fn.body pos pi.stmt (followingWith fn.body pos) k))
      (as ++ [value] ++ x.1) none [],
      e ∈ stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, 0, caller⟩ pi.stmt rd fuel := by
    intro k x at_ e mem
    rw [edges]
    exact List.mem_flatMap.2 ⟨(x, k), List.mem_zipIdx_iff_getElem?.2 at_, mem⟩
  have rootlessA := place_rootless place
  have rootlessV : Rootless (as ++ [value]) := rootless_append rootlessA (rootless_one (reading_rootless _ _ _ whole))
  have crossA : ∀ (k : Nat) (x : _), armed[k]? = some x → Within x.1 ∧ Formed.Plain x.1 := by
    intro k x at_
    obtain ⟨b, zs, _, eq, _, _, each⟩ := shape k x at_
    have takes : Rootless (zs.map (·.2.1)) := fun act mem => by
      obtain ⟨z, there, eq⟩ := List.mem_map.1 mem
      obtain ⟨_, _, _, ⟨_, form⟩, _⟩ := each z there
      rw [← eq]
      exact (partForm_quiet form).2.2
    have decls : Within (zs.map (·.2.2)) ∧ Formed.Plain (zs.map (·.2.2)) := by
      constructor <;>
      · intro act mem
        obtain ⟨z, there, eq⟩ := List.mem_map.1 mem
        obtain ⟨_, _, _, _, decl⟩ := each z there
        rw [← eq, decl]
        rfl
    rw [eq]
    exact ⟨within_append (xs := [_]) (within_one rfl) (within_append takes.within decls.1),
      plain_cons rfl (plain_append takes.plain decls.2)⟩
  have edgeOf : ∀ (k : Nat) (x : _), armed[k]? = some x → mkEdge (σ := R.setting src) fn ⟨name, pos, 0, caller⟩ x.2 k
      (testTarget posInfo fn pos 0 (x.2 ++ []) pi.stmt k (testEdge fn.body pos pi.stmt (followingWith fn.body pos) k))
      (as ++ [value] ++ x.1) none [] ≠ [] → OnEdge R src f st0 (as ++ [value] ++ x.1) := fun k x at_ ne =>
    onEdge_of_made (fun e mem => row.listed e (member k x at_ e mem)) ne
      (plain_append rootlessV.plain (crossA k x at_).2)
  have edgeV : OnEdge R src f st0 (as ++ [value]) := by
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ row.some_
    rw [edges] at he
    obtain ⟨⟨x, k⟩, inIdx, he⟩ := List.mem_flatMap.1 he
    exact (edgeOf k x (List.mem_zipIdx_iff_getElem?.1 inIdx) (List.ne_nil_of_mem he)).before
  have along_ : ∀ {xs ys : List (Act (R.setting src))}, OnEdge R src f st0 (xs ++ ys) →
      (st0.applyAll xs).WellFormed = true ∧ (st0.applyAll xs).actsFormed ys = true := by
    intro xs ys on
    obtain ⟨after, mem⟩ := on
    have formed := row.formed _ after mem
    rw [actsFormed_append, Bool.and_eq_true] at formed
    exact ⟨acts_wellFormed row.laws row.wellFormed formed.1, formed.2⟩
  have formedV : value.formedIn (st0.applyAll as) = true := by
    have formed := (along_ edgeV).2
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    exact formed.1
  -- The value has the type the reading gives the place.
  have typedV : (st0.applyAll (as ++ [value])).tyOf ((st0.applyAll (as ++ [value])).canon v0) = some ty :=
    (row.expressions.values s f strand row.ready row.at_ fn row.fn_ pi.stmt rd fuel f.point.pos written row.reads
      (placeExpr (.node "place" ps)) inside ((origin.wrap (p := "atom") (by decide)).wrap (p := "expr") (by decide)) v0 (as ++ [value]) v0 gives _ a held acc
      (begun.along.inRow begun.stood.valid.validWith edgeV)).1 _ typed
  obtain ⟨used, path, there, at_⟩ := reading_inUse_and_path whole formedV []
  unfold Takes
  have stood := begun.stood
  rw [steps, row.scope, row.fuels] at stood
  rw [steps, row.scope, row.fuels]
  refine does_place_near row.expressions row.ordinary row.ready row.at_ row.fn_ row.reads (Nat.le_refl _) within
    origin rfl place begun.along (later := [value]) (by rw [List.nil_append]; exact edgeV)
    (fun _ => ⟨value, path, there, at_, by rw [List.nil_append]; exact edgeV⟩) stood
    fun h b out acc' along taken stood' walk is_ => ?_
  rw [List.nil_append] at along stood' is_
  show Does _ _ _ (taking false h.place (dispatched (R.params src) (R.source src) f.readAct fn ⟨name, pos, 0, caller⟩ pi.stmt []
    pi.next (some h))) _ _
  refine does_taking_known row.plain fun content got exists_ => ?_
  cases content with
  | ref target => exact does_taking_outside row.plain got rfl (by decide +kernel)
  | range base elems selectors => exact does_taking_outside row.plain got rfl (by decide +kernel)
  | owned v =>
  cases sel : selectArm (R.params src) (R.source src) (armsOf pi.stmt) v with
  | error why =>
    refine does_taking_outside row.plain got (why := why) ?_ (selected_error sel)
    unfold dispatched
    simp only [sel]
  | ok k =>
  have found : Found R src m prior s f st0 inputs strand fn rd fuel written (.node "place" ps) v0 as q h as b
      out acc' := {
    inside := within
    isPlace := rfl
    gives := place
    along
    valid := stood'.valid
    path := ⟨_, _, _, stood.path, stood'.path, walk⟩
    is := fun w holds covers => is_ w holds covers exists_ used }
  obtain ⟨arm, pat, atArm, atPat, patOf, says, before, known⟩ :=
    selected_says patterns (fits v (reads.typed row.atReads found got whole edgeV typedV)) sel
  obtain ⟨⟨added, established⟩, atAdded⟩ := has k arm atArm
  obtain ⟨arm', zs, atArm', eq, binders, est, each⟩ := shape k _ atAdded
  cases atArm.symm.trans atArm'
  dsimp only at eq est
  have onward : dispatched (R.params src) (R.source src) f.readAct fn ⟨name, pos, 0, caller⟩ pi.stmt [] pi.next (some h)
      (.owned v) = writeAll (armWrites (R.params src) (R.source src) f.readAct pos k (some arm) (some h) v)
        (goOn ⟨name, pos, 0, caller⟩ (testTarget posInfo fn pos 0 (established ++ []) pi.stmt k
          (testEdge fn.body pos pi.stmt (followingWith fn.body pos) k))) := by
    unfold dispatched
    simp only [sel, atArm, est, next]
  by_cases nowhere : testTarget posInfo fn pos 0 (established ++ []) pi.stmt k
      (testEdge fn.body pos pi.stmt (followingWith fn.body pos) k) = none
  · refine does_taking_any row.plain got fun t acc => ?_
    rw [onward, nowhere]
    exact does_writes_nowhere (fun t acc => does_outside fun owner => absurd owner normalExit_apart) _ t acc
  have edge_ := edgeOf k _ atAdded (by
    unfold mkEdge
    intro nil
    have nil := List.map_eq_nil_iff.1 nil
    cases target : testTarget posInfo fn pos 0 (established ++ []) pi.stmt k
        (testEdge fn.body pos pi.stmt (followingWith fn.body pos) k) with
    | none => exact nowhere target
    | some q =>
      rw [target] at nil
      cases nil)
  dsimp only at edge_
  obtain ⟨t, rest_, kids⟩ := pattern_kids patOf
  obtain ⟨fields, isFields⟩ : ∃ fields, fields = (((R.params src).arm (R.source src) arm).map (·.2)).getD [] := ⟨_, rfl⟩
  have variant : zs ≠ [] → t.shape = .upper ∧ ∃ tag', (R.params src).arm (R.source src) arm = some (tag', fields) ∧
      VariantRead (R.setting src) ty t.text tag' fields ∧ ∀ x ∈ armBinders arm, x.1 ∈ fields := by
    intro ne
    obtain ⟨t', rest', tag', fields', kids', upper, arm_, variant, names⟩ :=
      arms.entered (List.mem_of_getElem? atArm) patOf known (by rw [binders]; intro nil; exact ne (List.map_eq_nil_iff.1 nil))
    cases kids.symm.trans kids'
    have eq : fields = fields' := by rw [isFields, arm_]; rfl
    subst eq
    exact ⟨upper, tag', arm_, variant, names⟩
  have index : ∀ z ∈ zs, ∃ i, fields.findIdx? (· == z.1.1) = some i := by
    intro z mem
    obtain ⟨_, _, _, _, names⟩ := variant (List.ne_nil_of_mem mem)
    cases found : fields.findIdx? (· == z.1.1) with
    | some i => exact ⟨i, rfl⟩
    | none =>
      have no := List.findIdx?_eq_none_iff.1 found _ (names z.1 (by rw [binders]; exact List.mem_map_of_mem mem))
      rw [BEq.rfl] at no
      cases no
  have formOf_ : ∀ z ∈ zs,
      (∃ ty, q.partForm (armName pos k s!"payload {z.1.2}") (.payload t.text z.1.1) ty = some z.2.1) ∧
      z.2.2 = .declare z.1.2 (binderName z.1.2 (pos ++ [k])) (armName pos k s!"payload {z.1.2}")
        (armName pos k s!"version {z.1.2}") := by
    intro z mem
    obtain ⟨t', rest', kids', form, decl⟩ := each z mem
    cases kids.symm.trans kids'
    exact ⟨form, decl⟩
  obtain ⟨part, isPart⟩ : ∃ part : (String × String) × Act (R.setting src) × Act (R.setting src) →
      PartTaken (R.setting src), part = fun z =>
        ⟨.payload t.text z.1.1, (fields.findIdx? (· == z.1.1)).getD 0, armName pos k s!"payload {z.1.2}", z.2.1⟩ :=
    ⟨_, rfl⟩
  have formsAre : (zs.map part).map PartTaken.act = zs.map (·.2.1) := by
    rw [List.map_map, isPart]
    rfl
  -- The place's value leads to each payload the arm names.
  have leads : ∀ z ∈ zs, StepsTo (R.setting src) ty v (part z).step (part z).index := by
    intro z there
    obtain ⟨upper, _, _, ⟨_, payloads⟩, _⟩ := variant (List.ne_nil_of_mem there)
    have isVariant : pat = .variant t.text := by
      unfold patternOf at patOf
      rw [kids] at patOf
      simp only [upper, BEq.rfl, ↓reduceIte, Option.some.injEq] at patOf
      exact patOf.symm
    rw [isVariant] at says
    obtain ⟨names, i, tg, variants, index_, tagged, same_⟩ := says
    obtain ⟨j, at_⟩ := index z there
    rw [isPart]
    refine ⟨?_, ?_⟩
    · have same : v.tag? = tagOf v := by cases v <;> rfl
      rw [same, tagged, variants, Option.bind_some, index_, eq_of_beq same_]
    · show Option.map _ _ = some ((fields.findIdx? (· == z.1.1)).getD 0)
      rw [at_]
      exact payloads j _ (named_at at_)
  obtain ⟨said, isSaid⟩ : ∃ said : Act (R.setting src), said = .arm v0 pats k s!"{pos}.{0} {s!"arm {k}"}" := ⟨_, rfl⟩
  have regroup : as ++ [value] ++ added =
      as ++ [value, said] ++ (zs.map part).map PartTaken.act ++ zs.map (·.2.2) := by
    rw [eq, formsAre, isSaid]
    simp
  rw [regroup] at edge_
  have rootlessS : Rootless [said] := rootless_one (by rw [isSaid]; rfl)
  have edgeF := edge_.before
  have edgeS : OnEdge R src f st0 (as ++ [value] ++ [said]) := by
    have shape : as ++ [value] ++ [said] = as ++ [value, said] := by simp
    rw [shape]
    exact edgeF.before
  obtain ⟨wellV, formedS⟩ := along_ edgeS
  have isVal : (st0.applyAll (as ++ [value])).isVal ((st0.applyAll (as ++ [value])).canon v0) = true := by
    rw [isSaid] at formedS
    simp only [State.actsFormed, Act.formedIn, Bool.and_eq_true] at formedS
    exact formedS.1.1
  have readAs := readAs_of whole (along_ edgeV).2 typedV
  -- The value is read, and the arm's pattern says its fact of it.
  obtain ⟨first, taken0, value0⟩ := reads.whole found steady_nil (.nil _ _ _) got whole
    (by rw [List.append_nil]; exact edgeV)
  rw [List.append_nil] at taken0 value0
  have takenS := taken_selected (site := s!"{pos}.{0} {s!"arm {k}"}") wellV atPat isVal typedV
    (fun w holds covers => (value0 w holds covers).1) says before
  rw [← isSaid] at takenS
  obtain ⟨middle, isMiddle⟩ : ∃ middle : SValuation → Prop,
      ActsTaken (R.setting src) (st0.applyAll as) [value, said] b b out middle := by
    rw [State.applyAll_append] at takenS
    exact ⟨_, ActsTaken.append (xs := [value]) taken0 takenS⟩
  have steadyV : Steady [value, said] :=
    steady_append (xs := [value]) (steady_one (reading_steady whole)) (steady_one (by rw [isSaid]; rfl))
  -- Each payload has its reference formed.
  have formed_ : ∀ y ∈ zs.map part, ∃ ty, q.partForm y.name y.step ty = some y.act := by
    intro y mem
    obtain ⟨z, there, eq⟩ := List.mem_map.1 mem
    obtain ⟨⟨ty, form⟩, _⟩ := formOf_ z there
    rw [← eq, isPart]
    exact ⟨ty, form⟩
  have leads_ : ∀ y ∈ zs.map part, StepsTo (R.setting src) ty v y.step y.index := by
    intro y mem
    obtain ⟨z, there, eq⟩ := List.mem_map.1 mem
    rw [← eq]
    exact leads z there
  have shapes : ∀ y ∈ zs.map part, y.act.quiet = true ∧ naming y.act = true ∧ rooting y.act = false := by
    intro y mem
    obtain ⟨z, there, eq⟩ := List.mem_map.1 mem
    obtain ⟨⟨_, form⟩, _⟩ := formOf_ z there
    rw [← eq, isPart]
    exact partForm_quiet form
  obtain ⟨last_, takenF, values⟩ := named_taken row.atReads (done := as)
    (fun y => (h.below [y.index]).borrowed) (zs.map part) [value, said] steadyV isMiddle shapes
    (fun y mem mid out' steady taken' on => by
      obtain ⟨_, form⟩ := formed_ y mem
      exact (forms.part found steady taken' readAs got (leads_ y mem) form on).2)
    edgeF
  have full : ∀ z ∈ zs, ∃ u, (partsOf v)[(part z).index]? = some (some u) := by
    intro z there
    obtain ⟨_, form⟩ := formed_ _ (List.mem_map_of_mem there)
    have on : OnEdge R src f st0 (as ++ [value, said] ++ (zs.map part).map PartTaken.act) := edgeF
    obtain ⟨before_, after_, cut⟩ := List.append_of_mem (List.mem_map_of_mem (f := part) there)
    rw [cut, List.map_append, List.map_cons,
      show before_.map PartTaken.act ++ (part z).act :: after_.map PartTaken.act =
        before_.map PartTaken.act ++ [(part z).act] ++ after_.map PartTaken.act by simp,
      ← List.append_assoc, ← List.append_assoc] at on
    have steadyB : Steady ([value, said] ++ before_.map PartTaken.act) :=
      steady_append steadyV fun act mem => by
        obtain ⟨y, inside, eq⟩ := List.mem_map.1 mem
        obtain ⟨quiet, names, _⟩ := shapes y (by rw [cut]; exact List.mem_append_left _ inside)
        rw [← eq, quiet, names]
        rfl
    obtain ⟨l1, takenB, _⟩ := named_taken row.atReads (done := as)
      (fun y => (h.below [y.index]).borrowed) before_ [value, said] steadyV isMiddle
      (fun y inside => shapes y (by rw [cut]; exact List.mem_append_left _ inside))
      (fun y mem mid out' steady taken' on => by
        have mem : y ∈ zs.map part := by rw [cut]; exact List.mem_append_left _ mem
        obtain ⟨_, form⟩ := formed_ y mem
        exact (forms.part found steady taken' readAs got (leads_ y mem) form on).2)
      on.before.before
    exact (forms.part found steadyB (isMiddle.append (by rw [State.applyAll_append] at takenB; exact takenB)) readAs got
      (leads z there) form (by
        rw [← List.append_assoc]
        exact on.before)).1
  have takenAll : ActsTaken (R.setting src) (st0.applyAll as) ([value, said] ++ (zs.map part).map PartTaken.act) b b out
      last_ := by
    refine isMiddle.append ?_
    rw [State.applyAll_append] at takenF
    exact takenF
  have along1 := along.step takenAll fun _ => rfl
  rw [← List.append_assoc] at along1
  have rootlessF : Rootless ((zs.map part).map PartTaken.act) := fun act mem => by
    obtain ⟨y, inside, eq⟩ := List.mem_map.1 mem
    rw [← eq]
    exact (shapes y inside).2.2
  have rootlessAll : Rootless ([value, said] ++ (zs.map part).map PartTaken.act) :=
    rootless_append (rootless_append (xs := [value]) (rootless_one (reading_rootless _ _ _ whole)) rootlessS) rootlessF
  have stood1 : Stood R src m s f st0 strand (.read h.place (dispatched (R.params src) (R.source src) f.readAct fn
      ⟨name, pos, 0, caller⟩ pi.stmt [] pi.next (some h))) acc'
      (as ++ [value, said] ++ (zs.map part).map PartTaken.act) b := by
    refine ⟨stood'.path, fun r mem => ?_, fun r mem => ?_⟩ <;> rw [List.append_assoc, State.applyAll_append] at mem <;>
      obtain ⟨r', mem', is⟩ := rootless_roots rootlessAll _ r mem <;> rw [← is]
    · exact stood'.valid r' mem'
    · exact stood'.entries r' mem'
  show Does _ _ _ (.read h.place _) _ _
  refine does_read row.plain stood1 fun h' acc2 got' stood2 => ?_
  obtain rfl := Option.some.inj (got.symm.trans got')
  -- The binders written, each with a reference to the payload of its field.
  obtain ⟨binder, isBinder⟩ : ∃ binder : (String × String) × Act (R.setting src) × Act (R.setting src) → PartBinding,
      binder = fun z => ⟨z.1.2, binderName z.1.2 (pos ++ [k]), armName pos k s!"payload {z.1.2}",
        armName pos k s!"version {z.1.2}",
        (h.below [(fields.findIdx? (· == z.1.1)).getD 0]).borrowed⟩ := ⟨_, rfl⟩
  have declares : (zs.map binder).map PartBinding.act = zs.map (·.2.2) := by
    rw [List.map_map]
    refine List.map_congr_left fun z mem => ?_
    rw [(formOf_ z mem).2, isBinder]
    rfl
  have written_ : armWrites (R.params src) (R.source src) f.readAct pos k (some arm) (some h) v =
      (zs.map binder).map (PartBinding.write f.readAct) := by
    by_cases bare : zs = []
    · rw [armWrites_bare (by rw [binders, bare]; rfl), bare]
      rfl
    · obtain ⟨_, tag', arm_, _, _⟩ := variant bare
      rw [armWrites_through kids arm_, binders, List.filterMap_map, List.map_map]
      refine filterMap_map fun z mem => ?_
      obtain ⟨i, at_⟩ := index z mem
      obtain ⟨u, has⟩ := full z mem
      rw [isPart] at has
      dsimp only at has
      rw [at_, Option.getD_some] at has
      rw [isBinder]
      simp only [Function.comp_apply, at_, Option.bind_some, Option.getD_some, has, Option.map_some, id_eq, PartBinding.write]
  rw [onward, written_] at stood2 ⊢
  have places : ∀ r, b.place r = (R.reading src m prior s f).place r := fun r =>
    row.places along edgeV.before rootlessA r
  refine does_binds row.atReads (zs.map binder) along1 (by rw [declares]; exact edge_) places (fun y mem => ?_)
    (fun y mem => ?_) stood2 fun d final acc3 along3 places3 stood3 => ?_
  · obtain ⟨z, _, eq⟩ := List.mem_map.1 mem
    rw [← eq, isBinder]
    exact binder_own _ _
  · obtain ⟨z, there, eq⟩ := List.mem_map.1 mem
    have says := values _ (List.mem_map_of_mem there)
    have index_ : (part z).index = (fields.findIdx? (· == z.1.1)).getD 0 := by rw [isPart]
    have name_ : (part z).name = armName pos k s!"payload {z.1.2}" := by rw [isPart]
    rw [index_, name_] at says
    rw [← eq, isBinder]
    exact says
  · rw [declares, ← regroup] at along3 stood3
    have wholly : Within (as ++ [value] ++ added) := within_append rootlessV.within (crossA k _ atAdded).1
    refine does_goOn_with (P := ⟨name, pos, 0, caller⟩) (extra := []) (aside := []) (k := k) (owns := []) (stays k)
      (by rw [est]; exact quiet k) wholly places3 along3 (fun _ h => nomatch h) (fun _ h => nomatch h)
      (.same stood3.valid _) fun e mem => member k _ atAdded e ?_
    rw [List.map_nil, List.append_nil (as ++ [value] ++ added)] at mem
    exact mem

end Step

end FormsProof

end Kernel

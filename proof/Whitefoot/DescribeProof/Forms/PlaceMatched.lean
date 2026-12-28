import Whitefoot.DescribeProof.Forms.ArmEdges
import Whitefoot.DescribeProof.Forms.Holding

/-!
# A match on a place of its own (part L8, #2122)

The scrutinee is a place no reference is stepped through, read or moved. The
row takes the value, dispatches on it and writes the payloads the arm binds.
The acts read the place whole, say what the arm's pattern says of the value,
read the payloads at the place, consume a binding that is moved and declare the
binders (`place_match_takes`).
-/

namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed StateProof.Extend StateProof.ValueActs

section Scrutinee

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ}
  {fuel : Nat} {tag v : String} {c : Tree} {ps : List Tree} {moved : Bool} {acts : List (Act σ)}

/-- The scrutinee `c` is the place, or moves the binding it names. -/
def ScrutineeOf (c : Tree) (moved : Bool) (p : Tree) : Prop :=
  (moved = true ∧ ∃ w, c.kids = [.node "atom" [.leaf w, p]]) ∨ (moved = false ∧ c.kids = [.node "atom" [p]])

/-- The acts of such a scrutinee walk the place, with the fuel an atom hands it,
read it whole and consume the binding it moves. -/
theorem place_scrutinee (is : ScrutineeOf c moved (.node "place" ps)) (measure : rd.measure (.node "place" ps) = none)
    (gives : exprActs prm sp src rd σ.truth fuel tag c = some (acts, v)) :
    v = tag ∧ ∃ near as q value ends, fuel = near + 1 ∧ placeActs rd tag near (.node "place" ps) = some (as, q) ∧
      q.reading tag = some value ∧ acts = as ++ value :: ends ∧ EndsWhole moved q ends := by
  rcases is with ⟨rfl, w, kids⟩ | ⟨rfl, kids⟩
  · have atom : atomActs rd tag fuel (.node "atom" [.leaf w, .node "place" ps]) = some (acts, v) := by
      unfold exprActs at gives
      rw [kids] at gives
      exact gives
    cases fuel with
    | zero => simp [atomActs] at atom
    | succ n =>
      simp only [atomActs, Tree.kids] at atom
      obtain ⟨⟨as, q⟩, place, atom⟩ := Option.bind_eq_some_iff.1 atom
      dsimp only at atom
      split at atom
      · next root atRoot direct =>
        split at atom
        · next empty =>
          cases atom
          have empty := List.isEmpty_iff.1 empty
          exact ⟨rfl, n, as, q, .read tag root [], [.write root [] .consumed (tag ++ " consumed")], rfl, place,
            by simp [PlaceAt.reading, atRoot, empty], rfl, .inr ⟨rfl, root, _, atRoot, direct, empty, rfl⟩⟩
        · cases atom
      · cases atom
  · have atom : atomActs rd tag fuel (.node "atom" [.node "place" ps]) = some (acts, v) := by
      unfold exprActs at gives
      rw [kids] at gives
      exact gives
    obtain ⟨n, as, q, act, rfl, place, reading, rfl, rfl⟩ := atomActs_place measure atom
    exact ⟨rfl, n, as, q, act, [], rfl, place, reading, rfl, .inl ⟨rfl, rfl⟩⟩

/-- The place read as an expression has the acts of the walk and the read. -/
theorem place_reads {near : Nat} {as : List (Act σ)} {q : PlaceAt} {value : Act σ}
    (measure : rd.measure (.node "place" ps) = none) (place : placeActs rd tag near (.node "place" ps) = some (as, q))
    (whole : q.reading tag = some value) :
    exprActs prm sp src rd σ.truth (near + 1) tag (placeExpr (.node "place" ps)) = some (as ++ [value], tag) := by
  simp [exprActs, placeExpr, Tree.kids, atomActs, measure, place, whole]

/-- What a match takes after its payloads' reads is the consumption. -/
theorem cut_ends {as ends : List (Act σ)} {q : PlaceAt} {value : Act σ} (whole : q.reading tag = some value)
    (ended : EndsWhole moved q ends) :
    ends = ((as ++ value :: ends).drop ((as ++ value :: ends).length - 1)).filter RootTypes.writesRoot ∧
      (as ++ value :: ends).take ((as ++ value :: ends).length - ends.length) = as ++ [value] := by
  have still := RootTypes.reading_still whole
  rcases ended with ⟨_, rfl⟩ | ⟨_, root, ver, _, _, _, rfl⟩
  · constructor
    · have last : (as ++ [value]).drop ((as ++ [value]).length - 1) = [value] := by simp
      rw [last]
      simp [still]
    · show ((as ++ [value]).take (as ++ [value]).length) = _
      exact List.take_length
  · have shape : as ++ [value, (Act.write root [] .consumed ver : Act σ)] =
        as ++ [value] ++ [.write root [] .consumed ver] := by simp
    rw [shape]
    constructor
    · have last : (as ++ [value] ++ [(Act.write root [] .consumed ver : Act σ)]).drop
          ((as ++ [value] ++ [Act.write root [] .consumed ver]).length - 1) =
            [(Act.write root [] .consumed ver : Act σ)] := by simp
      rw [last]
      rfl
    · have short : (as ++ [value] ++ [(Act.write root [] .consumed ver : Act σ)]).length -
          [(Act.write root [] .consumed ver : Act σ)].length = (as ++ [value]).length := by simp
      rw [short]
      exact List.take_left

/-- An arm of such a match takes a payload by a read at the place. -/
theorem place_payloads (is : ScrutineeOf c moved (.node "place" ps)) (direct : scrutineeThrough? c = none) {near : Nat}
    {as ends : List (Act σ)} {q : PlaceAt} (place : placeActs rd v near (.node "place" ps) = some (as, q))
    (ended : EndsWhole moved q ends) {refOf : σ.Ty → Option σ.Ty} {tmp : String} {m : Matched σ}
    (from_ : matchedOf rd refOf (near + 1) tmp v c = some m) :
    m.hold = [] ∧ m.drop = [] ∧ ∀ name variant field take, m.payload name variant field = some take →
      q.partRead name (.payload variant field) = some take := by
  have same : dispatchedExpr c = c := by
    unfold dispatchedExpr
    rw [direct]
  rcases RootTypes.matched_from from_ with ⟨_, no, noPlace⟩ | ⟨pl, as', q', kids, hp, hold, drop, read, _⟩
  · rw [same] at no noPlace
    rcases is with ⟨_, w, kids⟩ | ⟨_, kids⟩
    · exact absurd kids (no w _)
    · exact absurd rfl (noPlace _ kids)
  · rw [same] at kids
    have one : pl = .node "place" ps := by
      rcases is with ⟨_, w, is⟩ | ⟨_, is⟩ <;> rcases kids with ⟨w', kids⟩ | ⟨kids, _⟩ <;> rw [is] at kids <;>
        cases kids <;> rfl
    subst one
    cases ((RootTypes.walks_more rd near).place _ _ _ place).symm.trans hp
    refine ⟨hold, drop, read (by rw [direct]; rfl) ?_⟩
    rcases ended with ⟨rfl, _⟩ | ⟨_, _, _, _, through, _, _⟩
    · cases root : q.root with
      | none => exact .inl rfl
      | some r =>
        cases through : q.through with
        | none => exact .inr rfl
        | some t =>
          exfalso
          have step := RootTypes.through_step place root through
          rcases is with ⟨no, _⟩ | ⟨_, is⟩
          · cases no
          · unfold scrutineeThrough? at direct
            rw [is] at direct
            split at direct
            · cases direct
            · next p' _ e =>
              cases e
              simp [Tree.prod, step] at direct
            · next no => exact no _ rfl
    · exact .inr through

/-- The row of such a scrutinee walks the place and takes its value. -/
theorem scrutinee_row {act : ActId} {scope : List (String × String)} {near : Nat}
    (is : ScrutineeOf c moved (.node "place" ps)) (measured : measured? prm src (.node "place" ps) = none)
    (k : Held → Row SourcePt) :
    withExpr prm src act scope (near + 1) c k =
      withPlace prm src act scope near (.node "place" ps) fun q => taking moved q.place k := by
  rcases is with ⟨rfl, w, kids⟩ | ⟨rfl, kids⟩
  · unfold withExpr
    rw [kids]
    simp only [withAtom, Tree.kids, taking]
  · unfold withExpr
    rw [kids]
    simp [withAtom, Tree.kids, taking, measured]

/-- What the reading says of the arms of a match on a value of the type `ty`: an
arm that binds names a variant, and where the rows know the variant, each field
the arm names is one of the variant's, at the index its payload has. -/
structure ArmsRead (σ : StateSetting) (prm : RowParams) (src : Source) (arms : List Tree) (ty : σ.Ty) : Prop where
  heads : ∀ a ∈ arms, armBinders a ≠ [] → ∃ t rest, a.kids = .leaf t :: rest ∧ t.shape = .upper
  binds : ∀ a ∈ arms, ∀ t rest tag fields, a.kids = .leaf t :: rest → t.shape = .upper →
    prm.arm src a = some (tag, fields) → VariantRead σ ty t.text tag fields ∧ ∀ x ∈ armBinders a, x.1 ∈ fields

/-- The same of the arm a row enters, whose variant the rows know. -/
theorem ArmsRead.entered {σ : StateSetting} {prm : RowParams} {src : Source} {arms : List Tree} {ty : σ.Ty}
    (read : ArmsRead σ prm src arms ty) {a : Tree} (mem : a ∈ arms) {p : ArmPattern}
    (pattern : patternOf prm src a = some p) (known : ∀ name, p = .variant name → ∃ x, prm.arm src a = some x)
    (some_ : armBinders a ≠ []) :
    ∃ t rest tag fields, a.kids = .leaf t :: rest ∧ t.shape = .upper ∧ prm.arm src a = some (tag, fields) ∧
      VariantRead σ ty t.text tag fields ∧ ∀ x ∈ armBinders a, x.1 ∈ fields := by
  obtain ⟨t, rest, kids, upper⟩ := read.heads a mem some_
  unfold patternOf at pattern
  rw [kids] at pattern
  simp only [upper, BEq.rfl, ↓reduceIte, Option.some.injEq] at pattern
  obtain ⟨⟨tag, fields⟩, armed⟩ := known _ pattern.symm
  exact ⟨t, rest, tag, fields, kids, upper, armed, read.binds a mem t rest tag fields kids upper armed⟩

end Scrutinee

/-- The name the edge of a match gives what its `k`th arm reads or declares. -/
def armName (pos : SPos) (k : Nat) (tag : String) : String := s!"{pos}.{0} {s!"arm {k} {tag}"}"

section Step

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt} {fn : SourceFn} {pi : PosInfo}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {name : String} {pos : SPos}
  {caller : Option SiteCaller} {acc : List RowEvent}

set_option maxHeartbeats 1000000 in
/-- The row of a match on a place of its own goes on by the edge of the arm it
enters. -/
theorem place_match_takes
    (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 0, caller⟩ pi rd fuel written)
    (reads : ∀ near, fuel = near + 1 → PlaceReads R src m prior s f st0 inputs strand fn rd near written)
    (self : pi.stmt.stmt = pi.stmt) (loops : pi.stmt.prod ≠ "for_stmt") (holds : pi.stmt.prod ≠ "atomic_stmt")
    (test : (testKind? pi.stmt).getD pi.stmt.prod = "match_stmt") {c : Tree}
    (expr : ((valueForm? pi.stmt).getD pi.stmt).kids.find? (·.prod == "expr") = some c)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name c = none)
    (direct : scrutineeThrough? c = none)
    (steps : stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo ⟨name, pos, 0, caller⟩ f.readAct fn pi =
      withExpr (R.params src) (R.source src) f.readAct pi.scope pi.fuel c
        (dispatched (R.params src) (R.source src) f.readAct fn ⟨name, pos, 0, caller⟩ pi.stmt [] pi.next none))
    {ps : List Tree} {moved : Bool} (is : ScrutineeOf c moved (.node "place" ps))
    (measure : rd.measure (.node "place" ps) = none)
    (measured : measured? (R.params src) (R.source src) (.node "place" ps) = none)
    (within : Walked fn f.point.pos written (.node "place" ps))
    (inside : (f.point.pos, written (placeExpr (.node "place" ps))) ∈ typedExprs fn) {ty : (R.setting src).Ty}
    (typed : rd.exprTy (placeExpr (.node "place" ps)) = some ty)
    (fits : ∀ v, (R.setting src).typed v ty = true →
      SelectsArm (R.setting src) (R.params src) (R.source src) (armsOf pi.stmt) ty v)
    (arms : ArmsRead (R.setting src) (R.params src) (R.source src) (armsOf pi.stmt) ty)
    (plain : moved = true → ∀ near acts q root,
      placeActs rd (firstName pos "scrutinee") near (.node "place" ps) = some (acts, q) → q.root = some root →
        (st0.applyAll acts).formal? root = none)
    (stays : ∀ k, leavesAtomic fn.body pos pos (leavePhase k) = false)
    (quiet : ∀ k, leavingRootsBy posInfo fn pos 0 pos (leavePhase k)
      ((boundIn pi.stmt k (pos ++ [k])).map (·.2)) = [])
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 0, caller⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 0, caller⟩ pi rd fuel a.store acc := by
  rcases matched_edges (prm := R.params src) (sp := R.stateParams src) (src := R.source src) (fn := fn) (name := name)
    (pos := pos) (caller := caller) (rd := rd) (fuel := fuel) test expr declared with none_ | ⟨acts, v0, gives, all_⟩
  · exact absurd none_ row.some_
  have next : pi.next = followingWith fn.body pos := row.next
  have fuels : pi.fuel = fuel := row.fuels
  have same : dispatchedExpr c = c := by
    unfold dispatchedExpr
    rw [direct]
  rw [same] at gives
  obtain ⟨rfl, near, as, q, value, ends, rfl, place, whole, rfl, ended⟩ := place_scrutinee is measure gives
  obtain ⟨tag, isTag⟩ : ∃ tag, tag = s!"{pos}.{0} {"scrutinee"}" := ⟨_, rfl⟩
  rw [← isTag] at place whole all_
  obtain ⟨last, first_⟩ := cut_ends (as := as) whole ended
  have edges := all_ ends last
  rw [first_] at edges
  -- What the edge of an arm adds.
  obtain ⟨armed, isArmed⟩ : ∃ armed, armed = armedSteps (R.params src) (R.source src) pi.stmt pos
      (fun tag => s!"{pos}.{0} {tag}") ends tag
      (matchedOf rd (R.stateParams src).refOf (near + 1) (binderName "%scrutinee" pos) tag c) := ⟨_, rfl⟩
  rw [← isArmed] at edges
  have some_ : armed ≠ [] := fun nil => row.some_ (by rw [edges, nil]; rfl)
  rw [isArmed] at some_
  obtain ⟨pats, patterns, has, adds⟩ := armed_at self loops holds some_
  rw [← isArmed] at has adds
  have shape : ∀ (k : Nat) (x : _), armed[k]? = some x → ∃ (b : Tree)
      (zs : List ((String × String) × Act (R.setting src) × Act (R.setting src))),
      (armsOf pi.stmt)[k]? = some b ∧
      x.1 = .arm tag pats k s!"{pos}.{0} {s!"arm {k}"}" :: (zs.map (·.2.1) ++ ends ++ zs.map (·.2.2)) ∧
      armBinders b = zs.map Prod.fst ∧ x.2 = (boundIn pi.stmt k (pos ++ [k])).map (·.2) ∧
      ∀ z ∈ zs, ∃ t rest, b.kids = .leaf t :: rest ∧
        q.partRead (armName pos k s!"payload {z.1.2}") (.payload t.text z.1.1) = some z.2.1 ∧
        z.2.2 = .declare z.1.2 (binderName z.1.2 (pos ++ [k])) (armName pos k s!"payload {z.1.2}")
          (armName pos k s!"version {z.1.2}") := by
    intro k x at_
    obtain ⟨b, hold, drop, zs, there, add⟩ := adds k x at_
    by_cases bare : zs = []
    · obtain ⟨rfl, rfl⟩ := add.bare bare
      refine ⟨b, zs, there, ?_, add.binders, add.established, fun z mem => ?_⟩
      · rw [add.steps, List.nil_append, List.append_nil]
      · rw [bare] at mem
        cases mem
    · obtain ⟨m', t, rest, from_, kids, rfl, rfl, each⟩ := add.binds bare
      obtain ⟨hold, drop, read⟩ := place_payloads is direct place ended from_
      refine ⟨b, zs, there, ?_, add.binders, add.established, fun z mem => ⟨t, rest, kids, ?_, (each z mem).2⟩⟩
      · rw [add.steps, hold, drop, List.nil_append, List.append_nil]
      · exact read _ _ _ _ (each z mem).1
  have member : ∀ (k : Nat) (x : _), armed[k]? = some x → ∀ e ∈ mkEdge fn ⟨name, pos, 0, caller⟩ x.2 k
      (testTarget posInfo fn pos 0 (x.2 ++ []) pi.stmt k (testEdge fn.body pos pi.stmt (followingWith fn.body pos) k))
      (as ++ [value] ++ x.1) none [],
      e ∈ stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, 0, caller⟩ pi.stmt rd
        (near + 1) := by
    intro k x at_ e mem
    rw [edges]
    exact List.mem_flatMap.2 ⟨(x, k), List.mem_zipIdx_iff_getElem?.2 at_, mem⟩
  have rootlessA := place_rootless place
  have rootlessV : Rootless (as ++ [value]) := rootless_append rootlessA (rootless_one (reading_rootless _ _ _ whole))
  have crossE : Within ends ∧ Plain ends := by
    rcases ended with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
    · exact ⟨within_nil, plain_nil⟩
    · exact ⟨within_one rfl, plain_cons rfl plain_nil⟩
  have crossA : ∀ (k : Nat) (x : _), armed[k]? = some x → Within x.1 ∧ Plain x.1 := by
    intro k x at_
    obtain ⟨b, zs, _, eq, _, _, each⟩ := shape k x at_
    have takes : Rootless (zs.map (·.2.1)) := fun act mem => by
      obtain ⟨z, there, eq⟩ := List.mem_map.1 mem
      obtain ⟨_, _, _, read, _⟩ := each z there
      rw [← eq]
      exact partRead_rootless read
    have decls : Within (zs.map (·.2.2)) ∧ Formed.Plain (zs.map (·.2.2)) := by
      constructor <;>
      · intro act mem
        obtain ⟨z, there, eq⟩ := List.mem_map.1 mem
        obtain ⟨_, _, _, _, decl⟩ := each z there
        rw [← eq, decl]
        rfl
    rw [eq]
    exact ⟨within_append (xs := [_]) (within_one rfl) (within_append (within_append takes.within crossE.1) decls.1),
      plain_cons rfl (plain_append (plain_append takes.plain crossE.2) decls.2)⟩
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
  have typedV : (st0.applyAll (as ++ [value])).tyOf ((st0.applyAll (as ++ [value])).canon tag) = some ty :=
    (row.expressions.values s f strand row.ready row.at_ fn row.fn_ pi.stmt rd (near + 1) f.point.pos written row.reads
      (placeExpr (.node "place" ps)) inside tag (as ++ [value]) tag (place_reads measure place whole) _ a held acc
      (begun.along.inRow begun.stood.valid.validWith edgeV)).1 _ typed
  obtain ⟨used, path, there, at_⟩ := reading_inUse whole formedV []
  unfold Takes
  have stood := begun.stood
  rw [steps, row.scope, fuels, scrutinee_row is measured] at stood
  rw [steps, row.scope, fuels, scrutinee_row is measured]
  refine does_place_near row.expressions row.ready row.at_ row.fn_ row.reads (Nat.le_succ near) within rfl place
    begun.along (later := [value]) (by rw [List.nil_append]; exact edgeV)
    (fun _ => ⟨value, path, there, at_, by rw [List.nil_append]; exact edgeV⟩) stood
    fun h b out acc' along taken stood' walk is_ => ?_
  rw [List.nil_append] at along stood' is_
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
  have found : Found R src m prior s f st0 inputs strand fn rd near written (.node "place" ps) tag as q h as b
      out acc' := {
    inside := within
    isPlace := rfl
    gives := place
    along
    valid := stood'.valid
    path := ⟨_, _, _, stood.path, stood'.path, walk⟩
    is := fun w holds covers => is_ w holds covers exists_ used }
  have readsN := reads near rfl
  obtain ⟨arm, pat, atArm, atPat, patOf, says, before, known⟩ :=
    selected_says patterns (fits v (readsN.typed found got ty typed)) sel
  obtain ⟨⟨added, established⟩, atAdded⟩ := has k arm atArm
  obtain ⟨arm', zs, atArm', eq, binders, est, each⟩ := shape k _ atAdded
  cases atArm.symm.trans atArm'
  dsimp only at eq est
  have onward : dispatched (R.params src) (R.source src) f.readAct fn ⟨name, pos, 0, caller⟩ pi.stmt [] pi.next none
      (.owned v) = writeAll (armWrites (R.params src) (R.source src) f.readAct pos k (some arm) none v)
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
  have readOf : ∀ z ∈ zs, q.partRead (armName pos k s!"payload {z.1.2}") (.payload t.text z.1.1) = some z.2.1 ∧
      z.2.2 = .declare z.1.2 (binderName z.1.2 (pos ++ [k])) (armName pos k s!"payload {z.1.2}")
        (armName pos k s!"version {z.1.2}") := by
    intro z mem
    obtain ⟨t', rest', kids', read, decl⟩ := each z mem
    cases kids.symm.trans kids'
    exact ⟨read, decl⟩
  obtain ⟨part, isPart⟩ : ∃ part : (String × String) × Act (R.setting src) × Act (R.setting src) →
      PartTaken (R.setting src), part = fun z =>
        ⟨.payload t.text z.1.1, (fields.findIdx? (· == z.1.1)).getD 0, armName pos k s!"payload {z.1.2}", z.2.1⟩ :=
    ⟨_, rfl⟩
  have readsAre : (zs.map part).map PartTaken.act = zs.map (·.2.1) := by
    rw [List.map_map, isPart]
    rfl
  obtain ⟨said, isSaid⟩ : ∃ said : Act (R.setting src), said = .arm tag pats k s!"{pos}.{0} {s!"arm {k}"}" := ⟨_, rfl⟩
  have regroup : as ++ [value] ++ added =
      as ++ value :: ([said] ++ (zs.map part).map PartTaken.act) ++ ends ++ zs.map (·.2.2) := by
    rw [eq, readsAre, isSaid]
    simp
  rw [regroup] at edge_
  have rootlessS : Rootless [said] := rootless_one (by rw [isSaid]; rfl)
  have edgeE := edge_.before
  have edgeS : OnEdge R src f st0 (as ++ [value] ++ [said]) := by
    have shape : as ++ value :: ([said] ++ (zs.map part).map PartTaken.act) ++ ends =
        as ++ [value] ++ [said] ++ ((zs.map part).map PartTaken.act ++ ends) := by simp
    rw [shape] at edgeE
    exact edgeE.before
  obtain ⟨wellV, formedS⟩ := along_ edgeS
  have isVal : (st0.applyAll (as ++ [value])).isVal ((st0.applyAll (as ++ [value])).canon tag) = true := by
    rw [isSaid] at formedS
    simp only [State.actsFormed, Act.formedIn, Bool.and_eq_true] at formedS
    exact formedS.1.1
  refine does_parts_between row.atReads readsN found got whole (mid := [said]) rootlessS
    (fun act mem => by rw [List.mem_singleton.1 mem, isSaid]; rfl) (fun first _ value0 => ?_) (xs := zs.map part)
    (fun y mem => ?_) (fun some_ => ?_) ended
    (fun moved root atRoot => plain moved near as q root (by rw [isTag] at place; exact place) atRoot) edgeE stood' ?_
  · rw [isSaid]
    exact ⟨_, taken_selected wellV atPat isVal typedV value0 says before⟩
  · obtain ⟨z, there, eq⟩ := List.mem_map.1 mem
    rw [← eq, isPart]
    exact (readOf z there).1
  · have ne : zs ≠ [] := fun nil => some_ (by rw [nil]; rfl)
    obtain ⟨upper, _, _, ⟨_, payloads⟩, _⟩ := variant ne
    have isVariant : pat = .variant t.text := by
      unfold patternOf at patOf
      rw [kids] at patOf
      simp only [upper, BEq.rfl, ↓reduceIte, Option.some.injEq] at patOf
      exact patOf.symm
    rw [isVariant] at says
    obtain ⟨names, i, tg, variants, index_, tagged, is⟩ := says
    refine ⟨ty, typed, fun y mem => ?_⟩
    obtain ⟨z, there, eq⟩ := List.mem_map.1 mem
    obtain ⟨j, at_⟩ := index z there
    rw [← eq, isPart]
    refine ⟨?_, ?_⟩
    · have same : v.tag? = tagOf v := by cases v <;> rfl
      rw [same, tagged, variants, Option.bind_some, index_, eq_of_beq is]
    · show Option.map _ _ = some ((fields.findIdx? (· == z.1.1)).getD 0)
      rw [at_]
      exact payloads j _ (named_at at_)
  · intro c last acc'' along' stood'' same _ values
    -- The binders written, each with the payload of its field.
    obtain ⟨binder, isBinder⟩ : ∃ binder : (String × String) × Act (R.setting src) × Act (R.setting src) → PartBinding,
        binder = fun z => ⟨z.1.2, binderName z.1.2 (pos ++ [k]), armName pos k s!"payload {z.1.2}",
          armName pos k s!"version {z.1.2}",
          .owned ((((partsOf v)[(fields.findIdx? (· == z.1.1)).getD 0]?).bind id).getD v)⟩ := ⟨_, rfl⟩
    have declares : (zs.map binder).map PartBinding.act = zs.map (·.2.2) := by
      rw [List.map_map]
      refine List.map_congr_left fun z mem => ?_
      rw [(readOf z mem).2, isBinder]
      rfl
    have written_ : armWrites (R.params src) (R.source src) f.readAct pos k (some arm) none v =
        (zs.map binder).map (PartBinding.write f.readAct) := by
      by_cases bare : zs = []
      · rw [armWrites_bare (by rw [binders, bare]; rfl), bare]
        rfl
      · obtain ⟨_, tag', arm_, _, _⟩ := variant bare
        rw [armWrites_held kids arm_, binders, List.filterMap_map, List.map_map]
        refine filterMap_map fun z mem => ?_
        obtain ⟨i, at_⟩ := index z mem
        obtain ⟨u, has, _⟩ := values _ (List.mem_map_of_mem mem)
        rw [isPart] at has
        dsimp only at has
        rw [at_, Option.getD_some] at has
        rw [isBinder]
        simp only [Function.comp_apply, at_, Option.bind_some, Option.getD_some, has, Option.map_some, id_eq,
          PartBinding.write]
    rw [onward, written_] at stood'' ⊢
    have places : ∀ r, c.place r = (R.reading src m prior s f).place r := fun r =>
      (congrFun same r).trans (row.places along edgeV.before rootlessA r)
    refine does_binds row.atReads (zs.map binder) along' (by rw [declares]; exact edge_) places (fun y mem => ?_)
      (fun y mem => ?_) stood'' fun d final acc3 along3 places3 stood3 => ?_
    · obtain ⟨z, _, eq⟩ := List.mem_map.1 mem
      rw [← eq, isBinder]
      exact binder_own _ _
    · obtain ⟨z, there, eq⟩ := List.mem_map.1 mem
      obtain ⟨u, has, says⟩ := values _ (List.mem_map_of_mem there)
      have index_ : (part z).index = (fields.findIdx? (· == z.1.1)).getD 0 := by rw [isPart]
      have name_ : (part z).name = armName pos k s!"payload {z.1.2}" := by rw [isPart]
      rw [index_] at has
      rw [name_] at says
      rw [← eq, isBinder]
      dsimp only
      rw [has]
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

import Whitefoot.DescribeProof.Forms.PlaceTaken
import Whitefoot.DescribeProof.Forms.PlainRows
import Whitefoot.StatePlaces

/-!
# A destructuring (part L8, #2122)

A destructuring finds its place, takes the value there, by a read or by a move
of the whole binding, and writes each named field to its binder [OWN-13]. Its
edge reads each field below the place while the value is there, consumes the
binding where the statement moves it, and declares the binders.
-/

namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed

/-! ## Lists -/

/-- What a list's elements all give, with the element each came from. -/
theorem mapM_zip {α β : Type} {g : α → Option β} : ∀ {l : List α} {bs : List β}, l.mapM g = some bs →
    ∃ zs : List (α × β), l = zs.map Prod.fst ∧ bs = zs.map Prod.snd ∧ ∀ z ∈ zs, g z.1 = some z.2
  | [], bs, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, rfl, fun _ mem => nomatch mem⟩
  | x :: l, bs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, first, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys, rest, h⟩ := Option.bind_eq_some_iff.1 h
    simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    obtain ⟨zs, rfl, rfl, each⟩ := mapM_zip rest
    refine ⟨(x, y) :: zs, rfl, rfl, fun z mem => ?_⟩
    rcases List.mem_cons.1 mem with rfl | mem
    · exact first
    · exact each z mem

theorem filterMap_map {α β : Type} {g : α → Option β} {h : α → β} : ∀ {l : List α},
    (∀ x ∈ l, g x = some (h x)) → l.filterMap g = l.map h
  | [], _ => rfl
  | x :: l, each => by
    rw [List.filterMap_cons_some (each x List.mem_cons_self), List.map_cons,
      filterMap_map fun y mem => each y (List.mem_cons_of_mem _ mem)]

/-- Elements that give nothing may be left out first. -/
theorem filterMap_filter_none {α β : Type} {g : α → Option β} {keep : α → Bool} : ∀ {l : List α},
    (∀ x ∈ l, keep x = false → g x = none) → (l.filter keep).filterMap g = l.filterMap g
  | [], _ => rfl
  | x :: l, none_ => by
    have rest := filterMap_filter_none fun y mem => none_ y (List.mem_cons_of_mem _ mem)
    cases here : keep x with
    | true => rw [List.filter_cons_of_pos here, List.filterMap_cons, List.filterMap_cons, rest]
    | false =>
      rw [List.filter_cons_of_neg (by rw [here]; decide), List.filterMap_cons_none (none_ x List.mem_cons_self here),
        rest]

/-- The name at the index a name is found at. -/
theorem named_at {g : String} : ∀ {l : List String} {i : Nat}, l.findIdx? (· == g) = some i → l[i]? = some g
  | [], i, h => by simp at h
  | x :: l, i, h => by
    rw [List.findIdx?_cons] at h
    split at h
    · next eq =>
      cases h
      rw [List.getElem?_cons_zero, eq_of_beq eq]
    · obtain ⟨j, found, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [List.getElem?_cons_succ]
      exact named_at found

/-! ## The statement's trees -/

/-- The type a destructuring names, as its row resolves it with the fuel of the
statement. -/
def namedType (fuel : Nat) : List Tree → List String
  | _ :: .leaf t :: _ => [t.text]
  | _ :: n :: _ => calleePath fuel n
  | _ => []

/-- The field and the binder of one entry of the list. -/
def bindOf (fb : Tree) : Option (String × String) :=
  match fb.kids with
  | [.leaf x, _, .leaf y] => some (x.text, y.text)
  | _ => none

/-- The fields a destructuring binds, each with its binder. -/
def fieldsBound (kids : List Tree) : List (String × String) :=
  ((kids.filter (·.prod == "fieldbind_list")).flatMap Tree.kids).filterMap bindOf

/-- A destructuring writes at most one list of fields, whose nodes are the
fields. -/
def OneList (kids : List Tree) : Prop :=
  (kids.find? (·.prod == "fieldbind_list") = none ∧ kids.filter (·.prod == "fieldbind_list") = []) ∨
    ∃ fl, kids.find? (·.prod == "fieldbind_list") = some fl ∧ kids.filter (·.prod == "fieldbind_list") = [fl] ∧
      ∀ fb ∈ fl.kids, fb.prod = "fieldbind" ∨ ∃ t, fb = .leaf t

theorem filterMap_same {α β : Type} {g h : α → Option β} {l l' : List α} (each : ∀ x, g x = h x) (same : l = l') :
    l.filterMap g = l'.filterMap h := by
  rw [show g = h from funext each, same]

/-- The fields as the row finds them are those of the statement's list. -/
theorem fields_row {kids : List Tree} (one : OneList kids) :
    (match kids.find? (·.prod == "fieldbind_list") with
      | some fl => (fl.kids.filter (·.prod == "fieldbind")).filterMap bindOf
      | none => []) = fieldsBound kids := by
  rcases one with ⟨none_, nil⟩ | ⟨fl, some_, only, nodes⟩
  · rw [none_]
    unfold fieldsBound
    rw [nil]
    rfl
  · rw [some_]
    unfold fieldsBound
    rw [only, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine filterMap_filter_none fun x mem no => ?_
    rcases nodes x mem with is | ⟨t, rfl⟩
    · rw [is] at no
      exact absurd no (by decide)
    · rfl

/-! ## The edge -/

/-- The name an act of the statement's first row gives. -/
def firstName (pos : SPos) (tag : String) : String := s!"{pos}.{0} {tag}"

/-- One entry of the list, with the read of the field and the declaration of
the binder. -/
def BindsPart {σ : StateSetting} (pos : SPos) (q : PlaceAt) (z : (String × String) × Act σ × Act σ) : Prop :=
  q.partRead (firstName pos s!"field {z.1.2}") (.field z.1.1) = some z.2.1 ∧
    z.2.2 = .declare z.1.2 (binderName z.1.2 pos) (firstName pos s!"field {z.1.2}") (firstName pos s!"version {z.1.2}")

theorem apart_edges {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {fn : SourceFn}
    {name : String} {pos : SPos} {caller : Option ActId} {stmt : Tree} {rd : ActReads σ} {fuel : Nat}
    {k : String}
    (kind : stmt.prod = "let_stmt") (test : testKind? stmt = none) (form : formOf stmt = some (k, "destructure"))
    {p : Tree} (target : stmt.kids.find? (·.prod == "place") = some p) :
    stmtEdges prm sp src fn ⟨name, pos, 0, caller⟩ stmt rd fuel = [] ∨
      ∃ (acts : List (Act σ)) (q : PlaceAt) (value : Act σ) (zs : List ((String × String) × Act σ × Act σ))
        (ends : List (Act σ)), placeActs rd (firstName pos "value") fuel p = some (acts, q) ∧
        q.reading (firstName pos "value") = some value ∧ fieldsBound stmt.kids = zs.map Prod.fst ∧
        (∀ z ∈ zs, BindsPart pos q z) ∧ EndsWhole (hasLeaf stmt.kids "move") q ends ∧
        stmtEdges prm sp src fn ⟨name, pos, 0, caller⟩ stmt rd fuel =
          mkEdge fn ⟨name, pos, 0, caller⟩ [] 0 (followingWith fn.body pos)
            (acts ++ value :: zs.map (·.2.1) ++ ends ++ zs.map (·.2.2)) none [] := by
  cases gives : placeActs rd s!"{pos}.{0} {"value"}" fuel p with
  | none =>
    left
    simp only [stmtEdges, early0, test, kind, form, target, gives, Option.getD_none, ↓reduceIte]
  | some found =>
    obtain ⟨acts, q⟩ := found
    generalize is : stmtEdges prm sp src fn ⟨name, pos, 0, caller⟩ stmt rd fuel = es
    simp only [stmtEdges, early0, test, kind, form, target, gives, Option.getD_none, ↓reduceIte] at is
    split at is
    · rename_i value bs ends isValue binds ended
      right
      obtain ⟨zs, fields, rfl, each⟩ := mapM_zip binds
      refine ⟨acts, q, value, zs, ends, gives, isValue, ?_, ?_, ?_, ?_⟩
      · refine Eq.trans ?_ fields
        refine filterMap_same (fun fb => ?_) rfl
        cases fb with
        | leaf t => rfl
        | node p ks =>
          rcases ks with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, ks⟩⟩⟩⟩
          · rfl
          · cases x <;> rfl
          · cases x <;> rfl
          · cases x <;> cases z <;> rfl
          · cases x <;> cases z <;> rfl
      · rintro ⟨⟨g, x⟩, read, decl⟩ mem
        have one := each _ mem
        unfold BindsPart PlaceAt.partRead PlaceAt.reading
        cases root : q.root with
        | some r =>
          simp only [root, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
            Prod.mk.injEq] at one
          exact ⟨congrArg some one.1, one.2.symm⟩
        | none =>
          cases through : q.through with
          | none => simp [root, through] at one
          | some ref =>
            simp only [root, through, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
              Prod.mk.injEq] at one
            exact ⟨congrArg some one.1, one.2.symm⟩
      · unfold EndsWhole
        cases moved : hasLeaf stmt.kids "move" with
        | false =>
          simp only [moved, Bool.not_false, ↓reduceIte, Option.some.injEq] at ended
          exact .inl ⟨rfl, ended.symm⟩
        | true =>
          right
          simp only [moved, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ended
          split at ended
          · rename_i root atRoot direct
            split at ended
            · rename_i empty
              exact ⟨rfl, root, _, atRoot, direct, List.isEmpty_iff.1 empty, (Option.some.inj ended).symm⟩
            · cases ended
          · cases ended
      · rw [← is, List.map_map, List.map_map]
        rfl
    · exact .inl is.symm

/-! ## The row -/

/-- What the row writes for the bound fields of the value: the part each
field's index has. -/
def fieldWrites (act : ActId) (pos : SPos) (fields : List String) (v : Owned) (bound : List (String × String)) :
    List (Place × Held) :=
  bound.filterMap fun x => (fields.findIdx? (· == x.1)).bind fun i =>
    ((partsOf v)[i]?.bind id).map fun u => (Place.binding act (binderName x.2 pos), Held.owned u)

/-- The row finds the place, takes its value and binds the fields. It stops
there on a value that is a reference and on a type that is no struct. -/
theorem apart_row {prm : RowParams} {src : Source} {act : ActId} {fn : SourceFn} {pi : PosInfo} {name : String}
    {pos : SPos} {caller : Option ActId} {k : String} (kind : pi.stmt.prod = "let_stmt")
    (form : formOf pi.stmt = some (k, "destructure")) {p : Tree}
    (target : pi.stmt.kids.find? (·.prod == "place") = some p) (one : OneList pi.stmt.kids) :
    ∃ onward : Held → Row SourcePt,
      stmtRow (fun q _ => q) prm src posInfo ⟨name, pos, 0, caller⟩ act fn pi =
        withPlace prm src act pi.scope pi.fuel p (fun q => taking (hasLeaf pi.stmt.kids "move") q onward) ∧
      ∀ h, (∃ v tag fields, h = .owned v ∧
          prm.callee src (namedType pi.fuel pi.stmt.kids) = .construction tag fields ∧
          onward h = writeAll (fieldWrites act pos fields v (fieldsBound pi.stmt.kids))
            (edge (fun q _ => q) prm posInfo fn act pos 0 [] pi.next)) ∨
        ∃ why, onward h = .outside why ∧ stuckOwner why ≠ some .operations := by
  apply Exists.intro
  constructor
  · cases moved : hasLeaf pi.stmt.kids "move" <;>
      simp only [stmtRow, early0, kind, form, target, moved, Bool.false_eq_true, ↓reduceIte] <;> rfl
  · intro h
    split
    · rename_i v tag fields is
      refine .inl ⟨v, tag, fields, rfl, ?_, ?_⟩
      · refine Eq.trans (congrArg (prm.callee src) ?_) is
        unfold namedType
        rcases pi.stmt.kids with _ | ⟨x, _ | ⟨y, ks⟩⟩
        · rfl
        · rfl
        · cases y <;> rfl
      · refine congrArg (writeAll · _) ?_
        unfold fieldWrites
        refine filterMap_same (fun x => rfl) (Eq.trans ?_ (fields_row one))
        split
        · rename_i fl some_
          rw [some_]
          refine filterMap_same (fun fb => ?_) rfl
          cases fb with
          | leaf t => rfl
          | node p ks =>
            rcases ks with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, ks⟩⟩⟩⟩
            · rfl
            · cases x <;> rfl
            · cases x <;> rfl
            · cases x <;> cases z <;> rfl
            · cases x <;> cases z <;> rfl
        · rename_i none_
          rw [none_]
    · exact .inr ⟨_, rfl, by decide +kernel⟩

/-! ## The step -/

section Step

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt} {fn : SourceFn} {pi : PosInfo}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {name : String} {pos : SPos}
  {caller : Option ActId} {acc : List RowEvent}

/-- A destructuring's row goes on by the edge of its point. -/
theorem destructure_takes (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 0, caller⟩ pi rd fuel written)
    (reads : PlaceReads R src m prior s f st0 inputs strand fn rd fuel written)
    (kind : pi.stmt.prod = "let_stmt") (test : testKind? pi.stmt = none) {k : String}
    (form : formOf pi.stmt = some (k, "destructure")) {p : Tree}
    (target : pi.stmt.kids.find? (·.prod == "place") = some p) (within : Walked fn f.point.pos written p)
    (place : p.prod = "place") (one : OneList pi.stmt.kids)
    (binds : ∀ tag fields,
      (R.params src).callee (R.source src) (namedType fuel pi.stmt.kids) = .construction tag fields →
      fieldsBound pi.stmt.kids ≠ [] → (∀ x ∈ fieldsBound pi.stmt.kids, x.1 ∈ fields) ∧
        ∃ t, rd.exprTy (placeExpr p) = some t ∧ StructRead (R.setting src) t tag fields)
    (plain : hasLeaf pi.stmt.kids "move" = true → ∀ acts q root,
      placeActs rd (firstName pos "value") fuel p = some (acts, q) → q.root = some root →
        (st0.applyAll acts).formal? root = none)
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 0, caller⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 0, caller⟩ pi rd fuel a.store acc := by
  rcases apart_edges (prm := R.params src) (sp := R.stateParams src) (src := R.source src) (fn := fn) (name := name)
    (pos := pos) (caller := caller) (rd := rd) (fuel := fuel) kind test form target with
    none_ | ⟨acts, q, value, zs, ends, gives, whole, listed, each, ended, edges⟩
  · exact absurd none_ row.some_
  obtain ⟨onward, steps, goes⟩ := apart_row (prm := R.params src) (src := R.source src) (act := f.readAct) (fn := fn)
    (name := name) (pos := pos) (caller := caller) kind form target one
  have next : pi.next = followingWith fn.body pos := row.next
  have fuels : pi.fuel = fuel := row.fuels
  have rootlessA := place_rootless gives
  have rootlessR : Rootless (value :: zs.map (·.2.1)) := rootless_cons (reading_rootless _ _ _ whole) fun act mem => by
    obtain ⟨z, inside, eq⟩ := List.mem_map.1 mem
    rw [← eq]
    exact partRead_rootless (each z inside).1
  have crossE : Within ends ∧ Plain ends := by
    rcases ended with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
    · exact ⟨within_nil, plain_nil⟩
    · exact ⟨within_one rfl, plain_cons rfl plain_nil⟩
  have crossD : Within (zs.map (·.2.2)) ∧ Plain (zs.map (·.2.2)) := by
    constructor <;>
    · intro act mem
      obtain ⟨z, inside, eq⟩ := List.mem_map.1 mem
      rw [← eq, (each z inside).2]
      rfl
  have edge_ : OnEdge R src f st0 (acts ++ value :: zs.map (·.2.1) ++ ends ++ zs.map (·.2.2)) :=
    onEdge_of_made (fun e mem => row.listed e (by rw [edges]; exact mem)) (by rw [← edges]; exact row.some_)
      (plain_append (plain_append (rootless_append rootlessA rootlessR).plain crossE.2) crossD.2)
  have edgeE := edge_.before
  have edgeV : OnEdge R src f st0 (acts ++ [value]) := by
    have shape : acts ++ value :: zs.map (·.2.1) ++ ends = acts ++ [value] ++ (zs.map (·.2.1) ++ ends) := by simp
    rw [shape] at edgeE
    exact edgeE.before
  have formedV : value.formedIn (st0.applyAll acts) = true := by
    obtain ⟨after, mem⟩ := edgeV
    have formed := row.formed _ after mem
    rw [actsFormed_append, Bool.and_eq_true] at formed
    have formed := formed.2
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    exact formed.1
  obtain ⟨used, path, there, at_⟩ := reading_inUse whole formedV []
  unfold Takes
  have stood := begun.stood
  revert stood
  rw [edges, steps, row.scope, fuels]
  intro stood
  refine does_place row.expressions row.ready row.at_ row.fn_ row.reads within place gives begun.along
    (later := [value]) (by rw [List.nil_append]; exact edgeV)
    (fun _ => ⟨value, path, there, at_, by rw [List.nil_append]; exact edgeV⟩) stood
    fun h b out acc' along taken stood' is => ?_
  rw [List.nil_append] at along stood' is
  refine does_taking_known row.plain fun content got exists_ => ?_
  rcases goes content with ⟨v, tag, fields, rfl, type, writes⟩ | ⟨why, outside, other⟩
  rotate_left
  · exact does_taking_outside row.plain got outside other
  rw [fuels] at type
  have found : Found R src m prior s f st0 inputs strand fn rd fuel written p (firstName pos "value") acts q h acts b
      out acc' := {
    inside := within
    isPlace := place
    gives
    along
    valid := stood'.valid
    path := ⟨_, _, _, stood.path, stood'.path⟩
    is := fun w holds covers => is w holds covers exists_ used }
  -- Each bound field has an index among the type's fields.
  have index : ∀ z ∈ zs, ∃ i, fields.findIdx? (· == z.1.1) = some i := by
    intro z mem
    have inside : z.1 ∈ fieldsBound pi.stmt.kids := by rw [listed]; exact List.mem_map_of_mem mem
    obtain ⟨names, _⟩ := binds tag fields type (List.ne_nil_of_mem inside)
    cases found : fields.findIdx? (· == z.1.1) with
    | some i => exact ⟨i, rfl⟩
    | none =>
      have no := List.findIdx?_eq_none_iff.1 found _ (names _ inside)
      rw [BEq.rfl] at no
      cases no
  obtain ⟨part, isPart⟩ : ∃ part : (String × String) × Act (R.setting src) × Act (R.setting src) →
      PartTaken (R.setting src), part = fun z =>
        ⟨.field z.1.1, (fields.findIdx? (· == z.1.1)).getD 0, firstName pos s!"field {z.1.2}", z.2.1⟩ := ⟨_, rfl⟩
  have readsAre : (zs.map part).map PartTaken.act = zs.map (·.2.1) := by
    rw [List.map_map, isPart]
    rfl
  have edgeP : OnEdge R src f st0 (acts ++ value :: (zs.map part).map PartTaken.act ++ ends) := by
    rw [readsAre]
    exact edgeE
  refine does_parts row.atReads reads found got whole (xs := zs.map part) (fun y mem => ?_) (fun some_ => ?_) ended
    (fun moved root atRoot => plain moved acts q root gives atRoot) edgeP stood' ?_
  · obtain ⟨z, inside, eq⟩ := List.mem_map.1 mem
    rw [← eq, isPart]
    exact (each z inside).1
  · have bound : fieldsBound pi.stmt.kids ≠ [] := by
      rw [listed]
      intro nil
      rw [List.map_eq_nil_iff.1 nil] at some_
      exact some_ rfl
    obtain ⟨_, t, typed, struct⟩ := binds tag fields type bound
    refine ⟨t, typed, fun y mem => ?_⟩
    obtain ⟨z, inside, eq⟩ := List.mem_map.1 mem
    obtain ⟨i, at_⟩ := index z inside
    rw [← eq, isPart]
    show (Option.map _ _) = some ((fields.findIdx? (· == z.1.1)).getD 0)
    rw [at_]
    exact struct.2.2 i _ (named_at at_)
  · rw [readsAre]
    intro c last acc'' along' stood'' same _ values
    -- The binders written, each with the part of its field.
    obtain ⟨binder, isBinder⟩ : ∃ binder : (String × String) × Act (R.setting src) × Act (R.setting src) → Binds,
        binder = fun z => ⟨z.1.2, binderName z.1.2 pos, firstName pos s!"field {z.1.2}",
          firstName pos s!"version {z.1.2}",
          .owned ((((partsOf v)[(fields.findIdx? (· == z.1.1)).getD 0]?).bind id).getD v)⟩ := ⟨_, rfl⟩
    have declared : (zs.map binder).map Binds.act = zs.map (·.2.2) := by
      rw [List.map_map]
      refine List.map_congr_left fun z mem => ?_
      rw [(each z mem).2, isBinder]
      rfl
    have written_ : fieldWrites f.readAct pos fields v (fieldsBound pi.stmt.kids) =
        (zs.map binder).map (Binds.write f.readAct) := by
      unfold fieldWrites
      rw [listed, List.filterMap_map, List.map_map]
      refine filterMap_map fun z mem => ?_
      obtain ⟨i, at_⟩ := index z mem
      obtain ⟨u, has, _⟩ := values _ (List.mem_map_of_mem mem)
      rw [isPart] at has
      dsimp only at has
      rw [at_, Option.getD_some] at has
      rw [isBinder]
      simp only [Function.comp_apply, at_, Option.bind_some, Option.getD_some, has, Option.map_some, id_eq, Binds.write]
    rw [writes, written_] at stood'' ⊢
    have places : ∀ r, c.place r = (R.reading src m prior s f).place r := fun r =>
      (congrFun same r).trans (row.places along (edgeV.before) rootlessA r)
    refine does_binds row.atReads (zs.map binder) along' (by rw [declared]; exact edge_) places (fun y mem => ?_)
      (fun y mem => ?_) stood'' fun d final acc3 along3 places3 stood3 => ?_
    · obtain ⟨z, _, eq⟩ := List.mem_map.1 mem
      rw [← eq, isBinder]
      exact binder_own _ _
    · obtain ⟨z, inside, eq⟩ := List.mem_map.1 mem
      obtain ⟨u, has, says⟩ := values _ (List.mem_map_of_mem inside)
      rw [← eq, isBinder]
      rw [isPart] at has says
      dsimp only at has says ⊢
      rw [has]
      exact says
    · rw [declared] at along3 stood3
      rw [next]
      exact row.goes (within_append (within_append (rootless_append rootlessA rootlessR).within crossE.1) crossD.1)
        places3 along3 stood3.valid

end Step

end FormsProof

end Kernel

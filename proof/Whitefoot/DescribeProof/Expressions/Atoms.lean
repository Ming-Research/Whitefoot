module

public import Whitefoot.DescribeProof.Expressions.ActsRead
public import Whitefoot.DescribeProof.Expressions.Evaluated
public import Whitefoot.DescribeProof.Forms.Names

/-!
# The atoms that read at most one binding (part L8, #2033)

A literal, whose row reads nothing, a name, whose row reads the whole binding,
and a `move` of one, whose row takes it: the atoms no other walk is part of
(`literal_evaluated`, `name_evaluated`, `move_evaluated`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open StateProof StateProof.Growing StateProof.ValueActs

variable {σ : StateSetting} {Q : Type} {act : ActId} {E : Prop} {K : Walking σ Q act E} {st : State σ} {a : ArrivalAt σ}
  {held : SValuation → Prop} {acc : List RowEvent} {rd : ActReads σ} {fuel fuel' : Nat} {name : String}
  {k : Held → Row Q} {acts : List (Act σ)} {x : String} {prm : RowParams} {source : Source}

/-- An evaluated atom's value: its name stands for it, and it is of the type
the reading gives the atom. -/
abbrev AtomSays (rd : ActReads σ) (n : Tree) (x : String) : Says σ Held := fun st _ v h =>
  StandsFor rd st (atomExpr n) x v h

/-- A value of the type of its name's node is one of the type the reading gives
the expression, where the acts give the node that type. -/
theorem stands_for {e : Tree} (typed : TypedAfter rd st acts e x) {v : SValuation} {h : Held}
    (content : contentIn (evalAll σ v (st.applyAll acts)) ((st.applyAll acts).canon x) = some h)
    (holds : TypeHolds (st.applyAll acts) x h) : StandsFor rd (st.applyAll acts) e x v h := by
  refine ⟨content, fun t given => ?_⟩
  obtain ⟨ty, is, holds⟩ := holds
  cases (typed t given).symm.trans is
  exact holds

theorem literal_evaluated (laws : StateLaws σ) (wf : st.WellFormed = true) {n : Tree} {t : Tok}
    (kids : n.kids = [.leaf t]) (type : TypedAfter rd st acts (atomExpr n) x)
    (typed : ∀ v ty, literalValue t = .ok v → rd.litTy v = some ty → typedHeld σ (.owned v) ty = true)
    (gives : atomActs rd name (fuel' + 1) n = some (acts, x)) (formed : st.actsFormed acts = true)
    (row : K.Stands (withAtom prm source act rd.names (fuel + 1) n k) acc st a) :
    Evaluated K (withAtom prm source act rd.names (fuel + 1) n) k acts (AtomSays rd n x) (Alike E) [] acc st a held := by
  rw [atomActs, kids] at gives
  dsimp only at gives
  cases value : literalValue t with
  | error why =>
    rw [value] at gives
    cases gives
  | ok v =>
    rw [value] at gives
    dsimp only at gives
    obtain ⟨ty, given, eq⟩ := Option.map_eq_some_iff.1 gives
    cases eq
    have walk : (withAtom prm source act rd.names (fuel + 1) n : (Held → Row Q) → Row Q) = fun k => k (.owned v) := by
      funext k
      rw [withAtom, kids]
      dsimp only
      rw [value]
    rw [walk] at row ⊢
    have formed : (Act.lit name v ty).formedIn st = true := by
      simp only [State.actsFormed, Bool.and_eq_true] at formed
      exact formed.1
    obtain ⟨taken, holds⟩ := named_after (prior := held) fun u _ _ =>
      lit_named laws wf formed (typed v ty value given) a u
    exact .here row (.refl _) taken (addValue_roots st name (.lit v) ty) fun u out _ =>
      stands_for type (holds u out).1 (holds u out).2

/-! ## An atom of one place -/

private theorem kids_node (p : String) (ks : List Tree) : (Tree.node p ks).kids = ks := rfl

section Forms
variable {names : List (String × String)} {n : Tree} {ps : List Tree} {pr : String}

/-- An atom that is a place, and no measure of one, reads it. -/
theorem withAtom_place (kids : n.kids = [.node "place" ps])
    (measure : measured? prm source (.node "place" ps) = none) (k : Held → Row Q) :
    withAtom prm source act names (fuel + 1) n k =
      withPlace prm source act names fuel (.node "place" ps) fun q => .read q.place k := by
  rw [withAtom, kids]
  split
  · grind
  · grind
  · grind
  · rename_i p same
    simp only [List.cons.injEq, and_true] at same
    subst same
    rw [measure]
  · grind

/-- The acts of an atom that is a place: the place's, then its read. -/
theorem atomActs_place (kids : n.kids = [.node "place" ps]) (measure : rd.measure (.node "place" ps) = none)
    (gives : atomActs rd name (fuel + 1) n = some (acts, x)) :
    ∃ as q act, placeActs rd name fuel (.node "place" ps) = some (as, q) ∧ q.reading name = some act ∧
      acts = as ++ [act] ∧ x = name := by
  have form : atomActs rd name (fuel + 1) n = (do
      let (as, q) ← placeActs rd name fuel (.node "place" ps)
      return (as ++ [← q.reading name], name)) := by
    rw [atomActs, kids]
    split
    · grind
    · grind
    · grind
    · grind
    · rename_i p same
      simp only [List.cons.injEq, and_true] at same
      subst same
      rw [measure]
    · grind
  rw [form] at gives
  cases found : placeActs rd name fuel (.node "place" ps) with
  | none => simp [found] at gives
  | some made =>
    cases read : (made.2.reading name : Option (Act σ)) with
    | none => simp [found, read] at gives
    | some act =>
      simp only [found, read, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
        Prod.mk.injEq] at gives
      exact ⟨made.1, made.2, act, rfl, read, gives.1.symm, gives.2.symm⟩

/-- A `move` takes its place. -/
theorem withAtom_move {o : Tok} {p : Tree} (kids : n.kids = [.leaf o, p]) (moves : savedOffset? o p = none)
    (k : Held → Row Q) :
    withAtom prm source act names (fuel + 1) n k =
      withPlace prm source act names fuel p fun q => .consume q.place k := by
  simp only [withAtom, kids, moves]

/-- An atom that reads a held offset reads the binding that holds it. -/
theorem withAtom_slot {o : Tok} {p : Tree} (kids : n.kids = [.leaf o, p]) {y r : String}
    (saved : savedOffset? o p = some y) (scope : List.lookup y names = some r) (k : Held → Row Q) :
    withAtom prm source act names (fuel + 1) n k = .read (Place.binding act r) k := by
  simp only [withAtom, kids, saved, scope]

/-- So do its acts. -/
theorem atomActs_slot {o : Tok} {p : Tree} (kids : n.kids = [.leaf o, p]) {y : String}
    (saved : savedOffset? o p = some y) (gives : atomActs rd name fuel n = some (acts, x)) :
    ∃ r, List.lookup y rd.names = some r ∧ acts = [.read name r []] ∧ x = name := by
  cases fuel with
  | zero =>
    unfold atomActs at gives
    cases gives
  | succ fuel =>
    rw [atomActs, kids] at gives
    simp only [saved] at gives
    obtain ⟨r, scope, same⟩ := Option.map_eq_some_iff.1 gives
    cases same
    exact ⟨r, scope, rfl, rfl⟩

/-- A place that is a binding's name is where the binding is. -/
theorem withPlace_name {t : Tok} {r : String} (scope : List.lookup t.text names = some r) (k : KeyedPlace → Row Q) :
    withPlace prm source act names (fuel + 2) (.node pr [.node "pbase" [.leaf t]]) k =
      k { place := Place.binding act r } := by
  simp only [withPlace, kids_node, scope, withSteps]

/-- Its name takes no act to find. -/
theorem placeActs_name {t : Tok} {r : String} (scope : List.lookup t.text rd.names = some r) :
    placeActs rd name (fuel + 1) (.node pr [.node "pbase" [.leaf t]]) =
      some ([], { root := some r, path := [] }) := by
  simp [placeActs, kids_node, scope]

end Forms

/-! ## A name and its move -/

/-- The version a root has where a read of it is formed. -/
theorem version_of_captured {r : String} (captured : st.capturePath r [] = true) : ∃ ver, st.rootVer r = some ver := by
  unfold State.capturePath State.versionType at captured
  cases at_ : st.rootVer r with
  | none => simp [at_] at captured
  | some ver => exact ⟨ver, rfl⟩

/-- An atom whose row and acts are one read of a binding of the function's own. -/
theorem read_evaluated (laws : StateLaws σ) (wf : st.WellFormed = true) {n : Tree} {r : String} {size : Nat}
    (walk : (withAtom prm source act rd.names size n : (Held → Row Q) → Row Q) =
      fun k => .read (Place.binding act r) k)
    (acts_ : acts = [.read name r []] ∧ x = name)
    (formed : st.actsFormed acts = true) (type : TypedAfter rd st acts (atomExpr n) x) (own : st.formal? r = none)
    (place : ∀ v, held v → CoversUnder σ st a v → a.place r = some (Place.binding act r))
    (row : K.Stands (withAtom prm source act rd.names size n k) acc st a) :
    Evaluated K (withAtom prm source act rd.names size n) k acts (AtomSays rd n x) (Alike E) [] acc st a held := by
  obtain ⟨rfl, rfl⟩ := acts_
  rw [walk] at row ⊢
  have formed : (Act.read (σ := σ) x r []).formedIn st = true := by
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    exact formed.1
  have fresh : st.fresh x = true ∧ st.capturePath r [] = true := by
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact formed.1
  obtain ⟨ver, at_⟩ := version_of_captured fresh.2
  obtain ⟨new, alias_, made, _⟩ := fresh_parts fresh.1
  refine .read row ?_ fun old there valid => ?_
  · exact (readPlace_named laws (readable_of_wf wf) new (Option.isNone_iff_eq_none.mp alias_)
      (ne_entry_of_made made) r []).spec.kept.roots
  · rw [K.own] at there
    obtain ⟨taken, holds⟩ := named_after (prior := held) fun u ⟨v, before, first, _⟩ covers =>
      whole_named laws wf formed own at_ covers (place v before first) there
        (valid r [] (K.own _) ⟨ver, StateProof.mem_of_lookup _ at_⟩ (place v before first))
    exact ⟨_, taken, fun u out _ => stands_for type (holds u out).1 (holds u out).2⟩

/-- A name of a binding of the function's own, which is read whole. -/
theorem name_evaluated (laws : StateLaws σ) (wf : st.WellFormed = true)
    {n : Tree} {t : Tok} {r : String} (kids : n.kids = [.node "place" [.node "pbase" [.leaf t]]])
    (scope : List.lookup t.text rd.names = some r)
    (measure : measured? prm source (.node "place" [.node "pbase" [.leaf t]]) = none)
    (measure' : rd.measure (.node "place" [.node "pbase" [.leaf t]]) = none)
    (gives : atomActs rd name (fuel' + 2) n = some (acts, x))
    (formed : st.actsFormed acts = true) (type : TypedAfter rd st acts (atomExpr n) x) (own : st.formal? r = none)
    (place : ∀ v, held v → CoversUnder σ st a v → a.place r = some (Place.binding act r))
    (row : K.Stands (withAtom prm source act rd.names (fuel + 3) n k) acc st a) :
    Evaluated K (withAtom prm source act rd.names (fuel + 3) n) k acts (AtomSays rd n x) (Alike E) [] acc st a held := by
  refine read_evaluated laws wf (name := name) ?_ ?_ formed type own place row
  · funext k
    rw [withAtom_place kids measure, withPlace_name scope]
  · obtain ⟨as, q, act, made, read, rfl, rfl⟩ := atomActs_place kids measure' gives
    rw [placeActs_name scope] at made
    cases made
    cases read
    exact ⟨rfl, rfl⟩

/-- A `move` of a binding of the function's own, which is taken whole. The
acts read it and then consume it. -/
theorem move_evaluated (laws : StateLaws σ) (wf : st.WellFormed = true) {n : Tree} {o t : Tok} {r : String}
    {pr : String} (kids : n.kids = [.leaf o, .node pr [.node "pbase" [.leaf t]]])
    (moves : savedOffset? o (.node pr [.node "pbase" [.leaf t]]) = none)
    (scope : List.lookup t.text rd.names = some r)
    (gives : atomActs rd name (fuel' + 2) n = some (acts, x)) {later : List (Act σ)}
    (edge : K.Edge (acts ++ later) st a held) (formed : st.actsFormed acts = true)
    (type : TypedAfter rd st acts (atomExpr n) x) (own : st.formal? r = none)
    (named : referentBinding r = none)
    (place : ∀ v, held v → CoversUnder σ st a v → a.place r = some (Place.binding act r))
    (row : K.Stands (withAtom prm source act rd.names (fuel + 3) n k) acc st a) :
    Evaluated K (withAtom prm source act rd.names (fuel + 3) n) k acts (AtomSays rd n x) (Alike E) [] acc st a held := by
  have walk : (withAtom prm source act rd.names (fuel + 3) n : (Held → Row Q) → Row Q) =
      fun k => .consume (Place.binding act r) k := by
    funext k
    rw [withAtom_move kids moves, withPlace_name scope]
  have acts_ : acts = [.read name r [], .write r [] .consumed (name ++ " consumed")] ∧ x = name := by
    rw [atomActs, kids] at gives
    simp [moves, placeActs_name scope] at gives
    exact ⟨gives.1.symm, gives.2.symm⟩
  obtain ⟨rfl, rfl⟩ := acts_
  rw [walk] at row ⊢
  simp only [State.actsFormed, Bool.and_eq_true] at formed
  obtain ⟨reads, consumes, _⟩ := formed
  have fresh : st.fresh x = true ∧ st.capturePath r [] = true := by
    simp only [Act.formedIn, Bool.and_eq_true] at reads
    exact reads.1
  obtain ⟨ver, at_⟩ := version_of_captured fresh.2
  rcases K.consume row with ⟨why, owner, walk⟩ | ⟨evs, z, y, t', here, walk, alike, valid, makes⟩
  · exact .stops why walk fun operation => absurd operation owner
  rw [K.own] at here
  -- the read
  obtain ⟨new, alias_, made, _⟩ := fresh_parts fresh.1
  have kept : Kept st (st.perform (.read x r [])) := (readPlace_named laws (readable_of_wf wf) new
    (Option.isNone_iff_eq_none.mp alias_) (ne_entry_of_made made) r []).spec.kept
  obtain ⟨taken, holds⟩ := named_after (prior := held) fun u ⟨v, before, first, _⟩ covers =>
    whole_named laws wf reads own at_ covers (place v before first) here
      (valid r [] (K.own _) ⟨ver, StateProof.mem_of_lookup _ at_⟩ (place v before first))
  have wf' := (perform_wf transfersExtend laws wf reads).2
  have edge' : K.Edge [.write r [] .consumed (x ++ " consumed")] (st.perform (.read x r [])) a _ :=
    K.edge_first (ys := later) (K.edge_after (xs := [.read x r []]) (DescribeProof.Formed.rootless_one rfl) edge taken)
  -- the consumption
  have written : ∀ v, FromAct st (.read x r []) a a held v →
      CoversUnder σ (st.perform (.read x r [])) a v →
      WrittenAt (st.perform (.read x r [])) v a (K.where_ (Place.binding act r)) none
        (.write r [] .consumed (x ++ " consumed")) ∧
        WriteStands (st.perform (.read x r [])) v a (.write r [] .consumed (x ++ " consumed")) := by
    intro v from_ covers
    obtain ⟨u, before, first, _⟩ := FormsProof.fromAct_keeps from_
    have place := place u before first
    rw [K.own]
    refine ⟨⟨?_, rfl⟩, named, fun _ => rfl, by simp⟩
    have version : (st.perform (.read x r [])).rootVer r = some ver := by
      unfold State.rootVer
      rw [kept.roots]
      exact at_
    have direct : (st.perform (.read x r [])).projectionOf r = none := by
      rw [kept.projectionOf r]
      unfold State.projectionOf
      rw [own]
      rfl
    show placeAtPath σ (st.perform (.read x r [])) v r [] = _
    unfold placeAtPath
    simp [covers.2.1, place, version, direct]
  obtain ⟨b, out, taken', store, left, stands⟩ := makes _ _ _ kept.roots edge' trivial written
  refine .gives evs z y b out (by rw [store]; exact walk) (taken.append taken')
    (K.left_after (evs := []) (K.left_kept row kept.roots) (by rw [List.append_nil]; exact left)) ?_ alike stands
  have last : (st.perform (.read x r [])).actsFormed [.write r [] .consumed (x ++ " consumed")] = true := by
    simp [State.actsFormed, consumes]
  have still : DescribeProof.Formed.Rootless [(.write r [] .consumed (x ++ " consumed") : Act σ)] := fun act mem => by
    rw [List.mem_singleton] at mem
    subst mem
    rfl
  intro v o covers
  refine stands_for type (FormsProof.rootless_kept laws taken' wf' last still (fun v o _ => (holds v o).1)
    v o covers) ?_
  have back : ∃ u, FromAct st (.read x r []) a a held u := by
    obtain ⟨⟨u, before, _⟩, _⟩ := FormsProof.acts_back taken' ⟨v, o, covers⟩
    exact ⟨u, before⟩
  obtain ⟨u, before⟩ := back
  obtain ⟨ty, is, typed⟩ := (holds u before).2
  exact ⟨ty, FormsProof.type_kept laws wf' last still is, typed⟩

end DescribeProof
end Kernel

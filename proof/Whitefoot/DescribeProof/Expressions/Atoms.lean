import Whitefoot.DescribeProof.Expressions.ActsRead
import Whitefoot.DescribeProof.Expressions.Evaluated
import Whitefoot.DescribeProof.Forms.Names

/-!
# The atoms that read at most one binding (part L8, #2033)

A literal, whose row reads nothing, a name, whose row reads the whole binding,
and a `move` of one, whose row takes it: the atoms no other walk is part of
(`literal_evaluated`, `name_evaluated`, `move_evaluated`).
-/

namespace Kernel
namespace DescribeProof

open StateProof StateProof.Growing StateProof.ValueActs

variable {R : Reader} {src : SourceProgram} {env : Env} {w : Witness R} {permits : HostPermits}
  {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
  {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {held : SValuation → Prop} {acc : List RowEvent}
  {rd : ActReads (R.setting src)} {fuel : Nat} {name : String} {k : Held → Row SourcePt}
  {acts : List (Act (R.setting src))} {x : String} {E : Prop} {prior : List (Machine SourcePt)}

/-- An evaluated atom's value: its name stands for it, and it is one of the name's
type. -/
def NameSays (R : Reader) (src : SourceProgram) (x : String) : Says R src Held := fun st _ v h =>
  contentIn (evalAll (R.setting src) v st) (st.canon x) = some h ∧ ValueTyped st v x

theorem literal_evaluated (laws : StateLaws (R.setting src)) (wf : st.WellFormed = true) {n : Tree} {t : Tok}
    (kids : n.kids = [.leaf t]) (typed : ∀ v ty, literalValue t = .ok v → rd.litTy v = some ty →
      typedHeld (R.setting src) (.owned v) ty = true)
    (gives : atomActs rd name (fuel + 1) n = some (acts, x)) (formed : st.actsFormed acts = true)
    (row : RowAt R src m s f strand E (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 1) n k)
      acc st a) :
    Evaluated E R src m s f strand (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 1) n) k acts
      (NameSays R src x) (Alike E) [] acc st a held := by
  rw [atomActs, kids] at gives
  dsimp only at gives
  cases value : literalValue t with
  | error why =>
    rw [value] at gives
    cases gives
  | ok v =>
    rw [value] at gives
    dsimp only at gives
    obtain ⟨ty, type, eq⟩ := Option.map_eq_some_iff.1 gives
    cases eq
    have walk : (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 1) n :
        (Held → Row SourcePt) → Row SourcePt) = fun k => k (.owned v) := by
      funext k
      rw [withAtom, kids]
      dsimp only
      rw [value]
    rw [walk] at row ⊢
    have formed : (Act.lit name v ty).formedIn st = true := by
      simp only [State.actsFormed, Bool.and_eq_true] at formed
      exact formed.1
    obtain ⟨taken, holds⟩ := named_after (prior := held) fun u _ _ =>
      lit_named laws wf formed (typed v ty value type) a u
    exact .here row (.refl _) taken (addValue_roots st name (.lit v) ty) fun u out _ => holds u out

/-! ## An atom of one place -/

private theorem kids_node (p : String) (ks : List Tree) : (Tree.node p ks).kids = ks := rfl

section Forms
variable {Q : Type} {prm : RowParams} {source : Source} {act : ActId} {names : List (String × String)} {n : Tree}
  {ps : List Tree}

/-- An atom that is a place, and no measure of one, reads it. -/
theorem withAtom_place (kids : n.kids = [.node "place" ps])
    (measure : measured? prm source (.node "place" ps) = none) (k : Held → Row Q) :
    withAtom prm source act names (fuel + 1) n k =
      withPlace prm source act names fuel (.node "place" ps) fun q => .read q k := by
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
    cases read : (made.2.reading name : Option (Act (R.setting src))) with
    | none => simp [found, read] at gives
    | some act =>
      simp only [found, read, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
        Prod.mk.injEq] at gives
      exact ⟨made.1, made.2, act, rfl, read, gives.1.symm, gives.2.symm⟩

/-- A `move` takes its place. -/
theorem withAtom_move {o : Tok} {p : Tree} (kids : n.kids = [.leaf o, p]) (k : Held → Row Q) :
    withAtom prm source act names (fuel + 1) n k = withPlace prm source act names fuel p fun q => .consume q k := by
  simp only [withAtom, kids]

/-- A place that is a binding's name is where the binding is. -/
theorem withPlace_name {t : Tok} {r : String} (scope : List.lookup t.text names = some r) (k : Place → Row Q) :
    withPlace prm source act names (fuel + 2) (.node "place" [.node "pbase" [.leaf t]]) k =
      k (Place.binding act r) := by
  simp only [withPlace, kids_node, scope, withSteps]

/-- Its name takes no act to find. -/
theorem placeActs_name {t : Tok} {r : String} (scope : List.lookup t.text rd.names = some r) :
    placeActs rd name (fuel + 1) (.node "place" [.node "pbase" [.leaf t]]) =
      some ([], { root := some r, path := [] }) := by
  simp [placeActs, kids_node, scope]

end Forms

/-! ## A name and its move -/

/-- A name of a binding of the function's own, which the row reads whole. -/
theorem name_evaluated (h : DescribePremises w permits src env) (free : RaceFreeRuns (R.code src) env)
    (reach : Reaches (R.code src) env (Machine.start (R.code src)) m) (ready : Ready m s f)
    (found : m.strand? s = some strand) (plain : strand.reach.redirect = []) (wf : st.WellFormed = true)
    {n : Tree} {t : Tok} {r : String} (kids : n.kids = [.node "place" [.node "pbase" [.leaf t]]])
    (scope : List.lookup t.text rd.names = some r)
    (measure : measured? (R.params src) (R.source src) (.node "place" [.node "pbase" [.leaf t]]) = none)
    (measure' : rd.measure (.node "place" [.node "pbase" [.leaf t]]) = none)
    (gives : atomActs rd name (fuel + 3) n = some (acts, x))
    (formed : st.actsFormed acts = true) (own : st.formal? r = none)
    (place : a.place r = some (Place.binding f.readAct r))
    (row : RowAt R src m s f strand E (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 3) n k)
      acc st a) :
    Evaluated E R src m s f strand (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 3) n) k acts
      (NameSays R src x) (Alike E) [] acc st a held := by
  have walk : (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 3) n :
      (Held → Row SourcePt) → Row SourcePt) = fun k => .read (Place.binding f.readAct r) k := by
    funext k
    rw [withAtom_place kids measure, withPlace_name scope]
  have acts_ : acts = [.read name r []] ∧ x = name := by
    obtain ⟨as, q, act, made, read, rfl, rfl⟩ := atomActs_place kids measure' gives
    rw [placeActs_name scope] at made
    cases made
    cases read
    exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := acts_
  rw [walk] at row ⊢
  have formed : (Act.read (σ := R.setting src) x r []).formedIn st = true := by
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    exact formed.1
  have fresh : st.fresh x = true ∧ st.capturePath r [] = true := by
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact formed.1
  have at_ : ∃ ver, st.rootVer r = some ver := by
    have captured := fresh.2
    unfold State.capturePath State.versionType at captured
    cases at_ : st.rootVer r with
    | none => simp [at_] at captured
    | some ver => exact ⟨ver, rfl⟩
  obtain ⟨ver, at_⟩ := at_
  have stays : (Place.binding f.readAct r).redirectBy strand.reach.redirect = Place.binding f.readAct r := by
    rw [plain]
    rfl
  have valid : holderValid a r = true := by
    obtain ⟨u, path, keeps, _⟩ := row.stands
    obtain ⟨old, there, _⟩ := row_reads h free reach ready found path
    rw [stays] at there
    refine holder_valid h free reach ready found path keeps row.valid ⟨ver, StateProof.mem_of_lookup _ at_⟩ place
      (below := []) (value := none) (kind := .read) (by simp) (.inl rfl) ?_ there
    show Attempt.access { kind := .read, place := _ } none = _
    rw [stays]
    rfl
  obtain ⟨new, alias_, made, _⟩ := fresh_parts fresh.1
  refine .read h free reach ready found row ?_ ?_
  · exact (readPlace_named h.laws (readable_of_wf wf) new (Option.isNone_iff_eq_none.mp alias_)
      (ne_entry_of_made made) r []).spec.kept.roots
  · intro old there
    rw [stays] at there
    obtain ⟨taken, holds⟩ := named_after (prior := held) fun u _ covers =>
      whole_named h.laws wf formed own at_ covers place there valid
    exact ⟨_, taken, fun u out _ => holds u out⟩

/-- A `move` of a binding of the function's own, which the row takes whole. The
acts read it and then consume it. -/
theorem move_evaluated (h : DescribePremises w permits src env) (free : RaceFreeRuns (R.code src) env)
    (reach : Reaches (R.code src) env (Machine.start (R.code src)) m) (ready : Ready m s f)
    (found : m.strand? s = some strand) (plain : strand.reach.redirect = []) (writes : WritesTake R src env m prior)
    (wf : st.WellFormed = true) {n : Tree} {o t : Tok} {r : String}
    (kids : n.kids = [.leaf o, .node "place" [.node "pbase" [.leaf t]]]) (scope : List.lookup t.text rd.names = some r)
    (gives : atomActs rd name (fuel + 3) n = some (acts, x)) {later : List (Act (R.setting src))}
    (edge : OnEdge R src m prior s f (acts ++ later) st a held) (formed : st.actsFormed acts = true)
    (own : st.formal? r = none) (named : referentBinding r = none) (temporary : ∀ i, r ≠ tempName "arg" i)
    (place : a.place r = some (Place.binding f.readAct r)) (placed : RootsPlaced R src m prior s f a)
    (row : RowAt R src m s f strand E (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 3) n k)
      acc st a) :
    Evaluated E R src m s f strand (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 3) n) k acts
      (NameSays R src x) (Alike E) [] acc st a held := by
  have walk : (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 3) n :
      (Held → Row SourcePt) → Row SourcePt) = fun k => .consume (Place.binding f.readAct r) k := by
    funext k
    rw [withAtom_move kids, withPlace_name scope]
  have acts_ : acts = [.read name r [], .write r [] .consumed (name ++ " consumed")] ∧ x = name := by
    rw [atomActs, kids] at gives
    simp [placeActs_name scope] at gives
    exact ⟨gives.1.symm, gives.2.symm⟩
  obtain ⟨rfl, rfl⟩ := acts_
  rw [walk] at row ⊢
  simp only [State.actsFormed, Bool.and_eq_true] at formed
  obtain ⟨reads, consumes, _⟩ := formed
  have fresh : st.fresh x = true ∧ st.capturePath r [] = true := by
    simp only [Act.formedIn, Bool.and_eq_true] at reads
    exact reads.1
  have at_ : ∃ ver, st.rootVer r = some ver := by
    have captured := fresh.2
    unfold State.capturePath State.versionType at captured
    cases at_ : st.rootVer r with
    | none => simp [at_] at captured
    | some ver => exact ⟨ver, rfl⟩
  obtain ⟨ver, at_⟩ := at_
  have stays : (Place.binding f.readAct r).redirectBy strand.reach.redirect = Place.binding f.readAct r := by
    rw [plain]
    rfl
  obtain ⟨u, path, keeps, same⟩ := row.stands
  obtain ⟨y, u', there, put, step⟩ := row_consumes h free reach ready found path
  have valid : holderValid a r = true := by
    rw [stays] at there
    refine holder_valid h free reach ready found path keeps row.valid ⟨ver, StateProof.mem_of_lookup _ at_⟩ place
      (below := []) (value := none) (kind := .consume) (by simp) (.inr temporary) ?_ there
    show Attempt.access { kind := .consume, place := _ } none = _
    rw [stays]
    rfl
  rcases walks_consume (P := SourcePt) strand.reach a.store (Place.binding f.readAct r) with
    ⟨z, t', here, gone, walk⟩ | ⟨why, owner, walk⟩
  rotate_left
  · refine .stops why walk fun operation => ?_
    rw [owner] at operation
    cases operation
  have alike : Alike E z y := alike_at keeps same there here
  have keeps' := keeps.consume put gone
  have after : E → t' = u' := fun e => by
    rw [same e, put] at gone
    exact (Option.some.inj gone).symm
  rw [stays] at there here put gone
  -- the read
  obtain ⟨new, alias_, made, _⟩ := fresh_parts fresh.1
  have kept : Kept st (st.perform (.read x r [])) := (readPlace_named h.laws (readable_of_wf wf) new
    (Option.isNone_iff_eq_none.mp alias_) (ne_entry_of_made made) r []).spec.kept
  obtain ⟨taken, holds⟩ := named_after (prior := held) fun u _ covers =>
    whole_named h.laws wf reads own at_ covers place here valid
  have wf' := (perform_wf transfersExtend h.laws wf reads).2
  have edge' : OnEdge R src m prior s f [.write r [] .consumed (x ++ " consumed")] (st.perform (.read x r [])) a _ :=
    onEdge_first (ys := later) (onEdge_after (xs := [.read x r []]) edge taken)
  have valid' : ValidWith m s f.readAct acc (st.perform (.read x r [])) a := by
    have valid := row.valid
    unfold ValidWith keepsValid at valid ⊢
    rw [kept.roots]
    exact valid
  -- the consumption
  have changed := step
  rw [stays] at changed
  have written : ∀ v, FromAct st (.read x r []) a a held v →
      CoversUnder (R.setting src) (st.perform (.read x r [])) a v →
      WrittenAt (st.perform (.read x r [])) v a (Place.binding f.readAct r) none
        (.write r [] .consumed (x ++ " consumed")) ∧
        WriteStands (st.perform (.read x r [])) v a (.write r [] .consumed (x ++ " consumed")) := by
    intro v _ covers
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
    show placeAtPath (R.setting src) (st.perform (.read x r [])) v r [] = _
    unfold placeAtPath
    simp [covers.2.1, place, version, direct]
  obtain ⟨b, out, taken', store, _, left⟩ := writes.takes s f strand ready found _ _ a _ acc ⟨edge', valid', fun _ _ _ => placed⟩ trivial
    (Place.binding f.readAct r) none t' written (fun _ => ⟨u', .inl ⟨_, u, _, _, path, changed⟩⟩) gone
  have left : ValidOn m s f.readAct acc
      [.access { kind := .consume, place := (Place.binding f.readAct r).redirectBy strand.reach.redirect } none]
      (st.perform (.read x r [])) a ((st.perform (.read x r [])).perform (.write r [] .consumed (x ++ " consumed"))) b := by
    rw [stays]
    exact left u' (.inl ⟨_, u, _, _, path, changed⟩) (keeps'.keepsReferences _ _)
  refine .gives _ z y b out (by rw [store]; exact walk) (taken.append taken') ⟨left.1, fun as => left.2 ?_⟩ ?_ alike
    ⟨⟨u', .step path step, by rw [store]; exact keeps', fun e => store.trans (after e)⟩, left.1⟩
  · unfold ValidAs at as ⊢
    rw [kept.roots]
    exact as
  · refine FormsProof.valued_kept h.laws taken' wf' ?_ (fun act mem => ?_) fun v o _ => holds v o
    · simp [State.actsFormed, consumes]
    · rw [List.mem_singleton] at mem
      subst mem
      rfl

end DescribeProof
end Kernel

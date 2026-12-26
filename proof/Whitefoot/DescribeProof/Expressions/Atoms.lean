import Whitefoot.DescribeProof.Expressions.ActsRead
import Whitefoot.DescribeProof.Expressions.Evaluated

/-!
# The atoms that read at most one binding (part L8, #2033)

A literal, whose row reads nothing, and a name, whose row reads the whole
binding: the two atoms no other walk is part of (`literal_evaluated`,
`name_evaluated`).
-/

namespace Kernel
namespace DescribeProof

open StateProof StateProof.Growing StateProof.ValueActs

variable {R : Reader} {src : SourceProgram} {env : Env} {w : Witness R} {permits : HostPermits}
  {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
  {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {held : SValuation → Prop} {acc : List RowEvent}
  {rd : ActReads (R.setting src)} {fuel : Nat} {name : String} {k : Held → Row SourcePt}
  {acts : List (Act (R.setting src))} {x : String}

/-- An evaluated atom's value: its name stands for it. -/
def NameSays (R : Reader) (src : SourceProgram) (x : String) : Says R src Held := fun st _ v h =>
  contentIn (evalAll (R.setting src) v st) (st.canon x) = some h

theorem literal_evaluated (laws : StateLaws (R.setting src)) (wf : st.WellFormed = true) {n : Tree} {t : Tok}
    (kids : n.kids = [.leaf t]) (typed : ∀ v ty, literalValue t = .ok v → rd.litTy v = some ty →
      typedHeld (R.setting src) (.owned v) ty = true)
    (gives : atomActs rd name (fuel + 1) n = some (acts, x)) (formed : st.actsFormed acts = true)
    (row : RowAt R src m s f strand (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 1) n k)
      acc st a) :
    Evaluated R src m s f strand (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 1) n) k acts
      (NameSays R src x) [] acc st a held := by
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
    exact .here row taken (addValue_roots st name (.lit v) ty) fun u out _ => holds u out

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
    (row : RowAt R src m s f strand (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 3) n k)
      acc st a)
    (whole : ∀ u held, RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (.read (Place.binding f.readAct r) k) u acc → u.get? (Place.binding f.readAct r) = some held →
        held.complete = true) :
    Evaluated R src m s f strand (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 3) n) k acts
      (NameSays R src x) [] acc st a held := by
  have walk : (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 3) n :
      (Held → Row SourcePt) → Row SourcePt) = fun k => .read (Place.binding f.readAct r) k := by
    funext k
    simp only [withAtom, kids, measure, withPlace, Tree.kids, scope, withSteps]
  have acts_ : acts = [.read name r []] ∧ x = name := by
    simp [atomActs, kids, measure', placeActs, Tree.kids, scope, PlaceAt.reading] at gives
    exact ⟨gives.1.symm, gives.2.symm⟩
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
    obtain ⟨u, path, keeps⟩ := row.stands
    obtain ⟨old, there, _⟩ := row_reads h free reach ready found path
    rw [stays] at there
    refine holder_valid h free reach ready found path keeps row.valid ⟨ver, StateProof.mem_of_lookup _ at_⟩ place
      (below := []) (value := none) ?_ there
    show Attempt.access { kind := .read, place := _ } none = _
    rw [stays]
    rfl
  obtain ⟨new, alias_, made, _⟩ := fresh_parts fresh.1
  refine .read h free reach ready found row (by rw [stays]; exact whole) ?_ ?_
  · exact (readPlace_named h.laws (readable_of_wf wf) new (Option.isNone_iff_eq_none.mp alias_)
      (ne_entry_of_made made) r []).spec.kept.roots
  · intro old there
    rw [stays] at there
    obtain ⟨taken, holds⟩ := named_after (prior := held) fun u _ covers =>
      whole_named h.laws wf formed own at_ covers place there valid
    exact ⟨_, taken, fun u out _ => holds u out⟩

end DescribeProof
end Kernel

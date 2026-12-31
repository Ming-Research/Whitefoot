module

public import Whitefoot.DescribeProof.FirstReads
public import Whitefoot.DescribeProof.Forms.Slots

/-!
# An assignment of what a call returned (part L8, #2122)

The assignment goes on at its phase 1: it takes the result out of its slot,
finds the target and writes there, over the value the target held or not. The
acts of the edge find the target and write the name the call's acts gave the
result, so they are taken in the arrival's store, where the slot still has it
(`Past`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed

/-! ## The names of slots -/

theorem displaced_unhashed : FirstReads.Unhashed displacedName := fun first => absurd first (by decide +kernel)

/-- Acts that place no root give none a slot's name. -/
theorem unslotted_after {σ : StateSetting} {st : State σ} {acts : List (Act σ)} {x : String} {pos : SPos}
    (rootless : Rootless acts) (unnamed : ∀ r ∈ st.roots, r.1 ≠ hiddenName x pos) :
    ∀ r ∈ (st.applyAll acts).roots, r.1 ≠ hiddenName x pos := by
  intro r mem
  obtain ⟨r', mem', same⟩ := rootless_roots rootless st r mem
  rw [← same]
  exact unnamed r' mem'

section SetAfter

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt} {fn : SourceFn} {pt : SourcePt} {pi : PosInfo}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {name : String} {pos : SPos}
  {caller : Option SiteCaller} {acc : List RowEvent} {x : String} {s0 : Store}

/-- A target found by a row past its slot, as `does_target` finds it. -/
theorem past_target (row : AtRow R src env entryStart m prior s f st0 strand fn pt pi rd fuel written) {p : Tree}
    (origin : RowOrigin R src f fn rd f.point.pos written p)
    (inside : Walked fn f.point.pos written p) (place : p.prod = "place") {tag v : String}
    {ws done : List (Act (R.setting src))} (gives : targetActs rd fuel tag v p = some ws)
    (along : Along R src m prior s f st0 inputs done a held) (edge : OnEdge R src f st0 (done ++ ws)) {h : Held}
    (value : ∀ w, held w → CoversUnder (R.setting src) (st0.applyAll done) a w →
      contentIn (evalAll (R.setting src) w (st0.applyAll done)) ((st0.applyAll done).canon v) = some h ∧
        ValueTyped (st0.applyAll done) w v)
    {Post : Store → List RowEvent → Control SourcePt → Prop} {k : KeyedPlace → Row SourcePt}
    (past : Past R src m s f st0 strand x (withPlace (R.params src) (R.source src) f.readAct rd.names fuel p k) acc
      done a s0)
    (rest : ∀ q act before b out acc s1, Along R src m prior s f st0 inputs before b out →
      Past R src m s f st0 strand x (k q) acc before b s1 → before ++ [act] = done ++ ws →
      (b.store.placeExists q.place = true → ∀ w, out w → CoversUnder (R.setting src) (st0.applyAll before) b w →
        WrittenAt (st0.applyAll before) w b q.place (some h) act ∧ WriteStands (st0.applyAll before) w b act) →
      Does strand.reach Post (R.SiteReached src) (k q) s1 acc) :
    Does strand.reach Post (R.SiteReached src)
      (withPlace (R.params src) (R.source src) f.readAct rd.names fuel p k) s0 acc := by
  cases found : placeActs rd tag fuel p with
  | none => simp [targetActs, found] at gives
  | some r =>
    obtain ⟨as, q⟩ := r
    cases writes : q.writing (σ := R.setting src) v tag with
    | none => simp [targetActs, found, writes] at gives
    | some act =>
      have eq : as ++ [act] = ws := by simpa [targetActs, found, writes] using gives
      subst eq
      have edge : OnEdge R src f st0 (done ++ as ++ [act]) := by
        rw [List.append_assoc]
        exact edge
      refine past_place row origin inside place found along edge (fun _ => ?_) past
        fun h' b out acc s1 along' walked past is => ?_
      · obtain ⟨path, mem, used⟩ := writing_place writes
        exact ⟨act, path, mem, used, edge⟩
      · exact rest h' act (done ++ as) b out acc s1 along' past (List.append_assoc _ _ _)
          (target_written row.laws row.wellFormed found writes (by
            obtain ⟨after, mem⟩ := edge
            exact row.formed _ after mem) walked value is)

/-- What the acts of the target write has the type of its place [TYPE-5]. -/
def TargetFits {σ : StateSetting} (st : State σ) (rd : ActReads σ) (fuel : Nat) (pos : SPos) (p : Tree) : Prop :=
  ∀ tag ws, targetActs rd fuel tag s!"{pos}.0 {"result"}" p = some ws → st.actsFormed ws = true →
    ∀ before act, before ++ [act] = ws → act.WritesTyped (st.applyAll before)

/-- An assignment whose value a call returned. -/
theorem set_after_takes (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 1, caller⟩ pi rd fuel written)
    (kind : pi.stmt.prod = "set_stmt") {p : Tree} (target : pi.stmt.kids.find? (·.prod == "place") = some p)
    (origin : RowOrigin R src f fn rd f.point.pos written p)
    (within : Walked fn f.point.pos written p) (place : p.prod = "place")
    (update : updateOf (R.params src) (R.source src) pi.stmt = none)
    (updated : targetUpdateOf? (R.params src) (R.source src) name pi.stmt = none) (spare : Spare R src m f strand)
    (unnamed : ∀ r ∈ st0.roots, r.1 ≠ displacedName) (fits : TargetFits st0 rd fuel pos p)
    (free : SlotFree R src m f strand (hiddenName "result" pos))
    (owned : ∀ h, a.store.get? (Place.binding f.readAct (hiddenName "result" pos)) = some h → h.targets = none)
    (unslotted : ∀ r ∈ st0.roots, r.1 ≠ hiddenName "result" pos)
    (slot : ∀ h, a.store.get? (Place.binding f.readAct (hiddenName "result" pos)) = some h → ∀ w, held w →
      CoversUnder (R.setting src) st0 a w →
        contentIn (evalAll (R.setting src) w st0) (st0.canon s!"{pos}.0 {"result"}") = some h ∧
          ValueTyped st0 w s!"{pos}.0 {"result"}")
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 1, caller⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 1, caller⟩ pi rd fuel a.store acc := by
  have test : testKind? pi.stmt = none := by simp [testKind?, valueForm?, kind]
  have next : pi.next = followingWith fn.body pos := row.next
  have named : fn.name = name := row.named.symm
  cases writes : targetActs rd fuel s!"{pos}.{1} {"written"}" s!"{pos}.0 {"result"}" p with
  | none =>
    refine absurd ?_ row.some_
    simp only [stmtEdges, early1, test, kind, named, update, updated, target, writes, Option.getD_none,
      Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  | some ws =>
    have edges : stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, 1, caller⟩ pi.stmt rd
        fuel = mkEdge fn ⟨name, pos, 1, caller⟩ [] 0 (followingWith fn.body pos) ws none [] := by
      simp only [stmtEdges, early1, test, kind, named, update, updated, target, writes, Option.getD_none,
        Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    have rootless := target_rootless writes
    have edge_ : OnEdge R src f st0 ws :=
      onEdge_of_made (fun e mem => row.listed e (by rw [edges]; exact mem)) (by rw [← edges]; exact row.some_)
        rootless.plain
    have formed : st0.actsFormed ws = true := by
      obtain ⟨after, there⟩ := edge_
      exact row.formed _ _ there
    have ends : ∀ {d : ArrivalAt (R.setting src)} {last : SValuation → Prop} {t : Store} {acc : List RowEvent}
        {first : List (Place × (Owned → List ObjId))} {aside : List String},
        Along R src m prior s f st0 inputs ws d last →
        RowLeaves m s f.readAct acc t (st0.applyAll ws) d [] aside (owedConsumes strand.reach [] first) →
        (∀ y ∈ first, y.1 = Place.binding f.readAct displacedName) →
        Does strand.reach (Went R src m prior s f st0 inputs strand.reach
            (mkEdge fn ⟨name, pos, 1, caller⟩ [] 0 (followingWith fn.body pos) ws none [])) (R.SiteReached src)
          (edge (fun q _ => q) (R.params src) posInfo fn f.readAct pos 1
            (takenNames (R.params src) (R.source src) name pi.stmt pos) (followingWith fn.body pos) first) t acc := by
      intro d last t acc first aside along left temporary
      have went := does_edge (Site := R.SiteReached src) (r := strand.reach) (pt := ⟨name, pos, 1, caller⟩)
        (hidden := takenNames (R.params src) (R.source src) name pi.stmt pos) (established := []) (extra := [])
        (k := 0) (target := followingWith fn.body pos) (owns := []) (aside := aside) (first := first) (t := t)
        (es := mkEdge fn ⟨name, pos, 1, caller⟩ [] 0 (followingWith fn.body pos) ws none [])
        row.named rfl row.released
        (fun y mem => by rw [taken_slot mem]; exact ⟨free.reserved, unslotted_after rootless unslotted⟩)
        (fun y mem q ph n hn same => by
          rw [temporary y mem] at same
          have same : displacedName = n := (Root.binding.inj same).2
          rw [leaving_append] at hn
          rcases List.mem_append.1 hn with hn | hn
          · have eq := taken_slot (List.mem_filter.1 hn).1
            exact FirstReads.hidden_hashed "result" pos (eq ▸ same ▸ displaced_unhashed)
          · exact (row.bindings q ph n hn).2 same.symm)
        (fun q ph y mem => (row.bindings q ph y mem).1) (fun _ h => by cases h) rootless.within
        (row.places along edge_ rootless) along left
        (fun e mem => by
          rw [List.map_nil, List.append_nil] at mem
          exact mem)
      rw [List.append_nil] at went
      exact forget_cut went
    unfold Takes
    have stood := begun.stood
    revert stood
    rw [edges]
    simp only [stmtRow, early1, kind, target, update, updated, next, row.scope, row.fuels, BEq.rfl, Nat.reduceBEq,
      Bool.false_eq_true, ↓reduceIte]
    intro stood
    refine does_take row.plain free owned stood fun h s0 acc got past => ?_
    refine past_target row origin within place writes begun.along edge_ (slot h got) past
      fun q act before c last acc s1 along past eq written => ?_
    have eq : before ++ [act] = ws := eq
    have edge' : OnEdge R src f st0 (before ++ [act]) := by
      rw [eq]
      exact edge_
    have rootless' : Rootless (before ++ [act]) := eq ▸ rootless
    revert past
    split
    · exact fun _ => does_outside fun owner => absurd owner (by decide +kernel)
    · intro past
      refine past_write row along edge' (fits _ ws writes formed before act eq) written past fun d last' acc s2 along past => ?_
      rw [eq] at along past
      exact ends along (past.leaves free.reserved (unslotted_after rootless unslotted)) fun _ mem => nomatch mem
    · intro past
      refine past_displaced row along edge' (fits _ ws writes formed before act eq) written spare
        (unnamed_after (fun y mem => rootless' y (List.mem_append_left _ mem)) unnamed)
        (unnamed_after rootless' unnamed) free.reserved (unslotted_after rootless' unslotted) past
        fun d last' t acc along left => ?_
      rw [eq] at along left
      exact ends along (left _) fun y mem => by rw [List.mem_singleton.1 mem]

end SetAfter

end FormsProof

end Kernel

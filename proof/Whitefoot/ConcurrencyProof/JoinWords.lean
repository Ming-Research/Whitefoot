import Whitefoot.ConcurrencyProof.JoinFrozen
import Whitefoot.ConcurrencyProof.JoinAvailable
import Whitefoot.ConcurrencyProof.JoinLaunch
import Whitefoot.ConcurrencyProof.MemberPlaceFrame
import Whitefoot.ConcurrencyProof.MemberPlaces
import Whitefoot.ConcurrencyProof.MemberRestrict
import Whitefoot.ConcurrencyProof.ReplaySides

/-! # The starter's words after the last child (#1639)

The shared statement is `JoinWordsAgree` in `ConcurrencyLemmas.lean`: after
every child of a nested join, a word that neither execution has recorded dead
agrees between the actual machine after the join and the isolated machine
after the replay. #1602 corrected the comparison it speaks of, from a word
private to the starter in the isolated machine to a word neither execution has
recorded dead (`MemberRetained`), and made `JoinReplayed.words` hand on each
word the replay of a child leaves as it was.

A word is claimed by a step that holds it private, and an unbarred member's
shared access can only be of a cell private to that member (`wordClaim`). A
step between the launch and the join, below the starter, therefore changes the
root of a word only if the word's creator lies under the child that takes the
step (`insideKeep`). The creating origin `o.1` of the object sorts every word
into one of two cases.

* A child `z` of the join with `z <+: o.1`. The child's isolated run from the
  launch holds the creation. `MemberPosition.control` carries the actual join
  to the child's return, the replay's `written` and `untouched` carry that
  return to the replayed machine, and each later child leaves the word as it
  was (`JoinReplayed.words`). A claim of a part of the word comes only after the
  whole word was written (`Change.word`, `wordFrom`), so the child's run either
  writes the whole root, which `written` compares, or touches no part of it,
  which `untouched` compares.
* Any other word. No step below the starter between the launch and the join
  changes it, the isolated pause agrees with the actual launch through
  `MemberPosition.control` and `Launch.launchStart`, and each replay keeps it
  (`JoinReplayed.words`). Steps outside the starter preserve the place
  (`OutsidePreserves`).

The proofs read the one-step law of `MemberObjectPlaces.lean` through
`ObjectRootSteps` and `ObjectEvents.lean`, and the frozen values' proof
(`JoinFrozen.lean`). -/

namespace Kernel
namespace JoinWords

open ObjectPlaces JoinFrozen
open StorePut (agrees_symm)

variable {C P Q : Type} [Code C P] {c : C} {env : Env}

/-- A word that neither execution has recorded dead is not dead. -/
theorem liveLife {m : Machine P} {o : ObjId} (live : (m.obj? o).all Obj.live = true) :
    ObjectPlaces.life m o ≠ some false := by
  intro dead
  have := (dead_iff m o).mpr dead
  rw [this] at live
  cases live

/-- Agreement along a path follows from agreement across each step of it. -/
theorem agreeAlong {env' : Env} {e : Machine P} {p : Place} {x : Machine P}
    (path : Reaches c env' x e)
    (h : ∀ (u v : Machine P) (src : StepSource), Reaches c env' x u →
      stepAt c env' u src = some v → Reaches c env' v e → PlaceAgrees u.store v.store p) :
    PlaceAgrees x.store e.store p := by
  induction path with
  | refl => exact PlaceFrame.same _ _
  | step u u' w src step rest ih =>
    exact PlaceFrame.chain (h u u' src (.refl u) step rest)
      (ih fun a v s' ra st rb => h a v s' (Reaches.append (.step u u' u' src step (.refl u')) ra) st rb)

/-! ## The word root of a step and of a path -/

/-- One step of any source, from a machine at which the word holds nothing: each access it
makes at the word that is not a read is the write of the whole root that creates the object,
or a consumption made after the object is dead. -/
theorem stepWord (law : StepLaw (P := P) c) {env' : Env} {m n : Machine P} {src : StepSource}
    {o : ObjId} (ok : ObjectPlaces.Valid o (.word o) m) (step : stepAt c env' m src = some n)
    (empty : m.store.root? (.word o) = none) :
    ∀ b : Access, Seen m n b → b.place.root = .word o → b.kind ≠ .read →
      (b.kind = .write ∧ b.place.path = []) ∨
      (b.kind = .consume ∧ ObjectPlaces.life n o = some false) := by
  rcases stepCases ok step with h | q
  · exact (law ok h).word rfl empty
  · rintro b ⟨ev, mem, kind⟩ root notRead
    obtain ⟨es, eq, safe⟩ := q.log
    rw [stepEvents_append eq] at mem
    obtain ⟨no, cons⟩ := safe ev mem b kind root
    cases hk : b.kind with
    | read => exact (notRead hk).elim
    | write => exact (no hk).elim
    | consume => exact .inr ⟨rfl, q.live.trans (cons hk)⟩

/-- From a machine at which the word holds nothing, along a path to one at which the object is
not dead: either an event writes the word's whole root, or no event writes or consumes any part
of it. A claim of a part of the word needs a value there, so the first write is the one that
creates the word. -/
theorem wordFrom (law : StepLaw (P := P) c) {env' : Env} {o : ObjId} {a b : Machine P}
    (inv : FrameStep.Inv a) (path : Reaches c env' a b)
    (ok : ObjectPlaces.Valid o (.word o) a) (live : ObjectPlaces.life b o ≠ some false)
    (empty : a.store.root? (.word o) = none) :
    (∃ e ∈ stepEvents a b, ∃ acc : Access, e.kind = .access acc ∧ acc.kind = .write ∧
        acc.place.root = .word o ∧ acc.place.path = []) ∨
      ∀ e ∈ stepEvents a b, ∀ acc : Access, e.kind = .access acc → acc.writes = true →
        acc.place.root ≠ .word o := by
  induction path with
  | refl w =>
    right
    intro e he
    have h0 : stepEvents w w = [] := List.drop_eq_nil_of_le (by simp)
    rw [h0] at he
    cases he
  | step u u' w src step rest ih =>
    have okU' : ObjectPlaces.Valid o (.word o) u' := validStep law ok step
    have rel := FrameStep.stepAt_rel inv step
    have liveU' : ObjectPlaces.life u' o ≠ some false :=
      fun d => live ((along law okU' rest).2.2.2 d)
    have pre : u'.trace.toList <+: w.trace.toList := tracePrefixInv rel.now rest
    have split := ObjectPlaces.eventsAppend rel.trace pre
    by_cases hD : ∃ e ∈ stepEvents u u', ∃ acc : Access, e.kind = .access acc ∧
        acc.writes = true ∧ acc.place.root = .word o
    · left
      obtain ⟨e, he, acc, hk, hw, hroot⟩ := hD
      have nr : acc.kind ≠ .read := fun h => by simp [Access.writes, h] at hw
      rcases stepWord law ok step empty acc ⟨e, he, hk⟩ hroot nr with ⟨wr, path⟩ | ⟨_, dead⟩
      · exact ⟨e, by rw [split]; exact List.mem_append_left _ he, acc, hk, wr, hroot, path⟩
      · exact (liveU' dead).elim
    · have quiet1 : ∀ e ∈ stepEvents u u', ∀ acc : Access, e.kind = .access acc →
          acc.writes = true → acc.place.root ≠ .word o :=
        fun e he acc hk hw hr => hD ⟨e, he, acc, hk, hw, hr⟩
      have same : u.store.root? (.word o) = u'.store.root? (.word o) :=
        rootStable inv (fun _ _ h => by cases h) (.step u u' u' src step (.refl u')) quiet1
      rcases ih rel.now okU' live (same.symm.trans empty) with first | quiet
      · left
        obtain ⟨e, he, acc, hk, wr, hroot, path⟩ := first
        exact ⟨e, by rw [split]; exact List.mem_append_right _ he, acc, hk, wr, hroot, path⟩
      · right
        intro e he acc hk hw
        rw [split] at he
        rcases List.mem_append.mp he with h | h
        · exact quiet1 e h acc hk hw
        · exact quiet e h acc hk hw

section Join

variable {J : Judges Q} {V : Views Q} {den : Denotes Q} {T : Place → Owned → Prop}
  {m : Machine P} {y : StrandId} {k : MemberKey} {st : Strand P} {b : MemberSite P}
  {ids : List StrandId} {n start after next : Machine P} {t : Strand P}

/-! ## Between the launch and the join -/

theorem reachStart (ready : JoinReady c env m y k st b ids n) :
    Reaches c env (Machine.start c) b.start := by
  obtain ⟨reachB, _, _, _, _, _, _, step, _⟩ := ready.wait.launch
  exact Reaches.append reachB (.step _ _ _ (.strand _) step (.refl _))

/-- The one-step law holds of a word at every machine between the launch and the join. -/
theorem validAt (law : StepLaw (P := P) c) (ready : JoinReady c env m y k st b ids n)
    {u : Machine P} {o : ObjId} (ru : Reaches c env b.start u) :
    ObjectPlaces.Valid o (.word o) u :=
  (along law (initial (P := P) c (o := o) (r := .word o) (Or.inr rfl))
    (Reaches.append (reachStart ready) ru)).1

/-- A step below the starter between the launch and the join keeps a word's root, unless the
word's creator lies under one of the children of the launch: the step creates the word, or a
child that holds it private claims it. -/
theorem insideKeep (facts : MemberFacts c env J V den T m)
    (ready : JoinReady c env m y k st b ids n) {u v : Machine P} {src : StepSource} {o : ObjId}
    (path : Reaches c env b.start u) (step : stepAt c env u src = some v)
    (rest : Reaches c env v m) (inside : y <+: u.originOf src.concerns)
    (live : ObjectPlaces.life v o ≠ some false) :
    u.store.root? (.word o) = v.store.root? (.word o) ∨
      ∃ z ∈ ids, z <+: o.1 ∧ z <+: u.originOf src.concerns := by
  have law : StepLaw (P := P) c := ObjectPlaces.stepLaw c
  have ok : ObjectPlaces.Valid o (.word o) u := validAt law ready path
  by_cases same : u.store.root? (.word o) = v.store.root? (.word o)
  · exact .inl same
  · right
    rcases stepCases ok step with strand | quiet
    · have ch := law ok strand
      rcases ch.changed same with ⟨_, creator⟩ | dead | ⟨_, row⟩
      · obtain ⟨_, _, _, z, hz, _, branch, _⟩ :=
          JoinProtection.branchOfStep facts ready path step rest inside
        exact ⟨z, hz, by rw [creator]; exact branch, branch⟩
      · exact (live dead).elim
      · obtain ⟨a, ⟨e, he, kind⟩, root, shared⟩ := row.shared
        obtain ⟨z, hz, branch, priv⟩ :=
          JoinProtection.wordClaim facts ready path step rest inside he kind shared
        obtain ⟨o', eq, pre⟩ := ReplaySides.privateWord_prefix priv
        obtain rfl : o' = o := Root.word.inj (eq.symm.trans root)
        exact ⟨z, hz, pre, branch⟩
    · exact (same quiet.root.symm).elim

/-- A word no child of the launch creates keeps its root from the launch to the join. -/
theorem olderActual (facts : MemberFacts c env J V den T m)
    (ready : JoinReady c env m y k st b ids n) {o : ObjId} {p : Place} (hp : p.root = .word o)
    (hnc : ∀ z ∈ ids, ¬ z <+: o.1) (liveM : ObjectPlaces.life m o ≠ some false)
    (out : ∀ (u v : Machine P) (src : StepSource), Reaches c env b.start u →
      stepAt c env u src = some v → Reaches c env v m → ¬ y <+: u.originOf src.concerns →
      PlaceAgrees u.store v.store p)
    (path : Reaches c env b.start m) : PlaceAgrees b.start.store m.store p := by
  have law : StepLaw (P := P) c := ObjectPlaces.stepLaw c
  refine agreeAlong path fun u v src ru stp rv => ?_
  by_cases hin : y <+: u.originOf src.concerns
  · have okV : ObjectPlaces.Valid o (.word o) v := validStep law (validAt law ready ru) stp
    have liveV : ObjectPlaces.life v o ≠ some false :=
      fun d => liveM ((along law okV rv).2.2.2 d)
    rcases insideKeep facts ready ru stp rv hin liveV with same | ⟨z, hz, hzo, _⟩
    · exact agrees_of_root hp (Or.inr rfl) same
    · exact (hnc z hz hzo).elim
  · exact out u v src ru stp rv hin

/-! ## The replay -/

/-- A word no child of the launch creates is as at the isolated launch at every cut of the
replay: each replay leaves the words it does not own. -/
theorem isolatedOlder (roots : ObjectRootSteps)
    (toStart : Reaches c env (Machine.start c) start)
    (toAfter : StepsAlone c env.solo y (fun _ => True) start after)
    (hid : b.starter.id = y) {o : ObjId} (hnc : ∀ z ∈ ids, ¬ z <+: o.1) {p : Place}
    (hp : p.root = .word o) {done rest : List StrandId} {q : Machine P}
    (pre : JoinPrefix c env T m st b ids after done rest q) :
    (q.obj? o).all Obj.live = true → PlaceAgrees after.store q.store p := by
  induction pre with
  | launch => exact fun _ => PlaceFrame.same _ _
  | extend done rest z q child key uz varied v current frames out prev pos inp con rep link ih =>
    intro liveOut
    have soloQ : StepsAlone c env.solo y (fun _ => True) start q :=
      StepsAlone.trans toAfter (joinPrefix_alone prev hid)
    have liveQ : (q.obj? o).all Obj.live = true :=
      liveBack roots toStart (StepsAlone.reaches soloQ) (StepsAlone.reaches rep.path) liveOut
    exact PlaceFrame.chain (ih liveQ)
      (agrees_of_root hp (Or.inr rfl) (rep.words o (hnc z inp.child) liveOut).symm)

/-! ## A word created in a child's subtree -/

theorem wordChild (roots : ObjectRootSteps) (absent : AbsentRootsEmpty)
    (fresh : JoinChildrenFresh)
    (inputs : JoinOrderInputs c env J V den T m y k st b ids n start after next t)
    (toStart : Reaches c env (Machine.start c) start)
    (toAfter : StepsAlone c env.solo y (fun _ => True) start after)
    {z : StrandId} (hz : z ∈ ids) {o : ObjId} (hzo : z <+: o.1) {p : Place}
    (hp : p.root = .word o) (liveM : (m.obj? o).all Obj.live = true) {u : Machine P}
    (pre : JoinPrefix c env T m st b ids after ids [] u)
    (liveU : (u.obj? o).all Obj.live = true)
    (hout : OutsidePreserves c env start next y p) : PlaceAgrees m.store u.store p := by
  have law : StepLaw (P := P) c := ObjectPlaces.stepLaw c
  have hid : b.starter.id = y := inputs.paused.id
  obtain ⟨_, _, _, _, startB, _⟩ := inputs.paused.birth
  obtain ⟨reachB, _, _, _, _, _, _, step, toM⟩ := inputs.ready.wait.launch
  have reachBS : Reaches c env (Machine.start c) b.start :=
    Reaches.append reachB (.step _ _ _ (.strand _) step (.refl _))
  have startBS : Reaches c env start b.start :=
    Reaches.append startB (.step _ _ _ (.strand _) step (.refl _))
  have mn : Reaches c env m next := .step m next next (.strand y) inputs.step (.refl next)
  have facts := inputs.facts
  have hms : MemberStart c env m y k start := memberStartAt inputs
  have soloOf : ∀ done rest q, JoinPrefix c env T m st b ids after done rest q →
      StepsAlone c env.solo y (fun _ => True) start q :=
    fun _ _ _ pre => StepsAlone.trans toAfter (joinPrefix_alone pre hid)
  have emptyAt : ∀ x, StepsAlone c env.solo y (fun _ => True) start x → x.obj? o = none →
      x.store.root? (.word o) = none := fun x hx hn =>
    ((absent C P Q c env J V den T m facts o).2 y k start hms x hx hn).2
  have nd := inputs.launched.distinct
  have apart : ∀ cl ∈ b.cells, p.overlaps (b.starter.reached cl.cell) = false :=
    fun cl hcl => apart_of hp (starterRoot inputs.available hcl).2
  -- Steps outside a child that holds the word private leave it as it was.
  have outside : ∀ z' ∈ ids, z' <+: o.1 → OutsidePreserves c env b.start m z' p := by
    intro z' hz' hz'o u' v' src ru stp rv hnot
    by_cases hin : y <+: u'.originOf src.concerns
    · have okV : ObjectPlaces.Valid o (.word o) v' := validStep law (validAt law inputs.ready ru) stp
      have liveV : ObjectPlaces.life v' o ≠ some false :=
        fun d => liveLife liveM ((along law okV rv).2.2.2 d)
      rcases insideKeep facts inputs.ready ru stp rv hin liveV with same | ⟨z2, hz2, hz2o, hz2org⟩
      · exact agrees_of_root hp (Or.inr rfl) same
      · exfalso
        obtain ⟨j, _, zeq⟩ := launchIds inputs.launched hz'
        obtain ⟨j2, _, z2eq⟩ := launchIds inputs.launched hz2
        have eq := sameGeneration zeq z2eq hz'o hz2o
        exact hnot (by rw [eq]; exact hz2org)
    · exact hout u' v' src (Reaches.append startBS ru) stp (Reaches.append rv mn) hin
  have main : ∀ done rest q, JoinPrefix c env T m st b ids after done rest q →
      done ++ rest = ids ∧
        (z ∈ done → (q.obj? o).all Obj.live = true → PlaceAgrees m.store q.store p) := by
    intro done rest q pre'
    induction pre' with
    | launch => exact ⟨rfl, fun h => nomatch h⟩
    | extend done rest z' q child key uz varied v current frames out prev pos inp con rep link ih =>
      obtain ⟨hdone, ihq⟩ := ih
      refine ⟨by rw [List.append_assoc, List.singleton_append]; exact hdone, ?_⟩
      intro hmem liveOut
      have soloQ := soloOf _ _ _ prev
      rcases List.mem_append.mp hmem with hd | hzz
      · -- an earlier child: this child owns no part of the word
        have liveQ : (q.obj? o).all Obj.live = true :=
          liveBack roots toStart (StepsAlone.reaches soloQ) (StepsAlone.reaches rep.path) liveOut
        have agMQ := ihq hd liveQ
        have notOwn : ¬ z' <+: o.1 := by
          intro hz'o
          obtain ⟨j, _, zeq⟩ := launchIds inputs.launched hz
          obtain ⟨j', _, z'eq⟩ := launchIds inputs.launched inp.child
          have same := sameGeneration zeq z'eq hzo hz'o
          have nd' : (done ++ z' :: rest).Nodup := by rw [hdone]; exact nd
          exact (List.pairwise_append.mp nd').2.2 z hd z' List.mem_cons_self same
        exact PlaceFrame.chain agMQ
          (agrees_of_root hp (Or.inr rfl) (rep.words o notOwn liveOut).symm)
      · -- the child itself
        have hzz' : z = z' := List.mem_singleton.mp hzz
        have hzo' : z' <+: o.1 := by rw [← hzz']; exact hzo
        have hfresh := fresh C P Q c env J V den T m y k st b ids n start after next t inputs
          z' inp.child o hzo'
        have freshQ : q.obj? o = none := hfresh.2 done (z' :: rest) q prev List.mem_cons_self
        have freshS : b.start.obj? o = none := hfresh.1
        have rQ : q.store.root? (.word o) = none := emptyAt q soloQ freshQ
        have reachUz : Reaches c env.solo b.start uz := StepsAlone.reaches pos.alone
        obtain ⟨_, htrace, _, hobjs, _, hstore, _⟩ := con
        have objEq : uz.obj? o = v.obj? o := by
          unfold Machine.obj?
          rw [hobjs]
        have liveUz : (uz.obj? o).all Obj.live = true := by
          rw [objEq, ← rep.born o hzo']
          exact liveOut
        have agMU : PlaceAgrees m.store uz.store p := by
          obtain ⟨tz, _, _, agree⟩ := pos.control
          exact agree p ((retained_obj (Or.inr hp)).mpr ⟨liveM, liveUz⟩)
            (outside z' inp.child hzo')
        have rootEq : v.store.root? (.word o) = uz.store.root? (.word o) := by
          have := hstore ⟨.word o, []⟩ (fun a n h => by cases h)
          rwa [Store.get?_root, Store.get?_root] at this
        have agUV : PlaceAgrees uz.store v.store p :=
          agrees_of_root hp (Or.inr rfl) rootEq.symm
        have invS : FrameStep.Inv b.start :=
          FrameStep.inv_reaches reachBS (FrameStep.inv_start c)
        have okS : ObjectPlaces.Valid o (.word o) b.start :=
          (along law (initial (P := P) c (o := o) (r := .word o) (Or.inr rfl)) reachBS).1
        have rS : b.start.store.root? (.word o) = none :=
          ((absent C P Q c env J V den T m facts o).1 b.start ⟨reachBS, toM⟩ freshS).2
        have agVO : PlaceAgrees v.store out.store p := by
          rcases wordFrom law invS reachUz okS (liveLife liveUz) rS with
            ⟨e, he, acc, hk, wr, hroot, hpath⟩ | quiet
          · obtain ⟨i, hi, hrec⟩ := ObjectPlaces.mem_stepEvents he
            have hrecV : v.trace[i]? = some e := by rw [htrace]; exact hrec
            exact rep.written p (by rw [hp]; exact fun h => h) apart
              (by rw [hp]; exact Or.inl hzo') i e acc hi hrecV hk (release_false hrecV hk wr)
              (by simp [Access.writes, wr]) (by simp [Place.covers, hp, hroot, hpath])
          · have stable := rootStable invS (fun _ _ h => by cases h) reachUz quiet
            have rV : v.store.root? (.word o) = none := by
              rw [rootEq, ← stable, rS]
            have nf : ¬ InFootprint b.start v p := by
              rintro (⟨e, he, acc, hk, hw, hov⟩ | ⟨act, name, hr, _⟩)
              · refine quiet e ?_ acc hk hw ((StorePut.overlaps_root hov).trans hp)
                unfold stepEvents at he ⊢
                rw [htrace] at he
                exact he
              · rw [hp] at hr
                cases hr
            have agVQ : PlaceAgrees v.store q.store p :=
              agrees_of_root hp (Or.inr rfl) (rV.trans rQ.symm)
            exact PlaceFrame.chain agVQ
              (rep.untouched p (by rw [hp]; exact fun h => h) apart
                (by rw [hp]; exact Or.inl hzo') nf)
        exact PlaceFrame.chain agMU (PlaceFrame.chain agUV agVO)
  exact (main ids [] u pre).2 hz liveU

/-! ## A word no child creates -/

theorem wordOlder (roots : ObjectRootSteps)
    (inputs : JoinOrderInputs c env J V den T m y k st b ids n start after next t)
    (toStart : Reaches c env (Machine.start c) start)
    (toAfter : StepsAlone c env.solo y (fun _ => True) start after)
    {o : ObjId} (hnc : ∀ z ∈ ids, ¬ z <+: o.1) {p : Place} (hp : p.root = .word o)
    (liveN : (next.obj? o).all Obj.live = true) {u : Machine P}
    (pre : JoinPrefix c env T m st b ids after ids [] u)
    (liveU : (u.obj? o).all Obj.live = true)
    (hout : OutsidePreserves c env start next y p) : PlaceAgrees m.store u.store p := by
  have hid : b.starter.id = y := inputs.paused.id
  obtain ⟨_, _, _, _, startB, _⟩ := inputs.paused.birth
  obtain ⟨reachB, _, _, _, _, _, _, step, rest⟩ := inputs.ready.wait.launch
  have reachBS : Reaches c env (Machine.start c) b.start :=
    Reaches.append reachB (.step _ _ _ (.strand _) step (.refl _))
  have startBS : Reaches c env start b.start :=
    Reaches.append startB (.step _ _ _ (.strand _) step (.refl _))
  have reachM : Reaches c env (Machine.start c) m := Reaches.append reachBS rest
  have bm : Reaches c env b.before m := .step _ _ _ (.strand _) step rest
  have mn : Reaches c env m next := .step m next next (.strand y) inputs.step (.refl next)
  have bn : Reaches c env b.before next := Reaches.append bm mn
  have liveM : (m.obj? o).all Obj.live = true := liveBack roots reachM (.refl m) mn liveN
  -- the actual machine from the launch to the join
  have out : ∀ (u' v' : Machine P) (src : StepSource), Reaches c env b.start u' →
      stepAt c env u' src = some v' → Reaches c env v' m → ¬ y <+: u'.originOf src.concerns →
      PlaceAgrees u'.store v'.store p :=
    fun u' v' src ru stp rv hin => hout u' v' src (Reaches.append startBS ru) stp (Reaches.append rv mn) hin
  have actual : PlaceAgrees b.start.store m.store p :=
    olderActual inputs.facts inputs.ready hp hnc (liveLife liveM) out rest
  -- the isolated pause against the actual machine before the launch
  have liveB : (b.before.obj? o).all Obj.live = true :=
    liveBack roots reachB (.refl b.before) bn liveN
  have toU : Reaches c env.solo n u :=
    Reaches.append (.step n after after (.strand y) inputs.launch (.refl after))
      (StepsAlone.reaches (joinPrefix_alone pre hid))
  have liveNn : (n.obj? o).all Obj.live = true :=
    liveBack roots toStart (StepsAlone.reaches inputs.paused.alone) toU liveU
  have outB : OutsidePreserves c env start b.before y p :=
    fun u' v' src hu step' hv ho => hout u' v' src hu step' (Reaches.append hv bn) ho
  obtain ⟨tn, _, _, agreeN⟩ := inputs.paused.control
  have agBN : PlaceAgrees b.before.store n.store p :=
    agreeN p ((retained_obj (Or.inr hp)).mpr ⟨liveB, liveNn⟩) outB
  -- the isolated launch against the actual one
  obtain ⟨starts, _, _⟩ := Launch.launchStart memberFactsRestrict memberPlacesStable
    inputs.facts inputs.ready.wait inputs.paused inputs.launch
  have launchAgrees : PlaceAgrees after.store b.start.store p :=
    starts p (fun z _ name => by rw [hp]; exact fun h => by cases h)
      (fun q hq => PlaceFrame.agrees_below agBN hq)
  -- the replay
  have replay : PlaceAgrees after.store u.store p :=
    isolatedOlder roots toStart toAfter hid hnc hp pre liveU
  exact PlaceFrame.chain (agrees_symm actual)
    (PlaceFrame.chain (agrees_symm launchAgrees) replay)

end Join

end JoinWords

/-- #1639. After every child of a nested join, a word neither execution has recorded dead
agrees. -/
theorem joinWordsAgree : JoinWordsAgree := by
  intro roots absent fresh _started _paths C P Q _ c env J V den T m y k st b ids n start after next
    t inputs u pre _s _hs _ctl _cells o p hp ret hout
  have ret' : ObjectRetained next u o := (JoinFrozen.retained_obj (Or.inr hp)).mp ret
  obtain ⟨liveN, liveU⟩ := ret'
  obtain ⟨before, s0, reach0, step0, startB, _⟩ := inputs.paused.birth
  have toStart : Reaches c env (Machine.start c) start :=
    Reaches.append reach0 (.step _ _ _ (.strand s0) step0 (.refl _))
  have toAfter : StepsAlone c env.solo y (fun _ => True) start after :=
    StepsAlone.trans inputs.paused.alone (.step _ _ _ trivial inputs.launch (.refl _))
  obtain ⟨reachB, _, _, _, _, _, _, step, rest⟩ := inputs.ready.wait.launch
  have reachM : Reaches c env (Machine.start c) m :=
    Reaches.append reachB (.step _ _ _ (.strand _) step rest)
  have liveM : (m.obj? o).all Obj.live = true :=
    ObjectPlaces.liveBack roots reachM (.refl m)
      (.step m next next (.strand y) inputs.step (.refl next)) liveN
  have unchanged : PlaceAgrees m.store next.store p :=
    inputs.reduced.unchanged p (fun z _ name => by rw [hp]; exact fun h => by cases h)
      (fun cl hcl => JoinFrozen.apart_of hp (JoinFrozen.cellRoot inputs.available hcl).2)
  by_cases hchild : ∃ z ∈ ids, z <+: o.1
  · obtain ⟨z, hz, hzo⟩ := hchild
    exact PlaceFrame.chain (StorePut.agrees_symm unchanged)
      (JoinWords.wordChild roots absent fresh inputs toStart toAfter hz hzo hp liveM pre liveU hout)
  · have hnc : ∀ z ∈ ids, ¬ z <+: o.1 := fun z hz h => hchild ⟨z, hz, h⟩
    exact PlaceFrame.chain (StorePut.agrees_symm unchanged)
      (JoinWords.wordOlder roots inputs toStart toAfter hnc hp liveN pre liveU hout)

end Kernel

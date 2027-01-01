module

public import Whitefoot.MemberSteps
public import Whitefoot.OwnProofs.MemberRows
public import Whitefoot.OwnProofs.NamedStep
public import Whitefoot.Realizes

/-!
# A member's row as the step of the projected source

`RowsAlong.lean` compares a member's row, and a called function's, with the
source's row at the same point. The projected run executes the source's row with
its controls turned to its own points (`InOrder.row`). Here that comparison
becomes the step of `NamedStep.lean`: the two controls are one control under the
names `g` (`Beside`), and what is left to give is how the stack is read after it
(`Stacks`).
-/

@[expose] public section


namespace Kernel.NamedSteps

variable {P : Type} {g : Root → Root}

/-! ## One control under two namings -/

/-- The second control is the first under the names `g`, and where the second
goes on at `q` the first goes on at `to q`. -/
inductive Beside (g : Root → Root) (to : P → P) : Control P → Control P → Prop
  | goto (q : P) : Beside g to (.goto (to q)) (.goto q)
  | call (e : P) (args : List (String × Held)) (dests : List Place) (q : P) :
      Beside g to (.call e args dests (to q))
        (.call e (args.map fun x => (x.1, x.2.renamed g)) (dests.map (Place.renamed g)) q)
  | ret (vs : List Owned) : Beside g to (.ret vs) (.ret vs)
  | tail (e : P) (args : List (String × Held)) (rel : List (Place × (Owned → List ObjId))) :
      Beside g to (.tail e args rel)
        (.tail e (args.map fun x => (x.1, x.2.renamed g)) (rel.map fun x => (x.1.renamed g, x.2)))
  | start (e : P) (args : List (String × Held)) (dest : Option Place) (q : P)
      (walk : Option (Owned → List ObjId)) :
      Beside g to (.start e args dest (to q) walk)
        (.start e (args.map fun x => (x.1, x.2.renamed g)) (dest.map (Place.renamed g)) q walk)
  | join (q : P) : Beside g to (.join (to q)) (.join q)
  | joinOne (dest : Place) (q : P) : Beside g to (.joinOne dest (to q)) (.joinOne (dest.renamed g) q)
  | create (kind : ObjKind) (walk : Owned → List ObjId) (v : Owned) (dest : Place) (q : P) :
      Beside g to (.create kind walk v dest (to q)) (.create kind walk v (dest.renamed g) q)
  | share (o : ObjId) (dest : Place) (q : P) : Beside g to (.share o dest (to q)) (.share o (dest.renamed g) q)
  | scopeExit (ends : List String) (rel : List (Place × (Owned → List ObjId))) (q : P) :
      Beside g to (.scopeExit ends rel (to q)) (.scopeExit ends (rel.map fun x => (x.1.renamed g, x.2)) q)
  | atomicBegin (o : ObjId) {header header' : Atomic} (q : P) (same : header' = namedHeader g header'.test header) :
      Beside g to (.atomicBegin o header (to q)) (.atomicBegin o header' q)
  | atomicEnd (q : P) : Beside g to (.atomicEnd (to q)) (.atomicEnd q)
  | host (fn : HostFn) (vs : List Owned) (waits : Bool) (dest : Place) (writes : List Place) (q : P) :
      Beside g to (.host fn vs waits dest writes (to q))
        (.host fn vs waits (dest.renamed g) (writes.map (Place.renamed g)) q)
  | endExecution (fn : HostFn) (vs : List Owned) (status : Held) (dest dest' : Option Place) :
      Beside g to (.endExecution fn vs status dest) (.endExecution fn vs status dest')

/-- A called function's control, in the function's own activation. What ends
the execution names no place. -/
theorem beside_plain {c c' : Control P} (along : RowsAlong.ControlAlong g c c')
    (status : ∀ fn vs v dest, c = .endExecution fn vs v dest → v.renamed g = v) : Beside g id c c' := by
  cases along with
  | goto q => exact .goto q
  | call e args dests q => exact .call e args dests q
  | ret vs => exact .ret vs
  | tail e args rel => exact .tail e args rel
  | start e args dest q walk => exact .start e args dest q walk
  | join q => exact .join q
  | joinOne dest q => exact .joinOne dest q
  | create kind walk v dest q => exact .create kind walk v dest q
  | share o dest q => exact .share o dest q
  | scopeExit ends rel q => exact .scopeExit ends rel q
  | @atomicBegin o header header' q head =>
    refine .atomicBegin o q ?_
    obtain ⟨only, words, test, beside⟩ := header
    obtain ⟨only', words', test', beside'⟩ := header'
    obtain ⟨b, r, w, _⟩ := head
    change beside' = beside at b
    change only' = only at r
    change words' = words.map (Place.renamed g) at w
    subst b r w
    rfl
  | atomicEnd q => exact .atomicEnd q
  | host fn vs waits dest writes q => exact .host fn vs waits dest writes q
  | endExecution fn vs v dest =>
    rw [status fn vs v dest rfl]
    exact .endExecution fn vs v dest _

section Member

variable (w : MemberAt) (own : ActId)

/-- The controls a statement of a member can end with. A member leaves by the
end of its region alone, and no member ends the execution [PAR-1, PAR-2]. -/
def staysInside : Control P → Bool
  | .ret _ | .tail .. | .endExecution .. => false
  | _ => true

private theorem args_named {g f : Root → Root} (names : w.Reads own g f) (args : List (String × Held)) :
    (w.args own args).map (fun x => (x.1, x.2.renamed g)) = RowsAlong.argsRenamed f args := by
  unfold MemberAt.args RowsAlong.argsRenamed
  rw [List.map_map]
  exact List.map_congr_left fun x _ => congrArg (Prod.mk x.1) (w.held_renamed own names.place x.2)

private theorem places_named {g f : Root → Root} (names : w.Reads own g f) (ps : List Place) :
    (ps.map (w.place own)).map (Place.renamed g) = ps.map (Place.renamed f) := by
  rw [List.map_map]
  exact List.map_congr_left fun p _ => names.place p

private theorem dest_named {g f : Root → Root} (names : w.Reads own g f) (dest : Option Place) :
    (dest.map (w.place own)).map (Place.renamed g) = dest.map (Place.renamed f) := by
  cases dest with
  | none => rfl
  | some p => exact congrArg some (names.place p)

private theorem left_none {ends : List String} (inner : ∀ x ∈ ends, w.isOuter x = false) (p : Place) :
    w.leftToStarter own ends p = false := by
  unfold MemberAt.leftToStarter
  split
  · rename_i a x _
    cases here : ends.contains x with
    | false => rw [Bool.and_false]
    | true => rw [inner x (List.contains_iff_mem.mp here), Bool.and_false, Bool.false_and]
  · rfl

private theorem releases_named {g f : Root → Root} (names : w.Reads own g f) {ends : List String}
    (inner : ∀ x ∈ ends, w.isOuter x = false) (rel : List (Place × (Owned → List ObjId))) :
    (w.releases own ends rel).map (fun x => (x.1.renamed g, x.2)) = RowsAlong.releasesRenamed f rel := by
  unfold MemberAt.releases RowsAlong.releasesRenamed
  rw [List.filter_eq_self.mpr fun x _ => by rw [left_none w own inner]; rfl, List.map_map]
  exact List.map_congr_left fun x _ => congrArg (·, x.2) (names.place x.1)

/-- A member's control. A scope that ends within the member was opened there,
so the member ends every binding the source's row ends. -/
theorem beside_member {g f : Root → Root} (names : w.Reads own g f) {c c' : Control SourcePt}
    (along : RowsAlong.ControlAlong f c c') (stays : staysInside c = true)
    (inner : ∀ ends rel q, c = .scopeExit ends rel q → ∀ x ∈ ends, w.isOuter x = false) :
    Beside g w.next (w.control own c) c' := by
  cases along with
  | goto q => exact .goto q
  | call e args dests q =>
    rw [← args_named w own names, ← places_named w own names]
    exact .call e _ _ q
  | ret vs => cases stays
  | tail e args rel => cases stays
  | start e args dest q walk =>
    rw [← args_named w own names, ← dest_named w own names]
    exact .start e _ _ q walk
  | join q => exact .join q
  | joinOne dest q =>
    rw [← names.place]
    exact .joinOne _ q
  | create kind walk v dest q =>
    rw [← names.place]
    exact .create kind walk v _ q
  | share o dest q =>
    rw [← names.place]
    exact .share o _ q
  | scopeExit ends rel q =>
    have local_ := inner ends rel q rfl
    have whole : (ends.filter fun x => !w.isOuter x) = ends :=
      List.filter_eq_self.mpr fun x mem => by rw [local_ x mem]; rfl
    rw [← releases_named w own names local_]
    show Beside g w.next (.scopeExit (ends.filter fun x => !w.isOuter x) (w.releases own ends rel) (w.next q)) _
    rw [whole]
    exact .scopeExit ends _ q
  | @atomicBegin o header header' q head =>
    refine .atomicBegin o q ?_
    have words := head.words
    rw [← places_named w own names] at words
    obtain ⟨only, ws, test, beside⟩ := header
    obtain ⟨only', ws', test', beside'⟩ := header'
    have b := head.beside
    have r := head.readOnly
    change beside' = beside at b
    change only' = only at r
    change ws' = (ws.map (w.place own)).map (Place.renamed g) at words
    subst b r words
    rfl
  | atomicEnd q => exact .atomicEnd q
  | host fn vs waits dest writes q =>
    rw [← names.place, ← places_named w own names]
    exact .host fn vs waits _ _ q
  | endExecution => cases stays

end Member

/-! ## The stack after the control -/

/-- How `k` reads the stack after a control that goes on at `to q` where the
source's goes on at `q`, or that waits where it is. The last two are of a frame that runs a function's own
code, which a return or a transfer leaves. -/
structure Stacks (g : Root → Root) (to : P → P) (p : P → InOrder.Point P)
    (k : List (Frame P) → List (Frame (InOrder.Point P)))
    (counts : StrandId → Counts) (a : Frame P) (as : List (Frame P)) (b : Frame (InOrder.Point P))
    (bs : List (Frame (InOrder.Point P))) (ctl : Control P) : Prop where
  children : b.children = a.children
  point : ∀ q ∈ ctl.continuations, p (to q) = .own q
  waits : ∀ ch, k ({ a with children := ch } :: as) = { b with children := ch } :: bs
  here : ∀ q ∈ ctl.continuations, ∀ ch, k ({ a with point := to q, children := ch } :: as) =
    { b with point := .own q, children := ch } :: bs
  calls : ∀ q ∈ ctl.continuations, ∀ e dests,
    k ({ point := e, act := (a.origin, (counts a.origin).acts), dests, origin := a.origin } ::
        { a with point := to q } :: as) =
      { point := .own e, act := (a.origin, (counts a.origin).acts), dests := dests.map (Place.renamed g),
        origin := a.origin } :: { b with point := .own q } :: bs
  first : ∀ e child, k [contextFrame e child] = [contextFrame (.own e) child]
  leaves : staysInside ctl = false → b.act = a.act ∧ b.dests = a.dests.map (Place.renamed g) ∧ k as = bs ∧
    Fixed g a.act
  again : staysInside ctl = false → ∀ e,
    k ({ point := e, act := (a.origin, (counts a.origin).acts), dests := a.dests, origin := a.origin } :: as) =
      { point := .own e, act := (a.origin, (counts a.origin).acts), dests := b.dests, origin := a.origin } :: bs

/-- The two controls lead on alike: the step theorem's condition. -/
theorem Beside.onward {to : P → P} {p : P → InOrder.Point P} {k : List (Frame P) → List (Frame (InOrder.Point P))}
    {test : List Held → Test} {env env' : Env} {counts : StrandId → Counts} {a : Frame P} {as : List (Frame P)}
    {b : Frame (InOrder.Point P)} {bs : List (Frame (InOrder.Point P))} {ctl ctl' : Control P} {pt : P}
    (beside : Beside g to ctl ctl') (S : Stacks g to p k counts a as b bs ctl')
    (empty : ∀ fs, (k fs).isEmpty = fs.isEmpty) (fix : Fixed g (a.origin, (counts a.origin).acts))
    (fresh : Fixed g (a.origin ++ [(counts a.origin).started], 0))
    (tested : ∀ o header q, ctl' = .atomicBegin o header q → test = header.test)
    (produced : ∀ o c, env'.inputs.hostOutcome o c = (env.inputs.hostOutcome o c).renamed g)
    (written : ∀ o c, env'.inputs.hostWrites o c = (env.inputs.hostWrites o c).map (Held.renamed g)) :
    Onward g p k test env env' counts a as b bs ctl (InOrder.control pt none ctl') := by
  obtain ⟨point, act, dests, children, origin⟩ := b
  have same := S.children
  change children = a.children at same
  subst same
  cases beside with
  | goto q => exact .goto (S.here q List.mem_cons_self a.children)
  | call e args ds q => exact .call fix (S.calls q List.mem_cons_self e ds)
  | ret vs =>
    obtain ⟨acts, sent, below, fixed⟩ := S.leaves rfl
    cases as with
    | nil =>
      have none_ : bs = [] := by
        rw [← below]
        exact List.isEmpty_iff.mp (empty [])
      exact .lastRet rfl none_ acts fixed rfl
    | cons c cs =>
      cases bs with
      | nil =>
        have no := empty (c :: cs)
        rw [below] at no
        cases no
      | cons d ds => exact .ret rfl rfl acts fixed rfl sent below
  | tail e args rel =>
    obtain ⟨acts, _, _, _⟩ := S.leaves rfl
    exact .tail acts rfl fix (S.again rfl e)
  | start e args dest q walk => exact .start fresh (S.first e _) (S.here q List.mem_cons_self _)
  | join q =>
    have goes := S.point q List.mem_cons_self
    have on : Onward g p k test env env' counts a as ⟨point, act, dests, a.children, origin⟩ bs (.join (to q))
        (.join (p (to q))) := .join rfl (S.waits [])
    rw [goes] at on
    exact on
  | joinOne dest q =>
    have goes := S.point q List.mem_cons_self
    have on : Onward g p k test env env' counts a as ⟨point, act, dests, a.children, origin⟩ bs
        (.joinOne dest (to q)) (.joinOne (dest.renamed g) (p (to q))) :=
      .joinOne rfl fun i => S.waits _
    rw [goes] at on
    exact on
  | create kind walk v dest q => exact .create (S.here q List.mem_cons_self a.children)
  | share o dest q => exact .share (S.here q List.mem_cons_self a.children)
  | scopeExit ends rel q => exact .scopeExit (S.here q List.mem_cons_self a.children)
  | @atomicBegin o header header' q head =>
    have goes := S.point q List.mem_cons_self
    have on : Onward g p k test env env' counts a as ⟨point, act, dests, a.children, origin⟩ bs
        (.atomicBegin o header (to q)) (.atomicBegin o (namedHeader g test header) (p (to q))) := .atomicBegin
    rw [goes, tested o header' q rfl, ← head] at on
    exact on
  | atomicEnd q => exact .atomicEnd (S.here q List.mem_cons_self a.children)
  | host fn vs waits dest writes q =>
    have here := S.here q List.mem_cons_self a.children
    cases waits with
    | false => exact .host produced written here
    | true =>
      have goes := S.point q List.mem_cons_self
      have on : Onward g p k test env env' counts a as ⟨point, act, dests, a.children, origin⟩ bs
          (.host fn vs true dest writes (to q))
          (.host fn vs true (dest.renamed g) (writes.map (Place.renamed g)) (p (to q))) :=
        .hostWaits (by rw [goes]; exact here)
      rw [goes] at on
      exact on
  | endExecution fn vs status dest dest' => exact .endExecution

/-! ## The row -/

/-- The row the projected run executes from the renamed store, where the source's
row follows the machine's: the same accesses, and the source's control turned to
the projected points. -/
theorem Reading.mappedRow {Q : Type} {k : List (Frame P) → List (Frame Q)} {f : Strand P → Strand Q}
    {m : Machine P} {n : Machine Q} (h : Reading g f m n) (R : Names g) (F : StrandMap g k f) {ok : Held → Prop}
    (owned : ∀ v, ok (.owned v)) {D : String → Control P → Prop} {C : Control P → Control P → Prop} {st : Strand P}
    (straight : st.redirect = []) (held : ∀ r v, m.store.root? r = some v → ok v) {row row' : Row P}
    (along : RowAlong g ok D C row row') {t : Store} {es : List RowEvent} {ctl : Control P} {pt : P}
    (ran : execRow st.reach row m.store [] = .ok t es ctl) :
    ∃ ctl', C ctl ctl' ∧ execRow st.reach (InOrder.row (InOrder.control pt none) row') n.store [] =
      .ok (t.renamed g) (es.map (RowEvent.renamed g)) (InOrder.control pt none ctl') := by
  obtain ⟨ctl', same, ends, _⟩ := h.row R F owned straight held along ran
  rw [F.reach] at same
  refine ⟨ctl', ends, ?_⟩
  rw [InOrder.exec, same]
  rfl

#print axioms beside_plain
#print axioms beside_member
#print axioms Beside.onward
#print axioms Reading.mappedRow

end Kernel.NamedSteps

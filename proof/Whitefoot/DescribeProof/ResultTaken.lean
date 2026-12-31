module

public import Whitefoot.DescribeProof.BodyDelivery
public import Whitefoot.DescribeProof.CallerBack
public import Whitefoot.DescribeProof.ReturnFinish

/-!
# Taking what a body returned (part L8, #2187)

The acts after a call first put the result where the statement has it, then
end the scopes the edge leaves. The forms of a statement differ in the first
part alone. Once it is done, the caller's store and trace at the return
(`CallerBack`) give what the scope ends need (`CallerBack.closes`).
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof StrandLocal _root_.Kernel.DescribeProof.Formed

/-- The acts a call's continuation leaves to the walk are the last of its scope
ends: all of them, or none. -/
theorem walkLeaves_split {σ : StateSetting} {e : SymEdge σ} {first gone : List (Act σ)}
    (none_ : ∀ x ∈ first, ∀ root, x ≠ .leave root) (all : AllLeave gone) :
    ∃ taken late, walkLeaves e (first ++ gone) = (late, first ++ taken) ∧ taken ++ late = gone := by
  let p : Act σ → Bool := fun
    | .leave _ => !e.passed.isEmpty
    | _ => false
  have before : ∀ x ∈ first, p x = false := by
    intro x mem
    have ne := none_ x mem
    cases x with
    | leave root => exact absurd rfl (ne root)
    | _ => rfl
  have after : ∀ x ∈ gone, p x = !e.passed.isEmpty := by
    intro x mem
    obtain ⟨_, rfl⟩ := all x mem
    rfl
  have empty : first.filter p = [] := List.filter_eq_nil_iff.mpr fun x hx => by simp [before x hx]
  have full : first.filter (fun x => !p x) = first := List.filter_eq_self.mpr fun x hx => by simp [before x hx]
  have split : walkLeaves e (first ++ gone) = (gone.filter p, first ++ gone.filter fun x => !p x) := by
    change (first ++ gone).partition p = _
    rw [List.partition_eq_filter_filter]
    simp only [List.filter_append, Function.comp_def, empty, full, List.nil_append]
  rw [split]
  cases passes : e.passed.isEmpty with
  | true =>
    have no : gone.filter p = [] := List.filter_eq_nil_iff.mpr fun y hy => by simp [after y hy, passes]
    have rest : gone.filter (fun y => !p y) = gone := List.filter_eq_self.mpr fun y hy => by simp [after y hy, passes]
    exact ⟨gone, [], by rw [no, rest], List.append_nil _⟩
  | false =>
    have no : gone.filter p = gone := List.filter_eq_self.mpr fun y hy => by simp [after y hy, passes]
    have rest : gone.filter (fun y => !p y) = [] := List.filter_eq_nil_iff.mpr fun y hy => by simp [after y hy, passes]
    exact ⟨[], gone, by rw [no, rest], rfl⟩

variable {R : Reader} {src : SourceProgram} {m atEnd : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f g k : Frame SourcePt} {holding : List ObjId} {start : History} {S : State (R.setting src)}
  {a : ArrivalAt (R.setting src)} {empty dests : List Place} {rs : List Owned}

/-- The end of the callee and the writes of the results bind no reference. A
reference of the caller valid after them was bound, and valid, when the callee
began. -/
theorem CallerBack.last_before (back : CallerBack R src m atEnd s f g k holding start S a empty dests rs) {y : String}
    {i : Nat} {ts : List Place} {base : RefSupport} (last : lastBind m.trace (.binding g.act y) = some (i, ts, base))
    (valid : refValid m.trace (.binding g.act y) = true) :
    lastBind start (.binding g.act y) = some (i, ts, base) ∧ refValid start (.binding g.act y) = true := by
  obtain ⟨M, o, o', trace⟩ := back.trace
  have there : lastBind atEnd.trace (.binding g.act y) = some (i, ts, base) := by
    rw [trace] at last
    rcases FrameSteps.bound_or_old _ _ last with new | old
    · obtain ⟨x, _, eq⟩ := List.mem_map.mp new
      cases eq
    · rcases FrameSteps.bound_or_old _ _ old with new | old
      · obtain ⟨_, eq, _⟩ := OwedRetire.activationEnd_own new
        cases eq
      · exact old
  have more : ∃ new : List Event, m.trace = atEnd.trace ++ new.toArray := by
    refine ⟨(activationEnd M k.act).map (fun x => ⟨s, x, o, false⟩) ++
      ((dests.zip (rs.map Held.owned)).map fun x => .access { kind := .write, place := x.1 }).map
        (fun x => ⟨s, x, o', false⟩), ?_⟩
    rw [trace]
    apply Array.ext'
    simp [Creation.appendEvents]
  obtain ⟨new, more⟩ := more
  rw [more] at last valid
  obtain ⟨_, valid⟩ := caller_binding_before (OtherSteps.last_below there) last valid
  obtain ⟨old, begun⟩ := back.begun
  have first := (back.quiet y).symm.trans there
  rw [begun] at there valid
  exact caller_binding_before (OtherSteps.last_below first) there valid

/-- What no valid reference selected when the callee began, no reference of the
caller selects after its return. -/
theorem CallerBack.unselected (back : CallerBack R src m atEnd s f g k holding start S a empty dests rs) {x : Root}
    (away : Unselected start x) : OwnUnselected m.trace f.readAct x := by
  rw [back.own]
  intro y i ts base last valid q sel
  obtain ⟨last, valid⟩ := back.last_before last valid
  exact away _ i ts base last valid q sel

/-- After the acts `first` have put the result where the machine has it, at the
arrival `b`, the scope ends of the continuation give what the walk starts from.
`Z` are the roots at which the two stores agree: all the caller can read, but
for a slot the result waits in. -/
theorem CallerBack.closes (back : CallerBack R src m atEnd s f g k holding start S a empty dests rs)
    (reads : ReadsTrace (R.setting src) (R.history src)) (laws : StateLaws (R.setting src))
    {first taken late : List (Act (R.setting src))} {b : ArrivalAt (R.setting src)} {inputs mid : SValuation → Prop}
    (acted : ActsTaken (R.setting src) S first a b inputs mid)
    (wf : (S.applyAll first).WellFormed = true) (named : FormalsNamed (S.applyAll first)) (place : b.place = a.place)
    (roots : ∀ r ∈ (S.applyAll first).roots,
      (∃ r' ∈ S.roots, r'.1 = r.1) ∨ a.place r.1 = some (Place.binding g.act r.1))
    {Z : Root → Prop} (same : SameOn Z b.store m.store) (constants : ∀ c, Z (.constant c))
    (inside : ∀ r ∈ (S.applyAll first).roots, ∀ p, a.place r.1 = some p → Z p.root)
    (within : ∀ x h, m.store.get? (Place.binding g.act x) = some h → refValid m.trace (.binding g.act x) = true →
      ∀ q ∈ h.places, Z q.root)
    (valid : ∀ r ∈ (S.applyAll first).roots, (R.setting src).refValid b.history (.binding g.act r.1) =
      refValid m.trace (.binding g.act r.1))
    (each : ∀ act ∈ taken ++ late, ∃ x pos, act = .leave (binderName x pos) ∧
      Unselected start (.binding g.act (binderName x pos)))
    (follow : ∀ v, mid v → CoversUnder (R.setting src) (S.applyAll first) b v →
      versionsFollow (R.setting src) (S.applyAll first) v b = true)
    (slots : ∀ out, ActsTaken (R.setting src) S (first ++ taken) a b inputs out → ∀ v, out v →
      slotsAgree (R.setting src) (S.applyAll (first ++ taken)).readMeasures v (R.reading src m prior s f) f.readAct
        (hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src) (Code.rowAt (R.code src) f.point f.act)
          f.point f.readAct) = true) :
    ∃ out, ActsTaken (R.setting src) S (first ++ taken) a b inputs out ∧
      Arrivals.TakenResult R src m prior s f (S.applyAll (first ++ taken)).readMeasures late b out := by
  have whole : ∀ r ∈ (S.applyAll first).roots, ∀ p, b.place r.1 = some p → ∀ h, m.store.get? p = some h →
      h.targets.isNone = false → p = .binding f.readAct r.1 := by
    intro r mem p loc h there refers
    rw [place] at loc
    rw [back.own]
    rcases roots r mem with ⟨r', old, name⟩ | own
    · rw [← name] at loc ⊢
      exact back.wholeNow r' old p loc h there refers
    · exact (Option.some.inj (own.symm.trans loc)).symm
  have valid' : ∀ r ∈ (S.applyAll first).roots, (R.setting src).refValid b.history (.binding f.readAct r.1) =
      refValid m.trace (.binding f.readAct r.1) := by
    rw [back.own]
    exact valid
  have inside' : ∀ r ∈ (S.applyAll first).roots, ∀ p, b.place r.1 = some p → Z p.root := by
    rw [place]
    exact inside
  obtain ⟨refs, holds⟩ := Arrivals.same_holds back.logged same valid' inside' whole (by rw [back.own]; exact within)
  have leave : ∀ {xs : List (Act (R.setting src))}, (∀ x ∈ xs, x ∈ taken ++ late) → AllLeave xs := by
    intro xs sub x mem
    obtain ⟨_, _, eq, _⟩ := each x (sub x mem)
    exact ⟨_, eq⟩
  obtain ⟨out, took, landed⟩ := Arrivals.finish (prior := prior) (S := S.applyAll first) (b := b) (taken := taken) (late := late)
    reads laws wf named valid' refs holds same constants
    (fun r mem => inside' r (Formed.leaves_roots (leave fun _ h => List.mem_append_left _ h) r
      (Formed.leaves_roots (leave fun _ h => List.mem_append_right _ h) r mem)))
    (fun x mem => by
      obtain ⟨y, pos, eq, away⟩ := each x mem
      refine ⟨y, pos, eq, ?_, back.unselected (by rw [back.own]; exact away)⟩
      rw [place, back.own]
      exact back.named _ (binder_own y pos))
    follow (fun out took => by
      rw [← State.applyAll_append]
      exact slots out (acted.append took))
  rw [← State.applyAll_append] at landed
  exact ⟨out, acted.append took, landed⟩

/-- A named constant is readable by every strand and is no binding. -/
theorem kept_constant {callee : ActId} (c : String) : KeptRoot s holding callee (.constant c) :=
  ⟨trivial, fun _ eq => nomatch eq⟩

/-- A binding of the caller is no binding of its callee. -/
theorem CallerBack.kept_own (back : CallerBack R src m atEnd s f g k holding start S a empty dests rs) (x : String) :
    KeptRoot s holding k.act (.binding g.act x) :=
  ⟨back.mine, fun _ eq => Nat.ne_of_lt back.higher (congrArg Prod.snd (Root.binding.inj eq).1)⟩

/-- A result bound to one name: the declaration writes it where the return
does, and no slot is listed after it. -/
theorem CallerBack.binds {st : State (R.setting src)} {info : CallInfo (R.setting src)} {x root ver : String}
    (back : CallerBack R src m atEnd s f g k holding start (callContinuation (R.setting src) st info) a empty
      [Place.binding g.act root] rs)
    (reads : ReadsTrace (R.setting src) (R.history src)) (laws : StateLaws (R.setting src))
    (wf : st.WellFormed = true) (formed : info.formedIn st = true)
    (decl : (Act.declare x root info.result ver : Act (R.setting src)).formedIn
      (callContinuation (R.setting src) st info) = true)
    (named : FormalsNamed (callContinuation (R.setting src) st info)) (own : referentBinding root = none)
    {a1 : ArrivalAt (R.setting src)} {args : SValuation → Prop} {result : RootEntry (R.setting src).toRelSetting}
    (typed : ResultEntry (R.setting src) info result) (held : result.held = .owned (packResults rs))
    {taken late : List (Act (R.setting src))}
    (each : ∀ act ∈ taken ++ late, ∃ y pos, act = .leave (binderName y pos) ∧
      Unselected start (.binding g.act (binderName y pos)))
    (follow : ∀ v, FromCall st info a1 a result.held args v →
      CoversUnder (R.setting src) (callContinuation (R.setting src) st info) a v →
        versionsFollow (R.setting src) (callContinuation (R.setting src) st info) v a = true)
    (slots : hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) f.point f.act) f.point f.readAct = []) :
    let S := callContinuation (R.setting src) st info
    let first : List (Act (R.setting src)) := [.declare x root info.result ver]
    ∃ b out, ActsTaken (R.setting src) S (first ++ taken) a b (FromCall st info a1 a result.held args) out ∧
      a.sameBut b ∧ Arrivals.TakenResult R src m prior s f (S.applyAll (first ++ taken)).readMeasures late b out := by
  intro S first
  obtain ⟨M, o, o', trace⟩ := back.trace
  obtain ⟨alike, acted, same⟩ := body_declaration (args := args) (a1 := a1) reads laws wf formed decl typed held
    (back.named root own) back.history back.mine back.higher back.sub back.kept back.size back.puts trace back.loggedEnd
    (fun r mem p loc => ⟨back.placed r mem p loc, back.whole r mem p loc⟩) back.withinEnd
  have w := Extend.wellFormed_iff.1 (Extend.callContinuation_wf laws (Extend.wellFormed_iff.1 wf) formed).2.wellFormed
  have after := (Extend.perform_addsWF laws w _ decl).2.wellFormed
  obtain ⟨_, _, _, roots, _⟩ := declare_state decl
  have old : ∀ r ∈ (S.applyAll first).roots, (∃ r' ∈ S.roots, r'.1 = r.1) ∨
      a.place r.1 = some (Place.binding g.act r.1) := by
    intro r mem
    rw [show (S.applyAll first).roots = _ from roots] at mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact .inr (back.named root own)
    · exact .inl ⟨r, (List.mem_filter.1 mem).1, rfl⟩
  obtain ⟨out, took, landed⟩ := back.closes (prior := prior) (first := first) (taken := taken) (late := late) reads laws acted
    after (FormalsNamed.acts laws w (acts := first) (by
      show (_ && _) = true
      rw [decl]
      rfl) named) alike.2.1 old same kept_constant (fun r mem p loc => by
      rcases old r mem with ⟨r', mem', name⟩ | own_
      · exact back.placed r' mem' p (by rw [name]; exact loc)
      · obtain rfl := Option.some.inj (own_.symm.trans loc)
        exact back.kept_own _) back.within (fun r _ => (reads _ _).1) each (fun u from_ cover => by
      obtain ⟨v, batch, hv, cov, fresh, done, keeps, _⟩ := from_
      exact FollowsProof.follows_declare laws w.wellFormed (coversUnder_supply batch fresh cov) decl done keeps cover
        (FollowsProof.versionsFollow_val (evalAll_supply v _ batch fresh) (follow v hv cov))) (fun _ _ v _ => by
      rw [slots]
      rfl)
  exact ⟨_, out, took, alike, landed⟩

end Kernel.DescribeProof

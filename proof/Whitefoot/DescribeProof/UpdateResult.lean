module

public import Whitefoot.DescribeProof.ReturnApart
public import Whitefoot.DescribeProof.ResultTaken
public import Whitefoot.DescribeProof.WriteBackTaken

/-!
# An update that takes a body's result (part L8, #2187)

An in-place update writes the result at the place the row located before the
call. The act after the call names it by a path, and `WritesBackAt` says that
the two are one place. The machine left that place empty while the callee ran,
and the arrival kept its old value there, so the two are compared at every
other place and agree once both have written.
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof StrandLocal _root_.Kernel.DescribeProof.Formed

/-- The write of an update's result takes the value the call names its result
by, at a path of a binding or through a reference. -/
theorem update_put {σ : StateSetting} {rd : ActReads σ} {fuel : Nat} {dc : DeclaredCall σ} {param : String}
    {place : Tree} {nm : String → String} {result site ver : String} {acts : List (Act σ)} {info : CallInfo σ}
    {put : Act σ} (h : updateActs rd fuel dc param place nm result site ver = some (acts, info, put)) :
    (∃ root path, put = .write root path (.value result) ver) ∨
      ∃ ref path, put = .through ref path (.value result) ver := by
  unfold updateActs at h
  dsimp only at h
  obtain ⟨⟨as, q⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  split at h
  all_goals
    obtain ⟨⟨take, put'⟩, made, h⟩ := Option.bind_eq_some_iff.1 h
    cases made
  all_goals
    obtain ⟨⟨acts', info'⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    first
      | exact .inl ⟨_, _, rfl⟩
      | exact .inr ⟨_, _, rfl⟩

/-- Emptying a place leaves a reference that stands in another. -/
theorem emptied_other {u : Store} {p : Place} {r : Root} {x : Held} (there : u.root? r = some x)
    (refers : x.targets.isNone = false) (ne : (⟨r, []⟩ : Place) ≠ p) {empty : List Place}
    (some_ : empty = [] ∨ empty = [p]) : (u.emptied empty).root? r = some x := by
  rcases some_ with rfl | rfl
  · exact there
  change ((u.put p none).getD u).root? r = some x
  rw [put_eq]
  cases left : FormsProof.leftAt (u.root? p.root) p.path none with
  | none => exact there
  | some z =>
    change (u.setRoot p.root z).root? r = some x
    by_cases eq : r = p.root
    · exfalso
      obtain ⟨root, path⟩ := p
      dsimp only at eq left
      rw [← eq, there] at left
      cases path with
      | nil => exact ne (by rw [eq])
      | cons i path =>
        cases x with
        | owned _ => cases refers
        | ref | range => cases left
    · rw [Store.root?_setRoot_other _ _ eq]
      exact there

variable {R : Reader} {src : SourceProgram} {m atEnd : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f g k : Frame SourcePt} {holding : List ObjId} {start : History} {S : State (R.setting src)}
  {a : ArrivalAt (R.setting src)} {empty dests : List Place} {rs : List Owned}

/-- The write of the result ends a reference of the state where the machine's
return ends it. The target itself is written, and every other place the caller
keeps a reference in is one the machine still had when the callee ended. -/
theorem CallerBack.put_history {q : Place}
    (back : CallerBack R src m atEnd s f g k holding start S a empty [q] rs)
    (reads : ReadsTrace (R.setting src) (R.history src)) (some_ : empty = [] ∨ empty = [q])
    (write : Arrivals.JoinWrite (KeptRoot s holding k.act) atEnd.trace m.trace q)
    {b : ArrivalAt (R.setting src)} (after : b.history = R.history src m.trace) (v : Owned) :
    historyAfter S a b q (some (.owned v)) (.write q) = true := by
  rw [historyAfter, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨?_, .inr rfl⟩
  simp only [validAfter, List.all_eq_true, Option.all_eq_true, Bool.or_eq_true, beq_iff_eq]
  intro x mem p at_
  by_cases eq : p = q
  · exact .inl eq
  right
  intro held there
  cases refers : held.targets.isNone with
  | true => exact .inl rfl
  | false =>
    right
    obtain ⟨whole, root⟩ := OwnWriteHistory.holds_whole there refers
    have kept : atEnd.store.root? p.root = some held :=
      (back.kept.root p.root (back.placed x mem p at_)).symm.trans
        (emptied_other root refers (fun e => eq (whole.trans e)) some_)
    have get : atEnd.store.get? p = some held := by
      rw [whole]
      exact kept
    obtain rfl := back.whole x mem p at_ (.inr ⟨held, get, refers⟩)
    rw [back.history, after, (reads atEnd.trace _).1, (reads m.trace _).1]
    refine write.valid (back.placed x mem _ at_) (fun _ => ?_) (back.withinEnd x.1 held get)
    cases targets : held.targets with
    | none =>
      rw [targets] at refers
      cases refers
    | some ts =>
      obtain ⟨i, _, last, _⟩ := back.loggedEnd _ held ts kept targets
      exact ⟨i, last⟩

/-- The act uses the destination saved by the call. Its typing and
resolution come from the corresponding body or host write-back judgment. -/
theorem update_taken {σ : StateSetting} {st : State σ} {info : CallInfo σ}
    {a1 a b : ArrivalAt σ} {args : SValuation → Prop} {result : RootEntry σ.toRelSetting}
    {put : Act σ} {ver : String} {q : Place}
    (laws : StateLaws σ) (wf : st.WellFormed = true) (formed : info.formedIn st = true)
    (shape : (∃ root path, put = .write root path (.value info.result) ver) ∨
      ∃ ref path, put = .through ref path (.value info.result) ver)
    (ok : put.formedIn (callContinuation σ st info) = true)
    (known : put.WritesTyped (callContinuation σ st info))
    (named : FormalsNamed (callContinuation σ st info))
    (typed : ResultEntry σ info result) (wrote : a.store.put q (some result.held) = some b.store)
    (same : a.sameBut b) (unmarked : b.saved = none)
    (history : historyAfter (callContinuation σ st info) a b q (some result.held) (.write q) = true)
    (writes : ∀ v, FromCall st info a1 a result.held args v →
      CoversUnder σ (callContinuation σ st info) a v →
        WritesBackAt (callContinuation σ st info) a v q put ∧
        WriteBackApart (callContinuation σ st info) v a put) :
    let S := callContinuation σ st info
    ActsTaken σ S [put] a b (FromCall st info a1 a result.held args)
      (FromAct S put a b (FromCall st info a1 a result.held args)) := by
    intro S
    rcases shape with ⟨root, path, rfl⟩ | ⟨ref, path, rfl⟩
    · refine WriteBack.direct laws wf formed typed wrote same unmarked ok known history fun v hv cov => ?_
      obtain ⟨⟨plain, goes⟩, apart⟩ := writes v hv cov
      exact ⟨named.own plain, goes, apart⟩
    · refine WriteBack.through laws wf formed typed wrote same unmarked ok known history fun v hv cov => ?_
      obtain ⟨⟨valid, temp, leads⟩, apart⟩ := writes v hv cov
      exact ⟨apart, valid, temp, leads⟩

/-- A result written back at the target of an update. -/
theorem CallerBack.updates {st : State (R.setting src)} {info : CallInfo (R.setting src)} {q : Place}
    {original : Store}
    (back : CallerBack R src m atEnd s f g k holding start (callContinuation (R.setting src) st info) a
      ([q].filter fun d => (original.get? d).isNone) [q] rs)
    (reads : ReadsTrace (R.setting src) (R.history src)) (laws : StateLaws (R.setting src))
    (wf : st.WellFormed = true) (formed : info.formedIn st = true)
    {put : Act (R.setting src)} {ver : String}
    (shape : (∃ root path, put = .write root path (.value info.result) ver) ∨
      ∃ ref path, put = .through ref path (.value info.result) ver)
    (ok : put.formedIn (callContinuation (R.setting src) st info) = true)
    (known : put.WritesTyped (callContinuation (R.setting src) st info))
    (named : FormalsNamed (callContinuation (R.setting src) st info))
    {a1 : ArrivalAt (R.setting src)} {args : SValuation → Prop} {result : RootEntry (R.setting src).toRelSetting}
    (typed : ResultEntry (R.setting src) info result) (held : result.held = .owned (packResults rs))
    (writes : ∀ v, FromCall st info a1 a result.held args v →
      CoversUnder (R.setting src) (callContinuation (R.setting src) st info) a v →
        WritesBackAt (callContinuation (R.setting src) st info) a v q put ∧
          WriteBackApart (callContinuation (R.setting src) st info) v a put ∧
          FollowsProof.Beside (callContinuation (R.setting src) st info) a)
    {taken late : List (Act (R.setting src))}
    (each : ∀ act ∈ taken ++ late, ∃ y pos, act = .leave (binderName y pos) ∧
      Unselected start (.binding g.act (binderName y pos)))
    (follow : ∀ v, FromCall st info a1 a result.held args v →
      CoversUnder (R.setting src) (callContinuation (R.setting src) st info) a v →
        versionsFollow (R.setting src) (callContinuation (R.setting src) st info) v a = true)
    (slots : hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) f.point f.act) f.point f.readAct = []) :
    let S := callContinuation (R.setting src) st info
    ∃ b out, ActsTaken (R.setting src) S (put :: taken) a b (FromCall st info a1 a result.held args) out ∧
      a.sameBut b ∧ Arrivals.TakenResult R src m prior s f (S.applyAll (put :: taken)).readMeasures late b out := by
  intro S
  obtain ⟨M, o, o', trace⟩ := back.trace
  obtain ⟨u, wrote, agreed, write⟩ := WriteBack.update back.kept (back.saved q List.mem_cons_self) back.size back.puts trace
  have constant : q.root.isConstant = false := by
    have puts := back.puts
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (back.size (List.cons_ne_nil _ _))
    obtain ⟨_, no, _⟩ := puts
    cases root : q.root with
    | constant c => exact absurd root (no c)
    | _ => rfl
  let b : ArrivalAt (R.setting src) := { a with store := u, history := R.history src m.trace, saved := none }
  have same : a.sameBut b := ⟨rfl, rfl, rfl, OwnWriteTaken.kept_constants wrote constant⟩
  have history : historyAfter S a b q (some result.held) (.write q) = true := by
    rw [held]
    refine back.put_history reads ?_ write rfl _
    cases there : original.get? q <;> simp [there]
  have wrote : a.store.put q (some result.held) = some b.store := by
    rw [held]
    exact wrote
  have w := Extend.wellFormed_iff.1 (Extend.callContinuation_wf laws (Extend.wellFormed_iff.1 wf) formed).2.wellFormed
  have one : S.actsFormed [put] = true := by
    show (_ && _) = true
    rw [ok]
    rfl
  have rootless : rooting put = false := by
    rcases shape with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have acted := update_taken (a1 := a1) (args := args) (b := b) laws wf formed shape ok known named
    typed wrote same rfl history (fun v hv cov => ⟨(writes v hv cov).1, (writes v hv cov).2.1⟩)
  have roots := act_roots rootless S
  obtain ⟨out, took, landed⟩ := back.closes (prior := prior) (first := [put]) (taken := taken) (late := late) reads laws
    acted (RootTypes.perform_wf laws w ok).wellFormed (FormalsNamed.acts laws w one named) rfl
    (fun r mem => .inl (roots r mem)) agreed kept_constant (fun r mem p loc => by
      obtain ⟨r', old, name⟩ := roots r mem
      exact back.placed r' old p (by rw [name]; exact loc)) back.within (fun r _ => (reads _ _).1) each
    (fun u from_ cover => by
      obtain ⟨v, batch, hv, cov, fresh, done, keeps, _⟩ := from_
      have before := FollowsProof.versionsFollow_val (evalAll_supply v _ batch fresh) (follow v hv cov)
      have beside := (writes v hv cov).2.2
      have cov := coversUnder_supply batch fresh cov
      rcases shape with ⟨root, path, rfl⟩ | ⟨ref, path, rfl⟩
      · exact FollowsProof.follows_write laws w.wellFormed cov ok (fun e => nomatch e) done keeps cover beside before
      · exact FollowsProof.follows_through laws w.wellFormed cov ok (fun e => nomatch e) done keeps cover beside before)
    (fun _ _ v _ => by
      rw [slots]
      rfl)
  exact ⟨b, out, took, same, landed⟩

end Kernel.DescribeProof

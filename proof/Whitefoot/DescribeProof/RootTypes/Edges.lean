module

public import Whitefoot.DescribeProof.RootTypes.Calls
public import Whitefoot.DescribeProof.RootTypes.Walk
public import Whitefoot.DescribeProof.RootTypes.Writes
public import Whitefoot.DescribeProof.RootTypes.Rows

/-!
# The types the acts of an edge give its roots (#2031)

`EdgeGood` says of an edge that each root its acts make has the type wanted of
it: where the edge has no call, in the state it leaves; where it has one, in
that state before the call and in the state after it. The lemmas below say so
of each way a statement binds: a value it evaluates, the parts of a value the
row holds meanwhile, the parts of a place, and references to them.
-/

@[expose] public section


namespace Kernel.DescribeProof.RootTypes

open StateProof StateProof.Growing StateProof.ValueActs
open StateProof.Extend hiding Plain
open _root_.Kernel.DescribeProof.Formed (Rootless rootless_append rootless_nil rootless_cons rootless_one Plain
  plain_append plain_nil plain_cons place_rootless atom_rootless target_rootless expr_rootless)

variable {σ : StateSetting}

/-- An edge asked to go to an arrival goes past something on its way. -/
def Passes (q : Option Arrival) : Prop := ∃ a, q = some a ∧ a.2 ≠ []

structure EdgeGood (C : String → σ.Ty → Prop) (s : State σ) (e : SymEdge σ) : Prop where
  acts : e.call = none → Good (e.passed ≠ []) C s e.acts
  before : ∀ c, e.call = some c → AllWanted C s e.acts
  after : ∀ c, e.call = some c → s.actsFormed e.acts = true → c.info.formedIn (s.applyAll e.acts) = true →
    Good (e.passed ≠ []) C (callContinuation σ (s.applyAll e.acts) c.info) c.after
  exit : e.exit.isSome = true → ∀ c, e.call = some c → ∀ t, AllWanted C t c.after
  start : ∀ x, e.start = some x → AllWanted C s x.1

/-- Each edge of a list is such an edge. -/
def AllGood (C : String → σ.Ty → Prop) (s : State σ) (es : List (SymEdge σ)) : Prop := ∀ e ∈ es, EdgeGood C s e

variable {C W : String → σ.Ty → Prop} {p : Prop} {s : State σ} {acts : List (Act σ)} {f : SourceFn} {pt : SourcePt}

theorem good_nil : AllGood C s [] := fun _ h => by cases h

theorem good_both {xs ys : List (SymEdge σ)} (h : AllGood C s xs) (h' : AllGood C s ys) : AllGood C s (xs ++ ys) :=
  fun e he => (List.mem_append.1 he).elim (h e) (h' e)

theorem good_flat {α : Type} {l : List α} {F : α → List (SymEdge σ)} (each : ∀ x ∈ l, AllGood C s (F x)) :
    AllGood C s (l.flatMap F) := fun e he => by
  obtain ⟨x, hx, he⟩ := List.mem_flatMap.1 he
  exact each x hx e he

theorem through_passes {a b : Arrival} (h : throughCompletion f.body pt.pos pt.phase a = b) (ne : b.2 ≠ []) :
    a.2 ≠ [] := by
  unfold throughCompletion at h
  split at h
  · subst h
    exact absurd rfl ne
  · subst h
    exact ne

variable {established : List String} {k : Nat} {q : Option Arrival} {owns : List (String × String)}

theorem made_good (h : Good (Passes q) C s acts) : AllGood C s (mkEdge f pt established k q acts none owns) := by
  intro e he
  unfold mkEdge at he
  obtain ⟨⟨⟨pos, phase⟩, passed⟩, at_, rfl⟩ := List.mem_map.1 he
  obtain ⟨a, found, goes⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 at_)
  refine ⟨fun _ => (h.mono fun ne => ⟨a, found, through_passes goes ne⟩).leaves _, fun c e => ?_, fun c e => ?_,
    fun e => ?_, fun x e => ?_⟩
  · have e : (none : Option (SymCall σ)) = some c := e
    cases e
  · have e : (none : Option (SymCall σ)) = some c := e
    cases e
  · have e : (none : Option SymExit).isSome = true := e
    cases e
  · have e : (none : Option (List (Act σ) × CallInfo σ)) = some x := e
    cases e

theorem call_good {info : CallInfo σ} {after : List (Act σ)} {applies : Option String} (quiet : Rootless acts)
    (h : s.actsFormed acts = true → info.formedIn (s.applyAll acts) = true →
      Good (Passes q) C (callContinuation σ (s.applyAll acts) info) after) :
    AllGood C s (mkEdge f pt established k q acts (some { info, after, applies }) owns) := by
  intro e he
  unfold mkEdge at he
  obtain ⟨⟨⟨pos, phase⟩, passed⟩, at_, rfl⟩ := List.mem_map.1 he
  obtain ⟨a, found, goes⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 at_)
  refine ⟨fun e => ?_, fun c _ => silent_wanted (rootless_silent quiet), fun c e hf hi => ?_, fun e => ?_, fun x e => ?_⟩
  · have e : some _ = (none : Option (SymCall σ)) := e
    cases e
  · have e : some _ = some c := e
    cases e
    exact ((h hf hi).mono fun ne => ⟨a, found, through_passes goes ne⟩).leaves _
  · have e : (none : Option SymExit).isSome = true := e
    cases e
  · have e : (none : Option (List (Act σ) × CallInfo σ)) = some x := e
    cases e

theorem object_good {es : List (SymEdge σ)} (o : Option (List (Act σ) × String)) (h : AllGood C s es) :
    AllGood C s (es.map ({ · with object := o })) := by
  intro e he
  obtain ⟨e0, h0, rfl⟩ := List.mem_map.1 he
  have g := h e0 h0
  exact ⟨g.acts, g.before, g.after, g.exit, g.start⟩

theorem start_good {es : List (SymEdge σ)} {x : List (Act σ) × CallInfo σ} (quiet : Rootless x.1) (h : AllGood C s es) :
    AllGood C s (es.map ({ · with start := some x })) := by
  intro e he
  obtain ⟨e0, h0, rfl⟩ := List.mem_map.1 he
  have g := h e0 h0
  refine ⟨g.acts, g.before, g.after, g.exit, fun y e => ?_⟩
  have e : some x = some y := e
  cases e
  exact silent_wanted (rootless_silent quiet)

theorem ending_good {v : Option SymExit} (h : Good False C s acts) : AllGood C s (v.toList.map fun x =>
    ({ src := pt, k, dst := pt, passed := [], acts, call := none, exit := some x } : SymEdge σ)) := by
  intro e he
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 he
  exact ⟨fun _ => h.mono fun ne => ne rfl, fun _ e => (nomatch e), fun _ e => (nomatch e), fun _ _ e => (nomatch e),
    fun _ e => (nomatch e)⟩

theorem ending_call {v : Option SymExit} {info : CallInfo σ} {after : List (Act σ)} {applies : Option String}
    (quiet : Rootless acts) (all : ∀ t, AllWanted C t after) : AllGood C s (v.toList.map fun x =>
      ({ src := pt, k, dst := pt, passed := [], acts, call := some { info, after, applies }, exit := some x } : SymEdge σ)) := by
  intro e he
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 he
  refine ⟨fun e => (nomatch e), fun _ _ => silent_wanted (rootless_silent quiet), fun c e _ _ => ?_, fun _ c e => ?_,
    fun _ e => (nomatch e)⟩
  · cases e
    exact (good_still fun _ => all _).mono fun ne => ne rfl
  · cases e
    exact all

/-! ## The state after a call -/

theorem called_value (laws : StateLaws σ) (w : WF s) {info : CallInfo σ} (quiet : Rootless acts)
    (hf : s.actsFormed acts = true) (hi : info.formedIn (s.applyAll acts) = true) :
    WF (callContinuation σ (s.applyAll acts) info) ∧
      valueTy (callContinuation σ (s.applyAll acts) info) info.result = some info.resultTy :=
  ⟨(call_typed (W := fun _ _ => True) laws w (fun _ _ _ => trivial) hf (silent_wanted (rootless_silent quiet)) hi).1,
    callContinuation_value laws (applyAll_wf laws w hf) hi⟩

theorem named_good (laws : StateLaws σ) (w : WF s) {rd : ActReads σ} {fuel : Nat} {dc : DeclaredCall σ}
    {nm : String → String} {result site : String} {info : CallInfo σ} {after : List (Act σ)} {applies : Option String}
    (h : callInfoOf rd fuel dc nm result site = some (acts, info))
    (good : ∀ t, WF t → valueTy t result = some dc.decl.resultTy → Good (Passes q) C t after) :
    AllGood C s (mkEdge f pt established k q acts (some { info, after, applies }) owns) := by
  obtain ⟨r, ty⟩ := info_result h
  have quiet : Rootless acts := info_rootless (fun _ _ ⟨_, _⟩ e => atom_rootless e) h
  refine call_good quiet fun hf hi => ?_
  obtain ⟨w', val⟩ := called_value laws w quiet hf hi
  rw [r, ty] at val
  exact good _ w' val

theorem update_arguments {rd : ActReads σ} {fuel : Nat} {dc : DeclaredCall σ} {param : String} {place : Tree}
    {nm : String → String}
    {result site ver : String} {info : CallInfo σ} {put : Act σ}
    (h : updateActs rd fuel dc param place nm result site ver = some (acts, info, put)) :
    Formed.ArgumentActs acts ∧ Formed.rooting put = false := by
  unfold updateActs at h
  dsimp only at h
  obtain ⟨⟨as, q⟩, hp, h⟩ := Option.bind_eq_some_iff.1 h
  have given : ∀ {take : Act σ} (old : String), Formed.argumentAct take = true → ∀ name a,
      Formed.Gives (if name == old then some (as ++ [take], old) else atomActs rd name fuel a)
        fun x => Formed.ArgumentActs x.1 := by
    intro take old still name a
    split
    · exact Formed.gives_some (Formed.argument_append ((Formed.argument_walks rd fuel).place _ _ _ hp) (Formed.argument_one still))
    · exact (Formed.argument_walks rd fuel).atom _ _
  dsimp only at h
  split at h
  all_goals
    obtain ⟨⟨take, put'⟩, made, h⟩ := Option.bind_eq_some_iff.1 h
    cases made
  all_goals
    obtain ⟨⟨acts', info'⟩, called, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact ⟨info_each (P := fun a => Formed.argumentAct a = true) (given _ rfl) called, rfl⟩

theorem update_rootless {rd : ActReads σ} {fuel : Nat} {dc : DeclaredCall σ} {param : String} {place : Tree}
    {nm : String → String}
    {result site ver : String} {info : CallInfo σ} {put : Act σ}
    (h : updateActs rd fuel dc param place nm result site ver = some (acts, info, put)) :
    Rootless acts ∧ Formed.rooting put = false := by
  have args := update_arguments h
  exact ⟨args.1.rootless, args.2⟩

/-! ## Acts of one row -/

theorem toList_rootless {α : Type} {o : Option α} {F : α → Act σ} (h : ∀ x, Formed.rooting (F x) = false) :
    Rootless (o.toList.map F) := fun a mem => by
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 mem
  exact h x

theorem list_rootless {α : Type} {l : List α} {F : α → Act σ} (h : ∀ x, Formed.rooting (F x) = false) :
    Rootless (l.map F) := fun a mem => by
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 mem
  exact h x

theorem no_passes {a : SPos × Nat} : ¬Passes (some (a, [])) := fun ⟨_, e, ne⟩ => by
  cases e
  exact ne rfl

theorem silent_good (plain : Plain acts) (h : Silent acts) : Good p C s acts := good_of plain fun _ => silent_wanted h

theorem binder_good {x y n : String} {b : Bool} : Good p C s [.binder x y b n] :=
  silent_good (plain_cons rfl plain_nil) (silent_one fun _ _ _ g => g)

theorem Good.more {rest : List (Act σ)} (h : Good False C s acts) (quiet : Rootless rest) :
    Good False C s (acts ++ rest) :=
  good_still fun hf => AllWanted.append.2 ⟨h.wanted (formed_append hf).1, silent_wanted (rootless_silent quiet)⟩

theorem good_mid {core after : List (Act σ)} (quiet : Rootless acts) (plain : Plain core) (quiet' : Rootless after)
    (h : s.actsFormed acts = true → (s.applyAll acts).actsFormed core = true → AllWanted C (s.applyAll acts) core) :
    Good p C s (acts ++ core ++ after) := by
  refine good_of (plain_append (plain_append quiet.plain plain) quiet'.plain) fun hf => ?_
  obtain ⟨f1, _⟩ := formed_append hf
  obtain ⟨f2, f3⟩ := formed_append f1
  exact AllWanted.append.2 ⟨AllWanted.append.2 ⟨silent_wanted (rootless_silent quiet), h f2 f3⟩,
    silent_wanted (rootless_silent quiet')⟩

theorem plain_flatten {ls : List (List (Act σ))} (h : ∀ l ∈ ls, Plain l) : Plain ls.flatten := fun a mem => by
  obtain ⟨l, hl, ha⟩ := List.mem_flatten.1 mem
  exact h l hl a ha

theorem named_bind {x root v ver : String} {ty : σ.Ty} (val : valueTy s v = some ty) (c : C root ty) :
    Good p C s [.declare x root v ver] :=
  good_of (plain_cons rfl plain_nil) fun _ => declare_wanted val c

theorem bind_good {x root v ver : String} {ty : σ.Ty} (quiet : Rootless acts)
    (val : s.actsFormed acts = true → valueTy (s.applyAll acts) v = some ty) (c : C root ty) :
    Good p C s (acts ++ [.declare x root v ver]) :=
  good_then quiet (plain_cons rfl plain_nil) fun hf _ => declare_wanted (val hf) c

/-- What a propagation does with a success. -/
theorem succeeded_good (laws : StateLaws σ) (w : WF s) (quiet : Rootless acts) {v h pay n ver x : String}
    {root : String → String} {arm : Act σ} {path : SPath} {ty u : σ.Ty} {names : List String} (one : names = [x])
    (still : Formed.rooting arm = false) (val : s.actsFormed acts = true → valueTy (s.applyAll acts) v = some ty)
    (at_ : pathTy σ ty path = some u) (c : C (root x) u) (free : ∀ ty, C h ty) (ne : root x ≠ h) :
    Good p C s (acts ++ names.flatMap fun x =>
      [arm, .declare h h v n, .read pay h path, .declare x (root x) pay ver, .leave h]) := by
  subst one
  show Good p C s (acts ++ ([arm, .declare h h v n, .read pay h path, .declare x (root x) pay ver] ++ leaving [h]))
  refine good_after quiet (plain_append (xs := [arm]) (rootless_one still).plain
    (plain_cons rfl (plain_cons rfl (plain_cons rfl plain_nil)))) fun f1 f2 => ?_
  obtain ⟨g1, g2⟩ := formed_cons f2
  have w1 := applyAll_wf laws w f1
  exact ⟨fun r t g => absurd g (rootless_silent (rootless_one still) arm List.mem_cons_self _ r t),
    held_wanted laws (ls := [[.read pay h path, .declare x (root x) pay ver]]) (perform_wf laws w1 g1)
      ((keeps_act laws w1 g1).value (val f1)) free
      (fun l mem => by
        rw [List.mem_singleton.1 mem]
        exact ⟨pay, path, x, root x, ver, u, rfl, at_, c, ne⟩) g2⟩

/-- What a propagation does with a failure makes only a root of the machine's
own. -/
theorem failed_wanted {t : State σ} {arm : Act σ} {h v n e c : String} {path : SPath} {fields : List (SStep × String)}
    (still : Formed.rooting arm = false) (free : ∀ ty, C h ty) (failure : Option (σ.Ty × Nat)) :
    AllWanted C t (arm :: match failure with
      | some (ty, k) => [.declare h h v n, .read e h path, .leave h, .construct c k fields ty]
      | none => []) := by
  refine ⟨fun r ty g => absurd g (rootless_silent (rootless_one still) arm List.mem_cons_self _ r ty), ?_⟩
  cases failure with
  | none => trivial
  | some x =>
    refine ⟨fun r ty g => ?_, fun _ _ g => g.elim, fun _ _ g => g.elim, fun _ _ g => g.elim, trivial⟩
    obtain ⟨rfl, _⟩ := g
    exact free ty

/-- The bindings of a result list. -/
theorem listed_good (laws : StateLaws σ) (w : WF s) {h v n : String} {ty : σ.Ty} (val : valueTy s v = some ty)
    (free : ∀ ty, C h ty) {l : List (String × String)} {A V root : String → String}
    (each : ∀ r x, (r, x) ∈ l → ∃ u, pathTy σ ty [.field r] = some u ∧ C (root x) u ∧ root x ≠ h) :
    Good p C s (.declare h h v n :: (l.flatMap fun (r, x) =>
      [.read (A x) h [.field r], .declare x (root x) (A x) (V x)]) ++ [.leave h]) := by
  refine ⟨.declare h h v n :: (l.map fun (r, x) =>
      [.read (A x) h [.field r], .declare x (root x) (A x) (V x)]).flatten, [h], rfl,
    fun _ => plain_cons rfl (plain_flatten fun y mem => ?_), fun hf => held_wanted laws w val free (fun y mem => ?_) hf⟩
  · obtain ⟨⟨r, x⟩, _, rfl⟩ := List.mem_map.1 mem
    exact plain_cons rfl (plain_cons rfl plain_nil)
  · obtain ⟨⟨r, x⟩, m, rfl⟩ := List.mem_map.1 mem
    obtain ⟨u, path, c, ne⟩ := each r x m
    exact ⟨A x, _, x, root x, V x, u, rfl, path, c, ne⟩

/-- The endpoints of a counted loop and its binder. -/
theorem counted_good (laws : StateLaws σ) (w : WF s) {rd : ActReads σ} {B : String → Option σ.Ty} {fuel : Nat}
    {lo hi : Tree} {n1 n2 l u a b x ra rb rx v1 v2 v3 : String} {las uas : List (Act σ)} {t t' : σ.Ty}
    (h1 : atomActs rd n1 fuel lo = some (las, l)) (h2 : atomActs rd n2 fuel hi = some (uas, u))
    (rooted : Rooted rd B s) (typed : AtomTyped rd B lo ∧ AtomTyped rd B hi) (ht : rd.exprTy (atomExpr lo) = some t)
    (hu : rd.exprTy (atomExpr hi) = some t') (c1 : C ra t) (c2 : C rb t') (c3 : C rx t) :
    Good p C s (las ++ uas ++ [.declare a ra l v1, .declare b rb u v2, .declare x rx l v3]) := by
  refine good_then (rootless_append (atom_rootless h1) (atom_rootless h2))
    (plain_cons rfl (plain_cons rfl (plain_cons rfl plain_nil))) fun hf hc => ?_
  obtain ⟨f1, f2⟩ := formed_append hf
  have w1 := applyAll_wf laws w f1
  obtain ⟨y, hy, ey⟩ := atom_value laws h1 w f1 rooted typed.1
  obtain ⟨z, hz, ez⟩ := atom_value laws h2 w1 f2 (rooted.along laws w f1 (atom_rootless h1)) typed.2
  cases ey.symm.trans ht
  cases ez.symm.trans hu
  have hy := (keeps_acts laws w1 f2).value hy
  rw [applyAll_append] at hc ⊢
  have w2 := applyAll_wf laws w1 f2
  obtain ⟨g1, hc⟩ := formed_cons hc
  have k1 := keeps_act laws w2 g1
  have w3 := perform_wf laws w2 g1
  obtain ⟨g2, _⟩ := formed_cons hc
  have k2 := keeps_act laws w3 g2
  exact ⟨(declare_wanted hy c1).1, (declare_wanted (k1.value hz) c2).1,
    (declare_wanted (k2.value (k1.value hy)) c3).1, trivial⟩

/-- The reads of an atomic statement's handles cannot replace a value. -/
theorem reads_operands {inner : List (String × String)} {rd : ActReads σ} {fuel : Nat} {nm : Nat → String → String} :
    ∀ (l : List (Tree × Nat)) {acts : List (Act σ)}, handleReads inner rd fuel nm l = some acts → Formed.OperandActs acts
  | [], _, h => by
    rw [handleReads] at h
    obtain rfl := Option.some.inj h
    exact Formed.operand_nil
  | (target, i) :: rest, _, h => by
    rw [handleReads] at h
    obtain ⟨⟨hacts, q⟩, hp, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    split at h
    · obtain ⟨_, hr, restRead⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, tail, eq⟩ := Option.bind_eq_some_iff.mp restRead
      cases eq
      exact Formed.operand_append ((Formed.operand_walks rd fuel).place _ _ _ hp)
        (Formed.operand_cons (Formed.reading_operand _ _ _ hr) (reads_operands rest tail))
    · cases h

/-- The reads of an atomic statement's handles make no root. -/
theorem reads_rootless {inner : List (String × String)} {rd : ActReads σ} {fuel : Nat} {nm : Nat → String → String} :
    ∀ (l : List (Tree × Nat)) {acts : List (Act σ)}, handleReads inner rd fuel nm l = some acts → Rootless acts :=
  fun l _ h => (reads_operands l h).rootless

/-- The states an atomic statement takes as roots of its own and the
references to them. -/
theorem binds_wanted {sp : SourceStateParams σ} {rd : ActReads σ} {nm : Nat → String → String} :
    ∀ (l : List ((Tree × String × String) × Nat)) {acts : List (Act σ)}, stateBinds sp rd nm l = some acts →
      Plain acts ∧ ((∀ y ∈ l, ∃ hty sty rty, rd.exprTy (.node "expr" [.node "atom" [y.1.1]]) = some hty ∧
        sp.stateOf hty = some sty ∧ sp.refOf sty = some rty ∧ C y.1.2.2 rty ∧ C (referentName y.1.2.2) sty) →
        ∀ t : State σ, t.actsFormed acts = true → AllWanted C t acts)
  | [], _, h => by
    rw [stateBinds] at h
    obtain rfl := Option.some.inj h
    exact ⟨plain_nil, fun _ _ _ => trivial⟩
  | ((target, x, binder), i) :: rest, _, h => by
    rw [stateBinds] at h
    obtain ⟨hty, e1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨sty, e2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨rty, e3, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    obtain ⟨more, hr, h⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Option.some.inj h
    obtain ⟨plain, all⟩ := binds_wanted rest hr
    refine ⟨plain_append (plain_cons rfl (plain_cons rfl (plain_cons rfl plain_nil))) plain, fun each t hf => ?_⟩
    obtain ⟨f1, f2⟩ := formed_append hf
    refine AllWanted.append.2 ⟨?_, all (fun y hy => each y (List.mem_cons_of_mem _ hy)) _ f2⟩
    obtain ⟨hty', sty', rty', e1', e2', e3', c1, c2⟩ := each _ List.mem_cons_self
    cases e1.symm.trans e1'
    cases e2.symm.trans e2'
    cases e3.symm.trans e3'
    obtain ⟨_, hc⟩ := formed_cons f1
    obtain ⟨g, _⟩ := formed_cons hc
    refine ⟨fun r ty g => ?_, fun _ _ g => g.elim, declare_wanted (value_form g) c1⟩
    obtain ⟨rfl, rfl⟩ := g
    exact c2

/-- Each binding an atomic statement makes is of one of its targets. -/
theorem bound_target {s : Tree} {pos : SPos} {y : Tree × String × String}
    (h : y ∈ ((atomicTargets s).map (·.2)).zip (atomicBindings s pos)) :
    (y.2.1, y.1) ∈ atomicTargets s ∧ y.2.2 = binderName y.2.1 (pos ++ [0]) := by
  unfold atomicBindings at h
  rw [List.zip_map'] at h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
  exact ⟨hp, rfl⟩

/-! ## The parts of a place -/

theorem parts_good (laws : StateLaws σ) (w : WF s) {rd : ActReads σ} {B : String → Option σ.Ty} {fuel : Nat}
    {name : String} {pl : Tree} {q : PlaceAt} (hp : placeActs rd name fuel pl = some (acts, q))
    (rooted : ∀ t, WF t → Typed W t → Rooted rd B t) (typed : Typed W s) {ps : List (Act σ × Act σ)}
    {mid : List (Act σ)} (quiet : Rootless mid) {value : Act σ}
    (whole : Formed.rooting value = false)
    (each : ∀ p ∈ ps, ∃ name' take more x root ver o v, p = (take, .declare x root name' ver) ∧
      ({ q with path := q.path ++ more } : PlaceAt).reading name' = some take ∧ State.startsAtOffset more = false ∧
      PlaceTyped rd B pl (some o) ∧ pathTy σ o more = some v ∧ C root v) :
    Good p C s (acts ++ value :: ps.map (·.1) ++ mid ++ ps.map (·.2)) := by
  have e : acts ++ value :: ps.map (·.1) ++ mid ++ ps.map (·.2) =
      acts ++ [value] ++ (ps.map (·.1) ++ mid ++ ps.map (·.2)) := by simp
  have still := rootless_append (place_rootless hp) (rootless_one whole)
  rw [e]
  refine good_then still (plain_append (plain_append (takes_rootless fun p mem => ?_).plain quiet.plain)
    (declares_plain fun p mem => ?_)) fun f1 f2 => ?_
  · obtain ⟨_, take, _, _, _, _, _, _, rfl, read, _⟩ := each p mem
    exact Formed.reading_rootless _ _ _ read
  · obtain ⟨name', _, _, x, root, ver, _, _, rfl, _⟩ := each p mem
    exact ⟨x, root, name', ver, rfl⟩
  · obtain ⟨g1, g2⟩ := formed_append f1
    refine placed_wanted laws hp w g1 rooted typed (applyAll_wf laws w f1) ?_
      (Typed.applyAll laws w f1 (silent_wanted (rootless_silent still)) typed) quiet each f2
    rw [applyAll_append]
    exact keeps_acts laws (applyAll_wf laws w g1) g2

/-! ## The arms of a match -/

/-- What an arm's edge adds once the scrutinee's value `v` is in the state:
the payloads are all taken before the acts `after`, and the binders are made
after them. -/
def ArmStep (s : Tree) (pos : SPos) (v : String) (m : Option (Matched σ)) (after steps : List (Act σ)) : Prop :=
  ∃ a k pats n, (armsOf s)[k]? = some a ∧ (steps = .arm v pats k n :: after ∨
    ∃ (m' : Matched σ) (t : Tok) (rest : List Tree) (takes : List (Act σ × Act σ)), m = some m' ∧
    a.kids = .leaf t :: rest ∧
    steps = .arm v pats k n :: (m'.hold ++ takes.map (·.1) ++ after ++ takes.map (·.2) ++ m'.drop) ∧
    ∀ p ∈ takes, ∃ b ∈ armBinders a, ∃ name take ver, m'.payload name t.text b.1 = some take ∧
      p = (take, .declare b.2 (binderName b.2 (pos ++ [k])) name ver))

/-- `ArmStep`, with the version `N` gives each binder. -/
def ArmNamed (s : Tree) (pos : SPos) (v : String) (m : Option (Matched σ)) (N : Nat → String → String)
    (after steps : List (Act σ)) : Prop :=
  ∃ a k pats n, (armsOf s)[k]? = some a ∧ (steps = .arm v pats k n :: after ∨
    ∃ (m' : Matched σ) (t : Tok) (rest : List Tree) (takes : List (Act σ × Act σ)), m = some m' ∧
    a.kids = .leaf t :: rest ∧
    steps = .arm v pats k n :: (m'.hold ++ takes.map (·.1) ++ after ++ takes.map (·.2) ++ m'.drop) ∧
    ∀ p ∈ takes, ∃ b ∈ armBinders a, ∃ name take, m'.payload name t.text b.1 = some take ∧
      p = (take, .declare b.2 (binderName b.2 (pos ++ [k])) name (N k s!"version {b.2}")))

theorem ArmNamed.step {s : Tree} {pos : SPos} {v : String} {m : Option (Matched σ)} {N : Nat → String → String}
    {after steps : List (Act σ)} (h : ArmNamed s pos v m N after steps) : ArmStep s pos v m after steps := by
  obtain ⟨a, k, pats, n, ha, plain | ⟨m', t, rest, takes, hm, kids, eq, all⟩⟩ := h
  · exact ⟨a, k, pats, n, ha, .inl plain⟩
  · refine ⟨a, k, pats, n, ha, .inr ⟨m', t, rest, takes, hm, kids, eq, fun p hp => ?_⟩⟩
    obtain ⟨b, hb, name, take, pay, eq⟩ := all p hp
    exact ⟨b, hb, name, take, _, pay, eq⟩

theorem getD_made {α β : Type} {o : Option α} {F : α → Option (List β)} {x : β} (h : x ∈ (o.bind F).getD []) :
    ∃ a l, o = some a ∧ F a = some l ∧ x ∈ l := by
  cases o with
  | none =>
    have h : x ∈ ([] : List β) := h
    cases h
  | some a =>
    have h : x ∈ (F a).getD [] := h
    cases e : F a with
    | none =>
      rw [e] at h
      have h : x ∈ ([] : List β) := h
      cases h
    | some l =>
      rw [e] at h
      exact ⟨a, l, rfl, e, h⟩

theorem arm_named {t : Tree} {pos : SPos} {v : String} {m : Option (Matched σ)} {pattern : Tree → Option ArmPattern}
    {A : Nat → String} {N : Nat → String → String} {after : List (Act σ)}
    {x : List (Act σ) × List String} (h : x ∈ (((armsOf t).mapM pattern).bind fun pats => (armsOf t).zipIdx.mapM fun (a, k) =>
      let blk := pos ++ [k]
      let fact : Act σ := .arm v pats k (A k)
      match m, armBinders a with
      | none, _ :: _ => none
      | none, [] => some (fact :: after, [])
      | some m, _ => (bindPayloads m (N k) blk a after).map fun binds => (fact :: binds, (boundIn t k blk).map (·.2))).getD []) :
    ArmNamed t pos v m N after x.1 ∧ (x.2 = [] ∨ ∃ k, x.2 = (boundIn t k (pos ++ [k])).map (·.2)) := by
  obtain ⟨pats, l, _, made, mem⟩ := getD_made h
  refine Formed.gives_mapM (P := fun x => ArmNamed t pos v m N after x.1 ∧
    (x.2 = [] ∨ ∃ k, x.2 = (boundIn t k (pos ++ [k])).map (·.2))) _ (fun ⟨a, k⟩ hy => ?_) l made x mem
  have hk : (armsOf t)[k]? = some a := List.mem_zipIdx_iff_getElem?.1 hy
  intro y e
  dsimp only at e
  split at e
  · cases e
  · cases e
    exact ⟨⟨a, k, pats, _, hk, .inl rfl⟩, .inl rfl⟩
  · obtain ⟨binds, hb, rfl⟩ := Option.map_eq_some_iff.1 e
    refine ⟨?_, .inr ⟨k, rfl⟩⟩
    unfold bindPayloads at hb
    split at hb
    · next tok rest b bs kids bound =>
      obtain ⟨takes, ht, hb⟩ := Option.bind_eq_some_iff.1 hb
      cases hb
      refine ⟨a, k, pats, _, hk, .inr ⟨_, tok, rest, takes, by first | rfl | assumption, kids, rfl, ?_⟩⟩
      refine Formed.gives_mapM _ (fun ⟨field, z⟩ hz => ?_) takes ht
      intro l made
      obtain ⟨take, pay, made⟩ := Option.bind_eq_some_iff.1 made
      cases made
      exact ⟨(field, z), by rw [bound]; exact hz, _, take, pay, rfl⟩
    · cases hb
      exact ⟨a, k, pats, _, hk, .inl rfl⟩

theorem arm_steps {t : Tree} {pos : SPos} {v : String} {m : Option (Matched σ)} {pattern : Tree → Option ArmPattern}
    {A : Nat → String} {N : Nat → String → String} {after : List (Act σ)}
    {x : List (Act σ) × List String} (h : x ∈ (((armsOf t).mapM pattern).bind fun pats => (armsOf t).zipIdx.mapM fun (a, k) =>
      let blk := pos ++ [k]
      let fact : Act σ := .arm v pats k (A k)
      match m, armBinders a with
      | none, _ :: _ => none
      | none, [] => some (fact :: after, [])
      | some m, _ => (bindPayloads m (N k) blk a after).map fun binds => (fact :: binds, (boundIn t k blk).map (·.2))).getD []) :
    ArmStep t pos v m after x.1 ∧ (x.2 = [] ∨ ∃ k, x.2 = (boundIn t k (pos ++ [k])).map (·.2)) :=
  ⟨(arm_named h).1.step, (arm_named h).2⟩

/-- An arm of a match on a value the row holds. -/
theorem held_steps (laws : StateLaws σ) (w : WF s) (quiet : Rootless acts) {t : Tree} {pos : SPos} {v h : String}
    {after steps : List (Act σ)} (quiet' : Rootless after) (free : ∀ ty, C h ty)
    (made : ArmStep t pos v (some (.value h v)) after steps)
    (each : s.actsFormed acts = true → ∀ (k : Nat) (a : Tree), (armsOf t)[k]? = some a → ∀ b ∈ armBinders a, ∀ tk rest,
      a.kids = .leaf tk :: rest → ∃ ty u, valueTy (s.applyAll acts) v = some ty ∧
        pathTy σ ty [.payload tk.text b.1] = some u ∧ C (binderName b.2 (pos ++ [k])) u) : Good p C s (acts ++ steps) := by
  obtain ⟨a, k, pats, n, hk, rfl | ⟨m', tk, rest, takes, e, kids, rfl, takes_⟩⟩ := made
  · exact good_rootless (rootless_append quiet (rootless_cons rfl quiet'))
  · cases e
    show Good p C s (acts ++ ((.arm v pats k n :: .declare h h v s!"{v} held" ::
      (takes.map (·.1) ++ after ++ takes.map (·.2))) ++ leaving [h]))
    refine good_after quiet (plain_cons rfl (plain_cons rfl (plain_append (plain_append
      (takes_rootless fun p mem => ?_).plain quiet'.plain) (declares_plain fun p mem => ?_)))) fun f1 f2 => ?_
    · obtain ⟨b, _, name, take, ver, pay, rfl⟩ := takes_ p mem
      cases pay
      rfl
    · obtain ⟨b, _, name, take, ver, _, rfl⟩ := takes_ p mem
      exact ⟨_, _, _, _, rfl⟩
    · obtain ⟨g1, g2⟩ := formed_cons f2
      have w1 := applyAll_wf laws w f1
      refine ⟨fun _ _ g => g.elim, ?_⟩
      cases takes with
      | nil =>
        refine ⟨fun r ty g => ?_, silent_wanted (rootless_silent
          (rootless_append (rootless_append rootless_nil quiet') rootless_nil))⟩
        obtain ⟨rfl, _⟩ := g
        exact free ty
      | cons p0 ps =>
        obtain ⟨b, hb, _⟩ := takes_ p0 List.mem_cons_self
        obtain ⟨ty, _, val, _⟩ := each f1 k a hk b hb tk rest kids
        refine held_taken laws (perform_wf laws w1 g1) ((keeps_act laws w1 g1).value val) free quiet' (fun p mem => ?_) g2
        obtain ⟨b, hb, name, take, ver, pay, rfl⟩ := takes_ p mem
        cases pay
        obtain ⟨ty', u, val', path, c⟩ := each f1 k a hk b hb tk rest kids
        cases val.symm.trans val'
        exact ⟨name, _, b.2, _, ver, u, rfl, path, c⟩

/-- An arm of a match on a place: its payloads are read or referred to where
the scrutinee's evaluation, and nothing after it, has changed the state. -/
theorem arm_place (laws : StateLaws σ) (w : WF s) {first more after : List (Act σ)} (quiet : Rootless first)
    (quiet1 : Rootless more) (quiet2 : Rootless after) (typed : Typed W s) {t : Tree} {pos : SPos} {v : String}
    {m : Matched σ} {steps : List (Act σ)} (hold : m.hold = []) (drop : m.drop = [])
    (still : ∀ name tag field take, m.payload name tag field = some take → Formed.rooting take = false)
    (made : ArmStep t pos v (some m) after steps)
    (wanted : ∀ S, WF S → Typed W S → Keeps (s.applyAll first) S → s.actsFormed first = true →
      ∀ (k : Nat) (a : Tree), (armsOf t)[k]? = some a → ∀ tk rest, a.kids = .leaf tk :: rest →
        ∀ takes : List (Act σ × Act σ),
        (∀ p ∈ takes, ∃ b ∈ armBinders a, ∃ name take ver, m.payload name tk.text b.1 = some take ∧
          p = (take, .declare b.2 (binderName b.2 (pos ++ [k])) name ver)) →
        S.actsFormed (takes.map (·.1) ++ after ++ takes.map (·.2)) = true →
        AllWanted C S (takes.map (·.1) ++ after ++ takes.map (·.2))) :
    Good p C s (first ++ more ++ steps) := by
  obtain ⟨a, k, pats, n, hk, rfl | ⟨m', tk, rest, takes, e, kids, rfl, takes_⟩⟩ := made
  · exact good_rootless (rootless_append (rootless_append quiet quiet1) (rootless_cons rfl quiet2))
  · cases e
    rw [hold, drop, List.nil_append, List.append_nil]
    refine good_then (rootless_append quiet quiet1) (plain_cons rfl (plain_append (plain_append
      (takes_rootless fun p mem => ?_).plain quiet2.plain) (declares_plain fun p mem => ?_))) fun f1 f2 => ?_
    · obtain ⟨b, _, name, take, ver, pay, rfl⟩ := takes_ p mem
      exact still _ _ _ _ pay
    · obtain ⟨b, _, name, take, ver, _, rfl⟩ := takes_ p mem
      exact ⟨_, _, _, _, rfl⟩
    · obtain ⟨g1, g2⟩ := formed_cons f2
      have w1 := applyAll_wf laws w f1
      have t1 := Typed.applyAll laws w f1 (silent_wanted (rootless_silent (rootless_append quiet quiet1))) typed
      have t2 : Typed W ((s.applyAll (first ++ more)).perform (.arm v pats k n)) :=
        Typed.applyAll laws (acts := [.arm v pats k n]) w1 (formed_append (xs := [.arm v pats k n]) f2).1
          (silent_wanted (rootless_silent (rootless_one rfl))) t1
      obtain ⟨h1, h2⟩ := formed_append f1
      have kept : Keeps (s.applyAll first) (s.applyAll (first ++ more)) := by
        rw [applyAll_append]
        exact keeps_acts laws (applyAll_wf laws w h1) h2
      exact ⟨fun _ _ g => g.elim, wanted _ (perform_wf laws w1 g1) t2 (kept.trans (keeps_act laws w1 g1)) h1 k a hk tk
        rest kids takes takes_ g2⟩

/-- Where a scrutinee is a place, its arms read its payloads there, or refer
to them where the match is through a reference. -/
theorem place_matched {rd : ActReads σ} {fuel : Nat} {v : String} {pl : Tree} {byRef : Bool}
    {R : String → String → Option σ.Ty} {m : Matched σ}
    (h : ((placeActs rd v fuel pl).bind fun (_, q) =>
      match q.root, q.through.or (if byRef then some v else none) with
      | some root, none => some { root := some root, path := q.path }
      | root, some ref => some
        { root, path := q.path, through := some ref, values := !byRef, refTy := R }
      | none, none => none) = some m) :
    ∃ as q, placeActs rd v fuel pl = some (as, q) ∧ m.hold = [] ∧ m.drop = [] ∧
      (byRef = false → q.root = none ∨ q.through = none → ∀ name tag field take, m.payload name tag field = some take →
        ({ q with path := q.path ++ [.payload tag field] } : PlaceAt).reading name = some take) ∧
      (byRef = true → ∀ name tag field take, m.payload name tag field = some take → ∃ r path ty, R tag field = some ty ∧
        (take = .form name r path ty none ∨ take = .refPart name r path ty)) := by
  obtain ⟨⟨as, q⟩, hp, h⟩ := Option.bind_eq_some_iff.1 h
  refine ⟨as, q, hp, ?_⟩
  obtain ⟨root, path, through, referent⟩ := q
  cases byRef <;> cases root <;> cases through <;> cases h
  · exact ⟨rfl, rfl, fun _ _ _ _ _ _ pay => pay, fun e => (nomatch e)⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ _ _ pay => pay, fun e => (nomatch e)⟩
  · refine ⟨rfl, rfl, fun _ alone => ?_, fun e => (nomatch e)⟩
    rcases alone with a | a <;> cases a
  all_goals
    refine ⟨rfl, rfl, fun e => (nomatch e), fun _ name tag field take pay => ?_⟩
    obtain ⟨ty, hr, rfl⟩ := Option.map_eq_some_iff.1 pay
    first
      | exact ⟨_, _, ty, hr, .inl rfl⟩
      | exact ⟨_, _, ty, hr, .inr rfl⟩

/-- What a match's arms bind from. -/
theorem matched_from {rd : ActReads σ} {refOf : σ.Ty → Option σ.Ty} {fuel : Nat} {tmp v : String} {c : Tree}
    {m : Matched σ} (h : matchedOf rd refOf fuel tmp v c = some m) :
    (m = .value tmp v ∧ (∀ w pl, (dispatchedExpr c).kids ≠ [.node "atom" [.leaf w, pl]]) ∧
      ∀ pl, (dispatchedExpr c).kids = [.node "atom" [pl]] → pl.prod ≠ "place") ∨
    ∃ pl as q, ((∃ w, (dispatchedExpr c).kids = [.node "atom" [.leaf w, pl]]) ∨
        (dispatchedExpr c).kids = [.node "atom" [pl]] ∧ pl.prod = "place") ∧
      placeActs rd v fuel pl = some (as, q) ∧ m.hold = [] ∧ m.drop = [] ∧
      ((scrutineeThrough? c).isSome = false → q.root = none ∨ q.through = none → ∀ name tag field take,
        m.payload name tag field = some take →
        ({ q with path := q.path ++ [.payload tag field] } : PlaceAt).reading name = some take) ∧
      ((scrutineeThrough? c).isSome = true → ∀ name tag field take, m.payload name tag field = some take →
        ∃ r path ty, (((rd.exprTy (dispatchedExpr c)).bind (σ.payloadField · tag field)).bind fun (_, ty) => refOf ty) =
            some ty ∧ (take = .form name r path ty none ∨ take = .refPart name r path ty)) := by
  unfold matchedOf at h
  dsimp only at h
  split at h
  · next w pl hk =>
    obtain ⟨as, q, hp, rest⟩ := place_matched h
    exact .inr ⟨pl, as, q, .inl ⟨w, hk⟩, hp, rest⟩
  · next pl hk =>
    split at h
    · next is =>
      obtain ⟨as, q, hp, rest⟩ := place_matched h
      exact .inr ⟨pl, as, q, .inr ⟨hk, eq_of_beq is⟩, hp, rest⟩
    · next isnt =>
      cases h
      refine .inl ⟨rfl, fun w pl' e => ?_, fun pl' e place => ?_⟩
      · rw [hk] at e
        cases e
      · rw [hk] at e
        cases e
        exact isnt (by rw [place]; rfl)
  · next no no' =>
    cases h
    exact .inl ⟨rfl, fun w pl e => no w pl e, fun pl e _ => no' pl e⟩

theorem scrutinee_place {prm : RowParams} {src : Source} {rd : ActReads σ} {B : String → Option σ.Ty} {e pl : Tree}
    (x : ExprTyped prm src rd B e) (h : (∃ w, e.kids = [.node "atom" [.leaf w, pl]]) ∨
      e.kids = [.node "atom" [pl]] ∧ rd.measure pl = none) : PlaceTyped rd B pl (rd.exprTy e) := by
  have same : ∀ ak, e.kids = [.node "atom" ak] → atomExpr (.node "atom" ak) = e := by
    intro ak hk
    have is := x.expr
    cases e with
    | leaf t => cases hk
    | node pr ks =>
      have is : pr = "expr" := is
      have hk : ks = [.node "atom" ak] := hk
      rw [is, hk]
      rfl
  rcases h with ⟨w, hk⟩ | ⟨hk, none_⟩
  · have := (x.atom _ hk).moved w pl rfl
    rwa [same _ hk] at this
  · have := (x.atom _ hk).place pl rfl none_
    rwa [same _ hk] at this

theorem scrutinee_measured {prm : RowParams} {src : Source} {rd : ActReads σ} {B : String → Option σ.Ty} {e pl : Tree}
    (x : ExprTyped prm src rd B e) (hk : e.kids = [.node "atom" [pl]]) (is : (rd.measure pl).isSome = true) :
    rd.exprTy e = some (σ.int 64 false) := by
  have := (x.atom _ hk).measured pl rfl is
  have e' : atomExpr (.node "atom" [pl]) = e := by
    have is := x.expr
    cases e with
    | leaf t => cases hk
    | node pr ks =>
      have is : pr = "expr" := is
      have hk : ks = [.node "atom" [pl]] := hk
      rw [is, hk]
      rfl
  rwa [e'] at this

end Kernel.DescribeProof.RootTypes

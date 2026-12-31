module

public import Whitefoot.DescribeProof.RootTypes.Names

/-!
# The types a row's acts give its roots (#2031)

`Good` says of a list of acts that each root it makes has the type wanted of
it, and that the roots that leave the state at its end are apart from the
rest. A binding takes its value from an evaluation, from a part of a value a
root of the machine's own holds meanwhile, or from a part of a place, and each
of the lemmas below says so of one of these.
-/

@[expose] public section


namespace Kernel.DescribeProof.RootTypes

open StateProof StateProof.Growing StateProof.ValueActs
open StateProof.Extend hiding Plain
open _root_.Kernel.DescribeProof.Formed (Rootless rootless_append rootless_nil rootless_cons rootless_one Plain plain_append
  plain_nil plain_cons)

variable {σ : StateSetting}

/-! ## Acts that give no root a type -/

/-- No act of the list gives a root a type. -/
def Silent (acts : List (Act σ)) : Prop := ∀ a ∈ acts, ∀ s r ty, ¬Gives s a r ty

theorem rootless_silent {acts : List (Act σ)} (h : Rootless acts) : Silent acts := fun a mem s r ty g => by
  have no := h a mem
  cases a <;> first
    | exact g
    | (simp [Formed.rooting] at no)

theorem Silent.append {xs ys : List (Act σ)} (h : Silent xs) (h' : Silent ys) : Silent (xs ++ ys) := fun a mem =>
  (List.mem_append.1 mem).elim (h a) (h' a)

theorem silent_one {a : Act σ} (h : ∀ s r ty, ¬Gives s a r ty) : Silent [a] := fun x mem => by
  rw [List.mem_singleton.1 mem]
  exact h

theorem silent_wanted {C : String → σ.Ty → Prop} : ∀ {acts : List (Act σ)} {s : State σ}, Silent acts → AllWanted C s acts
  | [], _, _ => trivial
  | a :: _, s, h => ⟨fun r ty g => absurd g (h a List.mem_cons_self s r ty),
      silent_wanted fun x mem => h x (List.mem_cons_of_mem _ mem)⟩

theorem AllWanted.mono {C W : String → σ.Ty → Prop} (sub : ∀ r ty, C r ty → W r ty) : ∀ {acts : List (Act σ)}
    {s : State σ}, AllWanted C s acts → AllWanted W s acts
  | [], _, _ => trivial
  | _ :: _, _, h => ⟨fun r ty g => sub r ty (h.1 r ty g), AllWanted.mono sub h.2⟩

theorem formed_cons {st : State σ} {a : Act σ} {as : List (Act σ)} (h : st.actsFormed (a :: as) = true) :
    a.formedIn st = true ∧ (st.perform a).actsFormed as = true := by
  have parts := formed_append (xs := [a]) h
  exact ⟨formed_one parts.1, parts.2⟩

/-! ## Lists of acts -/

/-- Each root the acts make has a type `C` has, and the roots they let leave
at their end, `p` holding, are apart from the rest. -/
def Good (p : Prop) (C : String → σ.Ty → Prop) (s : State σ) (acts : List (Act σ)) : Prop :=
  ∃ core rest, acts = core ++ leaving rest ∧ (p → Plain core) ∧ (s.actsFormed core = true → AllWanted C s core)

variable {C W : String → σ.Ty → Prop} {p p' : Prop} {s : State σ} {acts : List (Act σ)}

theorem Good.mono (h : Good p C s acts) (to : p' → p) : Good p' C s acts := by
  obtain ⟨core, rest, e, plain, all⟩ := h
  exact ⟨core, rest, e, fun x => plain (to x), all⟩

theorem Good.leaves (h : Good p C s acts) (l : List String) : Good p C s (acts ++ l.map Act.leave) := by
  obtain ⟨core, rest, e, plain, all⟩ := h
  refine ⟨core, rest ++ l, ?_, plain, all⟩
  rw [e, List.append_assoc]
  simp [leaving]

theorem Good.wanted (h : Good p C s acts) (hf : s.actsFormed acts = true) : AllWanted C s acts := by
  obtain ⟨core, rest, rfl, _, all⟩ := h
  exact AllWanted.append.2 ⟨all (formed_append hf).1, leaving_wanted _ _⟩

theorem good_of (plain : Plain acts) (h : s.actsFormed acts = true → AllWanted C s acts) : Good p C s acts :=
  ⟨acts, [], by simp [leaving], fun _ => plain, h⟩

theorem good_still (h : s.actsFormed acts = true → AllWanted C s acts) : Good False C s acts :=
  ⟨acts, [], by simp [leaving], fun f => f.elim, h⟩

theorem good_rootless (h : Rootless acts) : Good p C s acts :=
  good_of h.plain fun _ => silent_wanted (rootless_silent h)

theorem good_leaves {α : Type} (l : List α) (F : α → String) : Good p C s (l.map fun x => Act.leave (F x)) :=
  ⟨[], l.map F, by simp [leaving, Function.comp_def], fun _ => plain_nil, fun _ => trivial⟩

/-- Acts that evaluate, then acts that write. -/
theorem good_after {core : List (Act σ)} {rest : List String} (quiet : Rootless acts) (plain : Plain core)
    (h : s.actsFormed acts = true → (s.applyAll acts).actsFormed core = true → AllWanted C (s.applyAll acts) core) :
    Good p C s (acts ++ (core ++ leaving rest)) := by
  refine ⟨acts ++ core, rest, (List.append_assoc _ _ _).symm, fun _ => plain_append quiet.plain plain, fun hf => ?_⟩
  obtain ⟨f1, f2⟩ := formed_append hf
  exact AllWanted.append.2 ⟨silent_wanted (rootless_silent quiet), h f1 f2⟩

theorem good_then {core : List (Act σ)} (quiet : Rootless acts) (plain : Plain core)
    (h : s.actsFormed acts = true → (s.applyAll acts).actsFormed core = true → AllWanted C (s.applyAll acts) core) :
    Good p C s (acts ++ core) := by
  have g := good_after (p := p) (rest := []) quiet plain h
  have e : core ++ leaving (σ := σ) [] = core := List.append_nil _
  rw [e] at g
  exact g

/-! ## The binding of a value -/

theorem declare_wanted {t : State σ} {x root v ver : String} {ty : σ.Ty} (val : valueTy t v = some ty) (c : C root ty) :
    AllWanted C t [.declare x root v ver] := by
  refine ⟨fun r ty' g => ?_, trivial⟩
  obtain ⟨rfl, e⟩ := g
  cases Option.some.inj (val.symm.trans e)
  exact c

/-- Lists of acts one after another, each good where what the ones before it
keep holds. -/
theorem flatten_wanted (hl : StateLaws σ) (I : State σ → Prop) : ∀ (ls : List (List (Act σ))) (t : State σ), WF t → I t →
    t.actsFormed ls.flatten = true → (∀ l ∈ ls, ∀ t, WF t → I t → t.actsFormed l = true →
      AllWanted C t l ∧ I (t.applyAll l)) → AllWanted C t ls.flatten
  | [], _, _, _, _, _ => trivial
  | l :: ls, t, w, i, hf, each => by
    rw [List.flatten_cons] at hf ⊢
    obtain ⟨f1, f2⟩ := formed_append hf
    obtain ⟨one, i'⟩ := each l List.mem_cons_self t w i f1
    exact AllWanted.append.2 ⟨one, flatten_wanted hl I ls _ (applyAll_wf hl w f1) i' f2 fun x mem =>
      each x (List.mem_cons_of_mem _ mem)⟩

/-- A value held in a root of the machine's own, each binding taking a part of
it. -/
theorem held_wanted (hl : StateLaws σ) {t : State σ} {h v n : String} {ty : σ.Ty} {ls : List (List (Act σ))} (w : WF t)
    (val : valueTy t v = some ty) (free : ∀ ty, C h ty)
    (each : ∀ l ∈ ls, ∃ name path x root ver u, l = [.read name h path, .declare x root name ver] ∧
      pathTy σ ty path = some u ∧ C root u ∧ root ≠ h)
    (hf : t.actsFormed (.declare h h v n :: ls.flatten) = true) : AllWanted C t (.declare h h v n :: ls.flatten) := by
  obtain ⟨f1, f2⟩ := formed_cons hf
  have w1 := perform_wf hl w f1
  have at1 : ∀ ty', (t.perform (.declare h h v n)).rootTyOf h = some ty' → ty' = ty := by
    intro ty' e
    have f := f1
    simp only [Act.formedIn, Bool.and_eq_true] at f
    have e := (rootTyOf_declare w (fresh_name f.1.1).new f.2 h).symm.trans e
    rw [ite_eq_left rfl] at e
    exact Option.some.inj (e.symm.trans val)
  refine ⟨fun r ty' g => ?_, flatten_wanted hl (fun s => ∀ ty', s.rootTyOf h = some ty' → ty' = ty) ls _ w1 at1 f2
    fun l mem s w i f => ?_⟩
  · obtain ⟨rfl, _⟩ := g
    exact free _
  obtain ⟨name, path, x, root, ver, u, rfl, hp, c, ne⟩ := each l mem
  obtain ⟨g1, g2⟩ := formed_cons f
  have g2 := formed_one g2
  obtain ⟨t', u', at', path', val'⟩ := value_read hl w g1
  have same := i t' at'
  subst same
  rw [hp] at path'
  cases path'
  have w2 := perform_wf hl w g1
  refine ⟨⟨fun _ _ g => g.elim, declare_wanted val' c⟩, fun ty' e => ?_⟩
  rcases rootTyOf_perform hl w2 g2 e with e | ⟨e, _⟩
  · rcases rootTyOf_perform hl w g1 e with e | e
    · exact i _ e
    · exact e.elim
  · exact absurd e.symm ne

/-! ## Bindings made after every value they take -/

/-- The act places a root of a wanted type, by the value the state has. -/
def Given (C : String → σ.Ty → Prop) (t : State σ) (a : Act σ) : Prop :=
  ∃ x root name ver ty, a = .declare x root name ver ∧ valueTy t name = some ty ∧ C root ty

theorem Given.keep {S T : State σ} {a : Act σ} (h : Given C S a) (kept : Keeps S T) : Given C T a := by
  obtain ⟨x, root, name, ver, ty, e, val, c⟩ := h
  exact ⟨x, root, name, ver, ty, e, kept.value val, c⟩

theorem takes_given (hl : StateLaws σ) (I : State σ → Prop) : ∀ (ps : List (Act σ × Act σ)) (t : State σ), WF t → I t →
    t.actsFormed (ps.map (·.1)) = true → (∀ p ∈ ps, ∀ t, WF t → I t → p.1.formedIn t = true →
      I (t.perform p.1) ∧ Given C (t.perform p.1) p.2) → ∀ p ∈ ps, Given C (t.applyAll (ps.map (·.1))) p.2
  | [], _, _, _, _, _ => fun _ mem => by cases mem
  | q :: ps, t, w, i, hf, each => fun p mem => by
    obtain ⟨f1, f2⟩ := formed_cons (a := q.1) (as := ps.map (·.1)) hf
    obtain ⟨i', given⟩ := each q List.mem_cons_self t w i f1
    have w1 := perform_wf hl w f1
    rcases List.mem_cons.1 mem with rfl | mem
    · have kept : Keeps (t.perform p.1) ((t.perform p.1).applyAll (ps.map (·.1))) := keeps_acts hl w1 f2
      exact given.keep kept
    · have rest := takes_given hl I ps (t.perform q.1) w1 i' f2 (fun x m => each x (List.mem_cons_of_mem _ m)) p mem
      exact rest

theorem declares_wanted (hl : StateLaws σ) : ∀ (ps : List (Act σ × Act σ)) (t : State σ), WF t →
    t.actsFormed (ps.map (·.2)) = true → (∀ p ∈ ps, Given C t p.2) → AllWanted C t (ps.map (·.2))
  | [], _, _, _, _ => trivial
  | q :: ps, t, w, hf, given => by
    obtain ⟨f1, f2⟩ := formed_cons (a := q.2) (as := ps.map (·.2)) hf
    have first : AllWanted C t [q.2] := by
      obtain ⟨x, root, name, ver, ty, e, val, c⟩ := given q List.mem_cons_self
      rw [e]
      exact declare_wanted val c
    exact ⟨first.1, declares_wanted hl ps (t.perform q.2) (perform_wf hl w f1) f2 fun p mem =>
      (given p (List.mem_cons_of_mem _ mem)).keep (keeps_act hl w f1)⟩

/-- Values are taken, acts follow that place no root, and then each value gets
its root: each is good where its take gives a value of the type its root
wants, whatever takes went before it. -/
theorem taken_wanted (hl : StateLaws σ) (I : State σ → Prop) {ps : List (Act σ × Act σ)} {mid : List (Act σ)}
    {t : State σ} (w : WF t) (i : I t) (quiet : Rootless (ps.map (·.1))) (quiet' : Rootless mid)
    (each : ∀ p ∈ ps, ∀ t, WF t → I t → p.1.formedIn t = true → I (t.perform p.1) ∧ Given C (t.perform p.1) p.2)
    (hf : t.actsFormed (ps.map (·.1) ++ mid ++ ps.map (·.2)) = true) :
    AllWanted C t (ps.map (·.1) ++ mid ++ ps.map (·.2)) := by
  obtain ⟨before, f3⟩ := formed_append hf
  obtain ⟨f1, f2⟩ := formed_append before
  have given := takes_given hl I ps t w i f1 each
  refine AllWanted.append.2 ⟨silent_wanted (rootless_silent (rootless_append quiet quiet')),
    declares_wanted hl ps _ (applyAll_wf hl w before) f3 fun p mem => ?_⟩
  rw [applyAll_append]
  exact (given p mem).keep (keeps_acts hl (applyAll_wf hl w f1) f2)

theorem takes_rootless {ps : List (Act σ × Act σ)} (h : ∀ p ∈ ps, Formed.rooting p.1 = false) :
    Rootless (ps.map (·.1)) := fun a mem => by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 mem
  exact h p hp

theorem declares_plain {ps : List (Act σ × Act σ)} (h : ∀ p ∈ ps, ∃ x root name ver, p.2 = .declare x root name ver) :
    Plain (ps.map (·.2)) := fun a mem => by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 mem
  obtain ⟨x, root, name, ver, e⟩ := h p hp
  show Formed.lets p.2 = false
  rw [e]
  rfl

/-- Each binding takes a part of the value a root of the machine's own holds. -/
theorem held_taken (hl : StateLaws σ) {t : State σ} {h v n : String} {ty : σ.Ty} {ps : List (Act σ × Act σ)}
    {mid : List (Act σ)} (w : WF t) (val : valueTy t v = some ty) (free : ∀ ty, C h ty) (quiet : Rootless mid)
    (each : ∀ p ∈ ps, ∃ name path x root ver u, p = (.read name h path, .declare x root name ver) ∧
      pathTy σ ty path = some u ∧ C root u)
    (hf : t.actsFormed (.declare h h v n :: (ps.map (·.1) ++ mid ++ ps.map (·.2))) = true) :
    AllWanted C t (.declare h h v n :: (ps.map (·.1) ++ mid ++ ps.map (·.2))) := by
  obtain ⟨f1, f2⟩ := formed_cons hf
  have w1 := perform_wf hl w f1
  have at1 : ∀ ty', (t.perform (.declare h h v n)).rootTyOf h = some ty' → ty' = ty := by
    intro ty' e
    have f := f1
    simp only [Act.formedIn, Bool.and_eq_true] at f
    have e := (rootTyOf_declare w (fresh_name f.1.1).new f.2 h).symm.trans e
    rw [ite_eq_left rfl] at e
    exact Option.some.inj (e.symm.trans val)
  refine ⟨fun r ty' g => ?_, taken_wanted hl (fun s => ∀ ty', s.rootTyOf h = some ty' → ty' = ty) w1 at1
    (takes_rootless fun p mem => ?_) quiet (fun p mem s w i f => ?_) f2⟩
  · obtain ⟨rfl, _⟩ := g
    exact free _
  · obtain ⟨name, path, x, root, ver, u, rfl, _⟩ := each p mem
    rfl
  · obtain ⟨name, path, x, root, ver, u, rfl, hp, c⟩ := each p mem
    have f : (Act.read name h path : Act σ).formedIn s = true := f
    obtain ⟨t', u', at', path', val'⟩ := value_read hl w f
    cases i t' at'
    rw [hp] at path'
    cases path'
    refine ⟨fun ty' e => ?_, x, root, name, ver, u, rfl, val', c⟩
    rcases rootTyOf_perform hl w f e with e | e
    · exact i _ e
    · exact False.elim e

/-- Each binding takes a part of the place the acts before evaluated. -/
theorem placed_wanted (hl : StateLaws σ) {rd : ActReads σ} {B : String → Option σ.Ty} {fuel : Nat} {name : String}
    {pl : Tree} {as : List (Act σ)} {q : PlaceAt} (hp : placeActs rd name fuel pl = some (as, q)) {st S : State σ}
    (w : WF st) (formed : st.actsFormed as = true) (rooted : ∀ t, WF t → Typed W t → Rooted rd B t)
    (typed : Typed W st) (w' : WF S) (after : Keeps (st.applyAll as) S) (typed' : Typed W S)
    {ps : List (Act σ × Act σ)} {mid : List (Act σ)} (quiet : Rootless mid)
    (each : ∀ p ∈ ps, ∃ name' take more x root ver o v, p = (take, .declare x root name' ver) ∧
      ({ q with path := q.path ++ more } : PlaceAt).reading name' = some take ∧ State.startsAtOffset more = false ∧
      PlaceTyped rd B pl (some o) ∧ pathTy σ o more = some v ∧ C root v)
    (hf : S.actsFormed (ps.map (·.1) ++ mid ++ ps.map (·.2)) = true) :
    AllWanted C S (ps.map (·.1) ++ mid ++ ps.map (·.2)) := by
  refine taken_wanted hl (fun s => Typed W s ∧ Keeps (st.applyAll as) s) w' ⟨typed', after⟩
    (takes_rootless fun p mem => ?_) quiet (fun p mem s w1 i f => ?_) hf
  · obtain ⟨name', take, more, x, root, ver, o, v, rfl, read, _⟩ := each p mem
    exact Formed.reading_rootless _ _ _ read
  · obtain ⟨name', take, more, x, root, ver, o, v, rfl, read, part, types, path, c⟩ := each p mem
    have f : take.formedIn s = true := f
    obtain ⟨u, v', eo, pv, val⟩ := place_below hl hp w formed (rooted st w typed) w1 i.2 (rooted s w1 i.1) part read f types
    cases eo
    rw [path] at pv
    cases pv
    have still : Formed.rooting take = false := Formed.reading_rootless _ _ _ read
    have one : s.actsFormed [take] = true := by
      show (take.formedIn s && true) = true
      rw [Bool.and_true]
      exact f
    exact ⟨⟨Typed.applyAll hl w1 one (silent_wanted (rootless_silent (rootless_one still))) i.1,
      i.2.trans (keeps_act hl w1 f)⟩, x, root, name', ver, _, rfl, val, c⟩

/-- Each binding is a reference the acts form. -/
theorem formed_wanted (hl : StateLaws σ) {t : State σ} {ps : List (Act σ × Act σ)} {mid : List (Act σ)} (w : WF t)
    (quiet : Rootless mid) (each : ∀ p ∈ ps, ∃ name take x root ver v, p = (take, .declare x root name ver) ∧
      (∃ r path, take = .form name r path v none ∨ take = .refPart name r path v) ∧ C root v)
    (hf : t.actsFormed (ps.map (·.1) ++ mid ++ ps.map (·.2)) = true) :
    AllWanted C t (ps.map (·.1) ++ mid ++ ps.map (·.2)) := by
  refine taken_wanted hl (fun _ => True) w trivial (takes_rootless fun p mem => ?_) quiet
    (fun p mem s w1 _ f => ⟨trivial, ?_⟩) hf
  · obtain ⟨name, take, x, root, ver, v, rfl, ⟨r, path, rfl | rfl⟩, _⟩ := each p mem <;> rfl
  · obtain ⟨name, take, x, root, ver, v, rfl, ⟨r, path, rfl | rfl⟩, c⟩ := each p mem
    · exact ⟨x, root, name, ver, v, rfl, value_form f, c⟩
    · exact ⟨x, root, name, ver, v, rfl, value_refPart f, c⟩

/-! ## The place an evaluation reads -/

/-- A place with a known root that is reached through a reference steps to the
referent of its base. -/
theorem through_step {rd : ActReads σ} {fuel : Nat} {name : String} {pl : Tree} {as : List (Act σ)} {q : PlaceAt}
    (h : placeActs rd name fuel pl = some (as, q)) {root ref : String} (hr : q.root = some root)
    (ht : q.through = some ref) : pl.kids.tail.any isReferentStep = true := by
  cases fuel with
  | zero =>
    unfold placeActs at h
    cases h
  | succ fuel =>
    unfold placeActs at h
    split at h
    · next x steps hk =>
      obtain ⟨r, _, h⟩ := Option.bind_eq_some_iff.1 h
      dsimp only at h
      split at h
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
        cases h
        cases hr
      · split at h
        · next s rest _ _ =>
          split at h
          · next step =>
            rw [hk]
            show (s :: rest).any isReferentStep = true
            rw [List.any_cons, step, Bool.true_or]
          · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.1 h
            cases h
            cases ht
        · cases h
          cases ht
    · cases h

/-- Whether an act is a write of a root. -/
def writesRoot : Act σ → Bool
  | .write .. => true
  | _ => false

/-- An evaluation that is no `move` ends with no write. -/
def EndsStill (acts : List (Act σ)) : Prop := ∃ pre a, acts = pre ++ [a] ∧ writesRoot a = false

/-- The name of the value an atom's producing action gives. For a
range the second name belongs to the length, not the atom. -/
def atomResult : Act σ → Option String
  | .lit x .. | .read x .. | .readThrough x .. | .measureAt x .. | .measureThrough x ..
  | .lengthOf x .. | .form x _ _ _ none | .refPart x .. | .formRange x .. | .slice x .. | .entries x .. => some x
  | _ => none

def EndsGiving (acts : List (Act σ)) (name : String) : Prop :=
  ∃ pre a, acts = pre ++ [a] ∧ atomResult a = some name

theorem EndsGiving.still {acts : List (Act σ)} {name : String} (h : EndsGiving acts name) :
    EndsStill acts := by
  obtain ⟨pre, a, eq, result⟩ := h
  refine ⟨pre, a, eq, ?_⟩
  cases a <;> first | rfl | cases result

theorem run_result {rd : ActReads σ} {fuel : Nat} {name : String} {run : RunBorrow} {e : Tree} {x : List (Act σ) × RunSource}
    (h : runActs rd name fuel run e = some x) : EndsGiving x.1 name := by
  cases fuel with
  | zero =>
    unfold runActs at h
    cases h
  | succ fuel =>
    unfold runActs at h
    obtain ⟨⟨as, q⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨ls, lo⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨us, hi⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ty, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨from_, _, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    split at h
    · obtain ⟨_, made, h⟩ := Option.bind_eq_some_iff.1 h
      cases made
      cases h
      exact ⟨_, _, rfl, rfl⟩
    · split at h
      · obtain ⟨_, made, h⟩ := Option.bind_eq_some_iff.1 h
        cases made
        cases h
        exact ⟨_, _, rfl, rfl⟩
      · obtain ⟨_, made, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨baseTy, _, made⟩ := Option.map_eq_some_iff.1 made
        cases made
        cases h
        exact ⟨as ++ ls ++ us ++ [_], _, List.append_cons _ _ _, rfl⟩
    · obtain ⟨_, made, _⟩ := Option.bind_eq_some_iff.1 h
      cases made

theorem measure_result {rd : ActReads σ} {fuel : Nat} {name : String} {pl b : Tree} {how : MeasureRead}
    {acts : List (Act σ)} (h : measureActs rd name fuel pl b how = some acts) : EndsGiving acts name := by
  cases fuel with
  | zero =>
    unfold measureActs at h
    cases h
  | succ fuel =>
    have last : ∀ (o : Option (List (Act σ))), o = some acts → (∀ y, o = some y → EndsGiving y name) → EndsGiving acts name :=
      fun _ e all => all _ e
    refine last _ h ?_
    intro y e
    cases how <;> unfold measureActs at e
    all_goals first
      | (split at e
         · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 e
           cases e
           exact ⟨_, _, rfl, rfl⟩
         · split at e
           · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 e
             cases e
             exact ⟨_, _, rfl, rfl⟩
           · obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
             obtain ⟨_, e⟩ := guarded e
             obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
             cases e
             exact ⟨_, _, rfl, rfl⟩)
      | (obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
         obtain ⟨⟨_, q⟩, _, e⟩ := Option.bind_eq_some_iff.1 e
         dsimp only at e
         split at e
         · cases e
           exact ⟨_, _, rfl, rfl⟩
         · obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
           cases e
           exact ⟨_, _, rfl, rfl⟩)

theorem reading_still {q : PlaceAt} {name : String} {a : Act σ} (h : q.reading name = some a) : writesRoot a = false := by
  unfold PlaceAt.reading at h
  split at h
  · cases h
    rfl
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
    rfl

theorem selecting_result {rd : ActReads σ} {name : String} {m set e : Tree} {as bs acts : List (Act σ)} {p q : PlaceAt}
    (h : selectingActs rd name m set e as p bs q = some acts) : EndsGiving acts name := by
  unfold selectingActs at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  exact ⟨_, _, List.append_cons _ _ _, rfl⟩

theorem reading_result {q : PlaceAt} {name : String} {a : Act σ} (h : q.reading name = some a) : atomResult a = some name := by
  unfold PlaceAt.reading at h
  split at h
  · cases h
    rfl
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
    rfl

theorem atom_named {rd : ActReads σ} {fuel : Nat} {name : String} {a : Tree} {x : List (Act σ) × String}
    (h : atomActs rd name fuel a = some x) (no : ∀ w pl, a.kids ≠ [.leaf w, pl]) : x.2 = name ∧ EndsGiving x.1 x.2 := by
  cases fuel with
  | zero =>
    unfold atomActs at h
    cases h
  | succ fuel =>
    unfold atomActs at h
    split at h
    · split at h
      · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 h
        cases e
        exact ⟨rfl, [], _, rfl, rfl⟩
      · cases h
    · split at h
      · obtain ⟨y, made, e⟩ := Option.map_eq_some_iff.1 h
        cases e
        exact ⟨rfl, run_result made⟩
      split at h
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨_, made, h⟩ := Option.bind_eq_some_iff.1 h
        cases h
        exact ⟨rfl, selecting_result made⟩
      · obtain ⟨⟨as, q⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
        dsimp only at h
        split at h
        · obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.1 h
          cases h
          have pair (a b : Act σ) : as ++ [a,b] = as ++ [a] ++ [b] := by simp
          unfold descriptorActs
          rw [pair]
          exact ⟨rfl,_,_,rfl,rfl⟩
        ·
          unfold PlaceAt.forming at h
          split at h
          · obtain ⟨_, made, h⟩ := Option.bind_eq_some_iff.1 h
            cases made
            cases h
            exact ⟨rfl, _, _, rfl, rfl⟩
          · obtain ⟨_, made, h⟩ := Option.bind_eq_some_iff.1 h
            obtain ⟨_, _, made⟩ := Option.map_eq_some_iff.1 made
            cases made
            cases h
            exact ⟨rfl, _, _, rfl, rfl⟩
    · cases h
    · next w pl hk => exact absurd hk (no _ _)
    · split at h
      · obtain ⟨y, made, e⟩ := Option.map_eq_some_iff.1 h
        cases e
        exact ⟨rfl, measure_result made⟩
      · obtain ⟨⟨_, q⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨_, read, h⟩ := Option.bind_eq_some_iff.1 h
        cases h
        exact ⟨rfl, _, _, rfl, reading_result read⟩
    · cases h

theorem atom_ends {rd : ActReads σ} {fuel : Nat} {name : String} {a : Tree} {x : List (Act σ) × String}
    (h : atomActs rd name fuel a = some x) (no : ∀ w pl, a.kids ≠ [.leaf w, pl]) : EndsStill x.1 :=
  (atom_named h no).2.still

theorem expr_ends {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ} {fuel : Nat}
    {name v : String} {e : Tree} {acts : List (Act σ)} (h : exprActs prm sp src rd σ.truth fuel name e = some (acts, v))
    (no : ∀ w pl, e.kids ≠ [.node "atom" [.leaf w, pl]]) : EndsStill acts := by
  unfold exprActs at h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact ⟨_, _, rfl, rfl⟩
  · next ak hk =>
    refine atom_ends h fun w pl e => no w pl ?_
    rw [hk]
    have e : ak = [.leaf w, pl] := e
    rw [e]
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact ⟨_, _, rfl, rfl⟩
  · split at h
    · split at h
      · cases h
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
        cases h
        exact ⟨_, _, rfl, rfl⟩
    · obtain ⟨⟨one, two⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
      unfold exchangeActs at h
      obtain ⟨⟨as, _⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨bs, _⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨ty, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨a, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨c, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨d, _, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      exact ⟨as ++ bs ++ [a, b, c, d], .lit name .unit ty,
        (List.append_assoc (as ++ bs) [a, b, c, d] [.lit name .unit ty]).symm, rfl⟩
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      exact ⟨[], _, rfl, rfl⟩
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      exact ⟨_, _, rfl, rfl⟩
    · cases h
  · cases h

/-- The last act of a scrutinee's evaluation is taken after the payloads' reads
where it is a write. -/
theorem cut_last (acts : List (Act σ)) (after : List (Act σ))
    (e : after = (acts.drop (acts.length - 1)).filter writesRoot) :
    (after = [] ∧ acts.take (acts.length - after.length) = acts) ∨
      ∃ pre a, acts = pre ++ [a] ∧ writesRoot a = true ∧ after = [a] ∧ acts.take (acts.length - after.length) = pre := by
  rcases List.eq_nil_or_concat acts with rfl | ⟨pre, a, made⟩
  · subst e
    exact .inl ⟨rfl, rfl⟩
  · rw [List.concat_eq_append] at made
    subst made
    have last : (pre ++ [a]).drop ((pre ++ [a]).length - 1) = [a] := by simp
    rw [last] at e
    cases is : writesRoot a with
    | false =>
      have none_ : after = [] := by rw [e]; simp [is]
      rw [none_]
      exact .inl ⟨rfl, List.take_length⟩
    | true =>
      have one : after = [a] := by rw [e]; simp [is]
      rw [one]
      exact .inr ⟨pre, a, rfl, is, rfl, by simp⟩

end Kernel.DescribeProof.RootTypes

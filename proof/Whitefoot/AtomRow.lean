module

public import Whitefoot.AtomTold

/-!
# A row that evaluates an atom (GRAM-13, PAR-1)

`atom_told` is the result that `AtomTold` prepares: every access of the row of
an atom is told by the accesses listed of it. Where the list names the place,
the row reads what the walk of the place reads (`place_seen`); for a borrow of a
run the walk goes to the base, and the endpoints are read after it (`run_told`).
-/

@[expose] public section


namespace Kernel.RowRuns

open PlaceWalk CallProof
open FormedRows (AtomShape PlaceShape StepShape)

/-- What the reading of types owes of a place that the list of accesses names:
the steps of the row and those of the reading agree, and the place ends in no
measure, no key set and no descriptor. -/
structure Plain (c : FnReads) (p : SPos) (entry : Bool) (t : Tree) : Prop where
  agree : PlaceWalk.PlaceAgrees c p t
  last : ∀ target r, c.readFrom p t target entry = some r → measured? c.prm c.src t = none ∧
    entriesBorrow? (c.prm.key c.src) t = none ∧ descriptorBorrow? (c.prm.storage c.src) t = none

/-! ## The offsets of a place -/

section Offsets

variable {N : Place → Place} {O : Place → Prop} {W : Store → Prop} {x : MemberCtx} {p : SPos} {act : ActId}
  {now : String → Option TargetPlace}
  {L : List (FootAccess SitePlace)} {entry : Bool} {n : Nat}

theorem offset_told {a : Tree} {o : SiteOffset} (is : x.offsetOf p entry a = some o) (atom : a.prod = "atom") {m : Nat}
    (sub : ∀ u ∈ x.treeAccesses p m entry a, u ∈ L) :
    AnyWrite L ∨ ∀ d s, Names act [o] d → ToldBy W N O x p act now L ⟨false, d, s⟩ := by
  cases m with
  | zero => exact .inl (.of_zero sub)
  | succ m =>
    right
    rintro d s ⟨r, here, mem, rfl⟩
    cases List.mem_singleton.mp mem
    obtain ⟨y, found, _⟩ := offset_based is atom
    exact .binding r y found .read (fun no => by cases no) (sub _ (offset_listed is atom m)) rfl

/-- Each offset that the reading gives a step of the place is told. -/
def StepsTold (W : Store → Prop) (N : Place → Place) (O : Place → Prop) (x : MemberCtx) (p : SPos) (act : ActId)
    (now : String → Option TargetPlace) (L : List (FootAccess SitePlace)) (entry : Bool) (t : Tree) : Prop :=
  ∀ s ∈ t.kids.drop 1, ∀ a o, Offset s a → x.offsetOf p entry a = some o →
    ∀ d s', Names act [o] d → ToldBy W N O x p act now L ⟨false, d, s'⟩

theorem steps_told {t : Tree} (place : PlaceShape t) (sub : ∀ u ∈ visits x p n entry t.kids, u ∈ L)
    (none_ : ¬ AnyWrite L) : StepsTold W N O x p act now L entry t := by
  intro s mem a o offset is
  have by_ : Evaluates s a := by
    cases offset with
    | index kids => exact .index kids
    | low ends => exact .low ends
    | high ends => exact .high ends
  rcases offset_atom place sub (List.mem_of_mem_drop mem) by_ with no | ⟨atom, any | ⟨m, listed⟩⟩
  · unfold FnReads.offsetOf at is
    rw [no] at is
    cases is
  · exact (none_ any).elim
  · exact (offset_told is (atom_node atom) listed).resolve_left none_

theorem through_listed {t : Tree} {b : String} (by_ : through? x.f p t = some b) :
    ∃ y : Tok, List.lookup y.text (scopeAt x.f p) = some b ∧
      x.access p .read (whole x.toFnReads b) ∈ x.throughRead p t := by
  unfold through? at by_
  split at by_
  · rename_i y s rest kids
    split at by_
    · rename_i step
      refine ⟨y, by_, ?_⟩
      unfold MemberCtx.throughRead
      rw [kids]
      simp only [step, ite_true, by_]
      exact List.mem_singleton_self _
    · cases by_
  · cases by_

theorem through_more {b t : Tree} {more : List Tree} (kids : t.kids = b.kids ++ more) :
    ∀ u ∈ x.throughRead p b, u ∈ x.throughRead p t := by
  intro u mem
  unfold MemberCtx.throughRead at mem
  split at mem
  · rename_i y s rest is
    unfold MemberCtx.throughRead
    rw [kids, is]
    exact mem
  · cases mem

/-- **The reads of a place are told**, where the list names the place. -/
theorem place_seen {Q : Type} {s : Store} {t : Tree} {target : Option TargetPlace} {r : ResolvedPlace}
    (read : x.readFrom p t target entry = some r) (agree : PlaceWalk.PlaceAgrees x.toFnReads p t)
    (unkeyed : ∀ y b es keys, through? x.f p t = some y →
      s.get? (N (Place.binding act y)) = some (.range b es keys) → b.keyed = false)
    (steps : StepsTold W N O x p act now L entry t) (through : ∀ u ∈ x.throughRead p t, u ∈ L) {fuel : Nat}
    {k : KeyedPlace → Row Q}
    (go : PlaceWalk.Goes (fun d => s.get? (N d)) (withPlace x.prm x.src act (scopeAt x.f p) fuel t k)) :
    ∃ kp ps, Seen (fun d => s.get? (N d)) (withPlace x.prm x.src act (scopeAt x.f p) fuel t k) ps (k kp) ∧
      (∀ d ∈ ps, ToldBy W N O x p act now L ⟨false, d, s⟩) ∧
      Nonempty (Selected (fun d => s.get? (N d)) x.toFnReads p act t target r kp.place) := by
  obtain ⟨start, from_, first, next, begins, before, kp, ps, added, os, nums, ds, F⟩ := place_walk read agree unkeyed go
  refine ⟨kp, first ++ ps, before.trans F.seen, ?_,
    ⟨{ start, from_, first, added, os, ks := nums, ds, begins, adds := F.adds, count := F.count,
       values := F.values, walk := F.walk }⟩⟩
  intro d mem
  rcases List.mem_append.mp mem with holder | offset
  · cases begins with
    | direct => cases holder
    | referent b q ty h' x' by_ is got' held =>
      obtain ⟨y, found, listed⟩ := through_listed by_
      exact .binding b y found .read (fun no => by cases no) (through _ listed) (List.mem_singleton.mp holder)
  · obtain ⟨b, here, value, is⟩ := F.reads d offset
    obtain ⟨os', eq, each⟩ := read_offsets begins read
    have same : os = os' := List.append_cancel_left (F.adds.offsets.symm.trans eq)
    subst same
    obtain ⟨e, step, a, offset, of⟩ := each _ value
    exact steps e step a _ offset of d s ⟨b, here, List.mem_singleton_self _, is⟩

end Offsets

theorem any_some {A : Type} {o : Option A} {f : A → Bool} (h : o.any f = true) : ∃ z, o = some z ∧ f z = true := by
  cases o with
  | none => cases h
  | some z => exact ⟨z, rfl, h⟩

/-! ## The steps before a run -/

section Runs

variable {c : FnReads} {p : SPos} {entry : Bool}

/-- The reading resolves no referent step after the first. -/
theorem no_referent {e : Tree} (referent : isReferentStep e = true) : ∀ (ss : List Tree) (q r : ResolvedPlace),
    e ∈ ss → c.selectSteps p entry q ss = some r → False := by
  obtain ⟨o, leaf⟩ : ∃ o, e.kids = [.leaf o] := by
    unfold isReferentStep at referent
    split at referent
    · exact ⟨_, by assumption⟩
    · cases referent
  intro ss
  induction ss with
  | nil => exact fun _ _ mem => nomatch mem
  | cons s rest ih =>
    intro q r mem read
    have later : ∀ q', c.selectSteps p entry q' rest = some r → e ∈ rest → False := fun q' h m => ih q' r m h
    rw [FnReads.selectSteps] at read
    rcases List.mem_cons.mp mem with rfl | mem
    · split at read
      · rename_i kids
        rw [leaf] at kids
        cases kids
      · rename_i kids
        rw [leaf] at kids
        cases kids
      · have no : rangeEnds? e = none := by
          unfold rangeEnds?
          rw [leaf]
        rw [no] at read
        split at read
        · rename_i is
          cases is
        · cases read
    · split at read
      · obtain ⟨_, _, more⟩ := Option.bind_eq_some_iff.mp read
        exact later _ more mem
      · split at read
        · exact later _ read mem
        · cases read
      · split at read
        · split at read
          · exact later _ read mem
          · cases read
        · cases read

theorem agrees_take {last : Tree} : ∀ (ss : List Tree) (ty : Option MT), Agrees c ty (ss ++ [last]) → Agrees c ty ss := by
  intro ss
  induction ss with
  | nil =>
    intro ty _
    rw [Agrees]
    trivial
  | cons s rest ih =>
    intro ty agree
    rw [List.cons_append, Agrees] at agree
    rw [Agrees]
    obtain ⟨named, index, range⟩ := agree
    exact ⟨fun o y i ty' kids is => ⟨(named o y i ty' kids is).1, ih _ (named o y i ty' kids is).2⟩,
      fun o a o' e kids is => ⟨(index o a o' e kids is).1, (index o a o' e kids is).2.1, ih _ (index o a o' e kids is).2.2⟩,
      fun ends run is of => ⟨(range ends run is of).1, ih _ (range ends run is of).2⟩⟩

/-- A resolved place that ends in a run: its base is resolved, the endpoints are
offsets, and the slots are those of the offsets. -/
theorem run_split {last lo hi : Tree} (ends : rangeEnds? last = some (lo, hi)) : ∀ (ss : List Tree) (q r : ResolvedPlace),
    Agrees c q.ty (ss ++ [last]) → c.selectSteps p entry q (ss ++ [last]) = some r →
    (∃ q', c.selectSteps p entry q ss = some q') ∧ (∃ l, c.offsetOf p entry lo = some l) ∧
      (∃ h, c.offsetOf p entry hi = some h) ∧
      ∀ sub, c.prm.subscript c.src last = some sub → sub = directSubscript := by
  intro ss
  induction ss with
  | nil =>
    intro q r agree read
    rw [List.nil_append, Agrees] at agree
    rw [List.nil_append, FnReads.selectSteps] at read
    refine ⟨⟨q, by rw [FnReads.selectSteps]⟩, ?_⟩
    split at read
    · rename_i kids
      unfold rangeEnds? at ends
      rw [kids] at ends
      simp at ends
    · rename_i kids
      unfold rangeEnds? at ends
      rw [kids] at ends
      simp [Tree.prod] at ends
    · rw [ends] at read
      split at read
      · rename_i run lo' hi' slice is
        cases is
        split at read
        · rename_i l h low high
          exact ⟨⟨l, low⟩, ⟨h, high⟩, (agree.2.2 _ run ends slice).1⟩
        · cases read
      · cases read
  | cons s rest ih =>
    intro q r agree read
    rw [List.cons_append, Agrees] at agree
    rw [List.cons_append, FnReads.selectSteps] at read
    obtain ⟨named, index, range⟩ := agree
    split at read
    · rename_i o y kids
      obtain ⟨⟨i, ty'⟩, field, more⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨⟨q', first⟩, tail⟩ := ih _ _ (named o y i ty' kids field).2 more
      refine ⟨⟨q', ?_⟩, tail⟩
      rw [FnReads.selectSteps]
      simp only [kids]
      exact Option.bind_eq_some_iff.mpr ⟨_, field, first⟩
    · rename_i o a o' kids
      split at read
      · rename_i e of elem offset
        obtain ⟨⟨q', first⟩, tail⟩ := ih _ _ (index o a o' e kids elem).2.2 read
        refine ⟨⟨q', ?_⟩, tail⟩
        rw [FnReads.selectSteps]
        simp only [kids, elem, offset]
        exact first
      · cases read
    · rename_i no one
      split at read
      · rename_i run lo' hi' slice is
        split at read
        · rename_i l h low high
          obtain ⟨⟨q', first⟩, tail⟩ := ih _ _ (range _ run is slice).2 read
          refine ⟨⟨q', ?_⟩, tail⟩
          rw [FnReads.selectSteps]
          split
          · rename_i kids
            exact (no _ _ kids).elim
          · rename_i kids
            exact (one _ _ _ kids).elim
          · simp only [slice, is, low, high]
            exact first
        · cases read
      · cases read

end Runs

/-! ## The row of an atom -/

section Atom

variable {Q : Type} {I : Store → Prop} {N : Place → Place} {O : Place → Prop}
  {W : Store → Prop} {V : Held → Held} {x : MemberCtx}
  {p : SPos} {act : ActId}
  {now : String → Option TargetPlace} {L : List (FootAccess SitePlace)} {entry : Bool} {R : Row Q → Store → Prop}
  {s : Store}

/-- An atom that gives an offset makes the read told of it. -/
theorem offset_follows {a : Tree} {o : SiteOffset} (is : x.offsetOf p entry a = some o)
    (told : ∀ d s, Names act [o] d → ToldBy W N O x p act now L ⟨false, d, s⟩) {fuel : Nat} {k : Held → Row Q}
    (next : ∀ h, Follows I N V (ToldBy W N O x p act now L) (k h) s R) :
    Follows I N V (ToldBy W N O x p act now L) (withAtom x.prm x.src act (scopeAt x.f p) fuel a k) s R := by
  refine .goes fun go => ?_
  obtain ⟨h, ps, seen, _, _, names⟩ := atom_seen is go
  exact .seen seen (fun d mem => told d s (names d mem)) (next h)

/-- A run of elements whose slots are their offsets is formed of no read. -/
theorem follows_direct {P : Act → Prop} {sub? : Option Subscript} (direct : ∀ sub, sub? = some sub → sub = directSubscript)
    {base lo hi : Held} {k : Held → Row Q} (next : ∀ h, Follows I N V P (k h) s R) :
    Follows I N V P (withRun sub? base lo hi k) s R := by
  have no : ∀ sub, sub? = some sub → sub.reads = false := fun sub is => by
    rw [direct sub is]
    rfl
  unfold withRun
  repeat' first
    | exact .stop
    | exact next _
    | (rename_i reads; rw [no _ rfl] at reads; exact absurd reads (by decide))
    | split

/-- What the walk of a place needs of the references it goes through: `now` is
among what the reading gives each, and none that the reading resolves names
selected entries of a map, in any store where `I` holds. -/
structure Given (I : Store → Prop) (N : Place → Place) (x : MemberCtx) (p : SPos) (act : ActId) (entry : Bool)
    (now : String → Option TargetPlace) : Prop where
  among : ∀ t b, through? x.f p t = some b → now b ∈ x.targetsAt (p, 0) b
  unkeyed : ∀ s, I s → ∀ t target r y b es keys, x.readFrom p t target entry = some r → through? x.f p t = some y →
    s.get? (N (Place.binding act y)) = some (.range b es keys) → b.keyed = false
  keep : ∀ s d t, I s → s.put (N d) none = some t → I t

theorem run_told {t : Tree} {run : RunBorrow} (is : runBorrow? t = some run) {target : Option TargetPlace}
    {r : ResolvedPlace} (given : Given I N x p act entry now) (read : x.readFrom p t target entry = some r)
    (agree : PlaceWalk.PlaceAgrees x.toFnReads p t) (steps : StepsTold W N O x p act now L entry t)
    (through : ∀ u ∈ x.throughRead p t, u ∈ L) {fuel : Nat} {k : Held → Row Q}
    (next : ∀ h, Follows I N V (ToldBy W N O x p act now L) (k h) s R) :
    Follows I N V (ToldBy W N O x p act now L) (withRunOf x.prm x.src act (scopeAt x.f p) fuel run k) s R := by
  cases fuel with
  | zero =>
    rw [withRunOf]
    exact .stop
  | succ n =>
    obtain ⟨_, last, mem, ends, step⟩ := run_trees is
    unfold runBorrow? at is
    obtain ⟨last', at_, is⟩ := Option.bind_eq_some_iff.mp is
    obtain ⟨above, kids⟩ := List.getLast?_eq_some_iff.mp at_
    split at is
    · rename_i o lo rest shape
      obtain ⟨tail, found, is⟩ := Option.bind_eq_some_iff.mp is
      split at is
      · rename_i b₀ hi
        have whole_ : rangeEnds? last' = some (lo, hi) := by
          unfold rangeEnds?
          rw [shape]
          dsimp only
          rw [found]
        rw [kids, List.dropLast_concat] at is
        -- The endpoints, once the base is known.
        have tail_ : ∀ {ss : List Tree} {q : ResolvedPlace}, last' ∈ t.kids.drop 1 →
            Agrees x.toFnReads q.ty (ss ++ [last']) → x.selectSteps p entry q (ss ++ [last']) = some r →
            ∀ base, Follows I N V (ToldBy W N O x p act now L)
              (withAtom x.prm x.src act (scopeAt x.f p) n lo fun lo =>
                withAtom x.prm x.src act (scopeAt x.f p) n hi fun hi =>
                  withRun (x.prm.subscript x.src last') base lo hi k) s R := by
          intro ss q mem agree read base
          obtain ⟨_, ⟨l, low⟩, ⟨h, high⟩, direct⟩ := run_split whole_ ss q r agree read
          exact offset_follows low (steps _ mem _ _ (.low whole_) low) fun _ =>
            offset_follows high (steps _ mem _ _ (.high whole_) high) fun _ => follows_direct direct next
        unfold FnReads.readFrom at read
        split at read
        · rename_i y ss begin_
          obtain ⟨b, scope, read⟩ := Option.bind_eq_some_iff.mp read
          have said := agree y ss b begin_ scope
          rw [kids] at begin_
          cases above with
          | nil =>
            cases begin_
            cases shape
          | cons first above =>
            rw [List.cons_append] at begin_
            obtain ⟨rfl, rfl⟩ := List.cons.inj begin_
            have at_last : last' ∈ t.kids.drop 1 := by
              rw [kids]
              exact List.mem_append_right _ (List.mem_singleton_self _)
            have plain_ : isReferentStep last' = false := by
              unfold isReferentStep
              rw [shape]
            have single : ∀ {prod : String} {k' : KeyedPlace → Row Q},
                Follows I N V (ToldBy W N O x p act now L) (k' { place := Place.binding act b }) s R →
                Follows I N V (ToldBy W N O x p act now L)
                  (withPlace x.prm x.src act (scopeAt x.f p) n (.node prod [.node "pbase" [.leaf y]]) k') s R :=
              fun h => follows_whole rfl scope h
            cases above with
            | nil =>
              cases is
              rw [withRunOf]
              dsimp only [List.nil_append] at read said
              rw [ite_eq_right (by rw [plain_]; decide)] at read said
              simp only [List.drop_succ_cons, List.drop_zero, List.getLast?_nil, Option.any_none, Bool.false_eq_true,
                ↓reduceIte, Option.getD_none, Option.isSome_none]
              refine single ?_
              rw [withRunBase, ite_eq_right (by decide)]
              split at read
              · cases read
              · cases read
              · exact tail_ (ss := []) at_last said read _
            | cons e above =>
              dsimp only [List.cons_append] at read said
              by_cases referent : isReferentStep e = true
              · rw [ite_eq_left referent] at read said
                obtain ⟨q, to, read⟩ := Option.bind_eq_some_iff.mp read
                have by_ : through? x.f p t = some b := by
                  unfold through?
                  rw [kids]
                  simp [referent, scope]
                cases is
                rw [withRunOf]
                cases above with
                | nil =>
                  simp only [List.drop_succ_cons, List.drop_zero, List.getLast?_singleton, Option.any_some, referent,
                    ↓reduceIte, Option.getD_some, Option.isSome_some, List.dropLast_cons_cons, List.dropLast_singleton]
                  refine single ?_
                  rw [withRunBase, ite_eq_left rfl]
                  obtain ⟨y', found', listed⟩ := through_listed by_
                  exact .read (.binding b y' found' .read (fun no => by cases no) (through _ listed) rfl) fun _ _ =>
                    tail_ (ss := []) at_last said read _
                | cons e' above =>
                  have no : ((e' :: above).getLast?.any isReferentStep) = false := by
                    rw [Bool.eq_false_iff]
                    intro yes
                    obtain ⟨z, is_, ref⟩ := any_some yes
                    exact no_referent ref _ _ _ (List.mem_append_left _ (List.mem_of_getLast? is_)) read
                  have same : (((Tree.node "pbase" [.leaf y] :: e :: e' :: above).drop 1).getLast?.any isReferentStep) = false := by
                    rw [List.drop_succ_cons, List.drop_zero, List.getLast?_cons_cons]
                    exact no
                  simp only [same, Bool.false_eq_true, ↓reduceIte, Option.getD_none, Option.isSome_none]
                  obtain ⟨⟨q', base⟩, _⟩ := run_split whole_ _ _ _ said read
                  have less := agrees_take _ _ said
                  refine .given fun holds => .goes fun go => ?_
                  have resolved : x.readFrom p (.node t.prod (.node "pbase" [.leaf y] :: e :: e' :: above)) target entry =
                      some q' := by
                    unfold FnReads.readFrom
                    simp only [Tree.kids, scope, Option.bind_some, referent, ↓reduceIte, to]
                    exact base
                  have agree' : PlaceWalk.PlaceAgrees x.toFnReads p (.node t.prod (.node "pbase" [.leaf y] :: e :: e' :: above)) := by
                    intro y' ss' b' kids' scope'
                    cases kids'
                    cases scope.symm.trans scope'
                    dsimp only
                    rw [ite_eq_left referent]
                    exact less
                  obtain ⟨kp, ps, seen, told, _⟩ := place_seen (O := O) (L := L) (now := now) resolved agree'
                    (fun y' b' es keys thr got => given.unkeyed s holds _ _ _ y' b' es keys resolved thr got)
                    (fun z mem => steps z (by
                      rw [kids]
                      exact List.mem_append_left _ mem))
                    (fun u mem => through u (through_more kids u mem)) go
                  exact .seen seen told (by
                    rw [withRunBase, ite_eq_right (by decide)]
                    exact tail_ at_last said read _)
              · rw [ite_eq_right referent] at read said
                cases is
                rw [withRunOf]
                have direct : ∃ ty, x.tys.lookup b = ty ∧ (∀ u, ty ≠ some (.ref u)) ∧ (∀ u, ty ≠ some (.unread u)) ∧
                    x.selectSteps p entry { place := ⟨.binding b, []⟩, ty } (e :: above ++ [last']) = some r := by
                  refine ⟨_, rfl, ?_⟩
                  split at read
                  · cases read
                  · cases read
                  · rename_i no unread
                    exact ⟨no, unread, read⟩
                obtain ⟨ty, types, no, unread, read⟩ := direct
                rw [types] at said
                have last_ : ((e :: above).getLast?.any isReferentStep) = false := by
                  rw [Bool.eq_false_iff]
                  intro yes
                  obtain ⟨z, is_, ref⟩ := any_some yes
                  exact no_referent ref _ _ _ (List.mem_append_left _ (List.mem_of_getLast? is_)) read
                have same : (((Tree.node "pbase" [.leaf y] :: e :: above).drop 1).getLast?.any isReferentStep) = false :=
                  last_
                simp only [same, Bool.false_eq_true, ↓reduceIte, Option.getD_none, Option.isSome_none]
                obtain ⟨⟨q', base⟩, _⟩ := run_split whole_ (e :: above) _ _ said read
                have less := agrees_take (e :: above) _ said
                refine .given fun holds => .goes fun go => ?_
                have resolved : x.readFrom p (.node t.prod (.node "pbase" [.leaf y] :: e :: above)) target entry =
                    some q' := by
                  unfold FnReads.readFrom
                  simp only [Tree.kids, scope, Option.bind_some, types]
                  rw [ite_eq_right referent]
                  cases ty with
                  | none => exact base
                  | some u =>
                    cases u <;> first
                      | exact base
                      | exact (no _ rfl).elim
                      | exact (unread _ rfl).elim
                have agree' : PlaceWalk.PlaceAgrees x.toFnReads p (.node t.prod (.node "pbase" [.leaf y] :: e :: above)) := by
                  intro y' ss' b' kids' scope'
                  cases kids'
                  cases scope.symm.trans scope'
                  dsimp only
                  rw [ite_eq_right referent, types]
                  exact less
                obtain ⟨kp, ps, seen, told, _⟩ := place_seen (O := O) (L := L) (now := now) resolved agree'
                  (fun y' b' es keys thr got => given.unkeyed s holds _ _ _ y' b' es keys resolved thr got)
                  (fun z mem => steps z (by
                    rw [kids]
                    exact List.mem_append_left _ mem))
                  (fun u mem => through u (through_more kids u mem)) go
                exact .seen seen told (by
                  rw [withRunBase, ite_eq_right (by decide)]
                  exact tail_ (ss := e :: above) at_last said read _)
        · cases read
      · cases is
    · cases is

theorem measured_kids {prm : RowParams} {src : Source} {t b : Tree} {how : MeasureRead}
    (is : measured? prm src t = some (b, how)) : ∃ e, t.kids = b.kids ++ [e] := by
  unfold measured? at is
  obtain ⟨⟨b', e⟩, last, is⟩ := Option.bind_eq_some_iff.mp is
  obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp is
  cases eq
  unfold namedLast? at last
  split at last
  · rename_i e' at_
    split at last
    · cases last
      obtain ⟨before, kids⟩ := List.getLast?_eq_some_iff.mp at_
      refine ⟨e, ?_⟩
      rw [kids]
      simp only [Tree.kids, List.dropLast_concat]
    · cases last
  · cases last

/-- The length of a run kept in a variable is read of the variable alone. -/
theorem captured_told {ts : List Tree} (captured : x.capturedLength p (.node "place" ts) = true)
    (through : ∀ u ∈ x.throughRead p (.node "place" ts), u ∈ L) {n : Nat} {k : Held → Row Q}
    (next : ∀ h, Follows I N V (ToldBy W N O x p act now L) (k h) s R) :
    Follows I N V (ToldBy W N O x p act now L)
      (withAtom x.prm x.src act (scopeAt x.f p) (n + 1) (.node "atom" [.node "place" ts]) k) s R := by
  unfold MemberCtx.capturedLength at captured
  split at captured
  · rename_i b is
    obtain ⟨two, any⟩ := Bool.and_eq_true_iff.mp captured
    obtain ⟨r, by_, _⟩ := any_some any
    obtain ⟨y', found', listed⟩ := through_listed by_
    obtain ⟨e₀, more⟩ := measured_kids is
    have told := through _ (through_more more _ listed)
    unfold through? at by_
    split at by_
    · rename_i y e rest kids
      split at by_
      · rename_i step
        have two := eq_of_beq two
        rw [kids] at two
        have none_ : rest = [] := by
          cases rest with
          | nil => rfl
          | cons => simp at two
        subst none_
        obtain ⟨o, leaf⟩ : ∃ o, e.kids = [.leaf o] := by
          unfold isReferentStep at step
          split at step
          · exact ⟨_, by assumption⟩
          · cases step
        have no_run : runBorrow? b = none := by
          unfold runBorrow?
          rw [kids]
          simp [leaf]
        have held : referentHolder? b = some (.node b.prod [.node "pbase" [.leaf y]]) := by
          unfold referentHolder?
          rw [kids]
          simp [step]
        have row : withAtom x.prm x.src act (scopeAt x.f p) (n + 1) (.node "atom" [.node "place" ts]) k =
            withPlace x.prm x.src act (scopeAt x.f p) n (.node b.prod [.node "pbase" [.leaf y]])
              fun q => .read q.place (withCount k) := by
          simp [withAtom, Tree.kids, is, no_run, held]
        rw [row]
        exact follows_whole rfl by_ (.read (.binding r y' found' .read (fun no => by cases no) told rfl) fun _ _ =>
          follows_count next _)
      · cases by_
    · cases by_
  · cases captured

/-- What the place names where the row runs is among what the reading gives. -/
theorem Given.picks (given : Given I N x p act entry now) (t : Tree) : ∃ target : Option TargetPlace,
    (∀ b, through? x.f p t = some b → target = now b) ∧ x.readFrom p t target entry ∈ x.placesAt p t entry := by
  unfold MemberCtx.placesAt
  cases thr : through? x.f p t with
  | none => exact ⟨none, (fun _ no => nomatch no), List.mem_singleton_self _⟩
  | some b =>
    exact ⟨now b, (fun _ is => congrArg now (Option.some.inj is)), List.mem_map.mpr ⟨_, given.among t b thr, rfl⟩⟩

/-- **Every access of an atom is told by the accesses listed of it.** -/
theorem atom_told {a : Tree} (shape : AtomShape a) (given : Given I N x p act entry now)
    (plain : ∀ q, PlaceOf a q → PlaceShape q → Plain x.toFnReads p entry q) {m : Nat}
    (sub : ∀ u ∈ x.treeAccesses p m entry a, u ∈ L) {fuel : Nat} {k : Held → Row Q}
    (next : ∀ h t, Follows I N V (ToldBy W N O x p act now L) (k h) t R) :
    Follows I N V (ToldBy W N O x p act now L) (withAtom x.prm x.src act (scopeAt x.f p) fuel a k) s R := by
  by_cases any : AnyWrite L
  · refine (all_reads (fun _ _ => any.told _) given.keep fuel).atom ⟨fun _ _ _ => .inl fun _ _ => any.told _, ?_⟩ next
    exact fun _ _ _ _ _ _ _ => .inl fun _ _ => any.told _
  cases m with
  | zero => exact (any (.of_zero sub)).elim
  | succ m =>
  cases fuel with
  | zero =>
    rw [withAtom]
    exact .stop
  | succ n =>
  cases shape with
  | literal t =>
    rw [withAtom]
    dsimp only [Tree.kids]
    split
    · exact next _ _
    · exact .stop
  | @move o q place =>
    obtain ⟨y, r, kids, found, told⟩ := ((move_told (N := N) (O := O) (act := act) (now := now) (.move o place) sub).resolve_left
      any) o q rfl
    rw [withAtom]
    dsimp only [Tree.kids]
    exact follows_whole kids found (.consume (told _) (fun _ => given.keep _ _ _) fun _ _ _ _ => next _ _)
  | @read q place =>
    obtain ⟨ts, rfl⟩ : ∃ ts, q = .node "place" ts := by
      cases place
      exact ⟨_, rfl⟩
    rw [atom_place] at sub
    have accesses : ∀ u ∈ x.placeAccess p entry .read (.node "place" ts), u ∈ L :=
      fun u mem => sub u (List.mem_append_left _ mem)
    have through : ∀ u ∈ x.throughRead p (.node "place" ts), u ∈ L :=
      fun u mem => sub u (List.mem_append_right _ (List.mem_append_left _ mem))
    have below : ∀ u ∈ visits x p m entry ts, u ∈ L :=
      fun u mem => sub u (List.mem_append_right _ (List.mem_append_right _ mem))
    by_cases captured : x.capturedLength p (.node "place" ts) = true
    · exact captured_told captured through fun h => next h s
    have list : x.placeAccess p entry .read (.node "place" ts) = (x.placesAt p (.node "place" ts) entry).flatMap fun
        | some q => [x.access p .read q]
        | none => [{ use := .read, place := none }, { use := .read, place := none }] := by
      unfold MemberCtx.placeAccess
      rw [Bool.eq_false_iff.mpr captured]
      rfl
    obtain ⟨target, at_, candidate⟩ := given.picks (.node "place" ts)
    cases read : x.readFrom p (.node "place" ts) target entry with
    | none =>
      rw [read] at candidate
      have open_ : AnyRead L := ⟨{ use := .read, place := none },
        accesses _ (by rw [list]; exact List.mem_flatMap.mpr ⟨none, candidate, List.mem_cons_self⟩), rfl, rfl⟩
      refine (all_reads open_.told given.keep (n + 1)).atom ⟨(fun _ _ no => by cases no), fun q' of => ?_⟩ next
      cases of with
      | moved kids => cases kids
      | borrowed kids =>
        have no : ("place" : String) = "borrow_expr" := (Tree.node.inj (List.cons.inj kids).1).1
        exact absurd no (by decide +kernel)
      | read kids =>
        cases kids
        exact consumes_told place below
    | some r =>
      rw [read] at candidate
      have rows := plain _ (.read rfl) place
      have row : withAtom x.prm x.src act (scopeAt x.f p) (n + 1) (.node "atom" [.node "place" ts]) k =
          withPlace x.prm x.src act (scopeAt x.f p) n (.node "place" ts) fun q => .read q.place k := by
        simp [withAtom, Tree.kids, (rows.last target r read).1]
      rw [row]
      refine .given fun holds => .goes fun go => ?_
      obtain ⟨kp, ps, seen, told, selected⟩ := place_seen (O := O) (L := L) (now := now) read rows.agree
        (fun y b es keys thr got => given.unkeyed s holds _ _ _ y b es keys read thr got)
        (steps_told place below any) through go
      refine .seen seen told (.read ?_ fun h _ => next h s)
      exact .selected _ target r entry .read (fun no => by cases no) at_ read _ (.inl rfl) selected
        (accesses _ (by rw [list]; exact List.mem_flatMap.mpr ⟨some r, candidate, List.mem_cons_self⟩))
  | @borrow o amp q place =>
    rw [atom_borrow] at sub
    have accesses : ∀ u ∈ x.borrowAccess p entry q, u ∈ L := fun u mem => sub u (List.mem_append_left _ mem)
    have through : ∀ u ∈ x.throughRead p q, u ∈ L :=
      fun u mem => sub u (List.mem_append_right _ (List.mem_append_left _ mem))
    have below : ∀ u ∈ visits x p m entry q.kids, u ∈ L :=
      fun u mem => sub u (List.mem_append_right _ (List.mem_append_right _ mem))
    obtain ⟨target, _, candidate⟩ := given.picks q
    cases read : x.readFrom p q target entry with
    | none =>
      rw [read] at candidate
      have open_ : AnyRead L := ⟨{ use := .read, place := none },
        accesses _ (List.mem_flatMap.mpr ⟨none, candidate, List.mem_cons_self⟩), rfl, rfl⟩
      refine (all_reads open_.told given.keep (n + 1)).atom ⟨(fun _ _ no => by cases no), fun q' of => ?_⟩ next
      cases of with
      | moved kids => cases kids
      | borrowed kids =>
        cases kids
        exact consumes_told place below
      | read kids =>
        cases kids
        intro b inner
        rcases atom_visits (x := x) (p := p) (entry := entry) (L := L) (m := m + 1) (.borrow o amp place)
          (by rw [atom_borrow]; exact sub) (.read rfl) with yes | no | ⟨shape, _⟩
        · exact (any yes).elim
        · exact (no b inner).elim
        · generalize eq : Tree.node "borrow_expr" [.leaf o, q] = z at shape
          cases shape with
          | base =>
            have no : ("borrow_expr" : String) = "place" := (Tree.node.inj eq).1
            exact absurd no (by decide +kernel)
    | some r =>
      have rows := plain _ (.borrowed rfl) place
      obtain ⟨measure, entries, descriptor⟩ := rows.last target r read
      rw [withAtom]
      simp only [Tree.kids, measure, entries, descriptor]
      split
      · rename_i run is
        exact run_told is given read rows.agree (steps_told place below any) through fun h => next h s
      · refine .given fun holds => .goes fun go => ?_
        obtain ⟨kp, ps, seen, told, _⟩ := place_seen (O := O) (L := L) (now := now) read rows.agree
          (fun y b es keys thr got => given.unkeyed s holds _ _ _ y b es keys read thr got)
          (steps_told place below any) through go
        exact .seen seen told (next _ s)

end Atom

#print axioms place_seen
#print axioms run_split
#print axioms run_told
#print axioms atom_told

end Kernel.RowRuns

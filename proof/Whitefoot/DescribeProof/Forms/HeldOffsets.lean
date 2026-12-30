import Whitefoot.DescribeProof.Forms.HeldSlots

/-!
# Where a borrow uses a held operand (part L8, #2122)

A second row that accepts a reference can finish after a borrow. In that
case a held operand can occur inside the borrowed place. The second row
moves it as an index, or as either endpoint of a range [REF-4].
-/

namespace Kernel.FormsProof

open DescribeProof.RootTypes

/-- A step whose offset or upper endpoint moves the held value. -/
def HeldOffset (x : String) (step : Tree) : Prop :=
  ∃ b a tail, step.kids = b :: a :: tail ∧ a.prod = "atom" ∧
    (a = moveOf x ∨ ∃ dots close, tail = .node "range_tail" [dots, moveOf x] :: close)

/-- The operand itself moves the binding, or an offset in a borrow does. -/
def UsesSlot (x : String) (a : Tree) : Prop :=
  a = moveOf x ∨ ∃ amp base steps, a.kids = [.node "borrow_expr" [amp, .node "place" (base :: steps)]] ∧
    ∃ step ∈ steps, HeldOffset x step

section Holding

variable {scope : List (String × String)} {ended : List String} {held : List (String × Tree)}

private theorem held_atom (a : Tree) :
    (a.prod = "atom" → (holdAtom scope ended held a).1.prod = "atom") ∧
    ∀ z ∈ (holdAtom scope ended held a).2, z ∈ held ∨ (holdAtom scope ended held a).1 = moveOf z.1 := by
  unfold holdAtom
  split
  · exact ⟨id, fun _ mem => .inl mem⟩
  · refine ⟨fun _ => rfl, fun z mem => ?_⟩
    rcases List.mem_append.1 mem with old | new
    · exact .inl old
    · rw [List.mem_singleton.1 new]
      exact .inr rfl

private def Accounted (initial : List (String × Tree)) (st : List Tree × List (String × Tree)) : Prop :=
  ∀ z ∈ st.2, z ∈ initial ∨ ∃ step ∈ st.1, HeldOffset z.1 step

private theorem Accounted.snoc {done : List Tree} {before after : List (String × Tree)}
    (h : Accounted held (done, before)) {s : Tree} (step : ∀ z ∈ after, z ∈ before ∨ HeldOffset z.1 s) :
    Accounted held (done ++ [s], after) := by
  intro z mem
  rcases step z mem with old | offset
  · rcases h z old with first | ⟨t, there, uses⟩
    · exact .inl first
    · exact .inr ⟨t, List.mem_append_left _ there, uses⟩
  · exact .inr ⟨s, List.mem_append_right _ List.mem_cons_self, offset⟩

/-- Every newly held value is used, including both values when both
endpoints of a range had to be saved. -/
theorem holdOperand_uses (a : Tree) :
    ∀ z ∈ (holdOperand scope ended held a).2, z ∈ held ∨ UsesSlot z.1 (holdOperand scope ended held a).1 := by
  unfold holdOperand
  split
  · next amp base steps _ =>
    have all := folded_along (I := fun _ => Accounted held) steps [] ([], held) (fun _ mem => .inl mem)
      (f := fun (done, saved) step =>
        match step.kids with
        | bracket :: .node "atom" ks :: rest =>
          let (offset, saved) := holdAtom scope ended saved (.node "atom" ks)
          match rest with
          | .node "range_tail" [dots, hi] :: close =>
            let (upper, saved) := holdAtom scope ended saved hi
            (done ++ [.node step.prod (bracket :: offset :: .node "range_tail" [dots, upper] :: close)], saved)
          | _ => (done ++ [.node step.prod (bracket :: offset :: rest)], saved)
        | _ => (done ++ [step], saved))
      (by
        rintro _ ⟨done, saved⟩ step _ prior
        dsimp only
        split
        · next bracket ks rest _ =>
          have offset := held_atom (scope := scope) (ended := ended) (held := saved) (.node "atom" ks)
          revert offset
          generalize holdAtom scope ended saved (.node "atom" ks) = first
          obtain ⟨lo, mid⟩ := first
          intro offset
          have atom : lo.prod = "atom" := offset.1 rfl
          dsimp only
          split
          · next dots hi close _ =>
            have upper := held_atom (scope := scope) (ended := ended) (held := mid) hi
            revert upper
            generalize holdAtom scope ended mid hi = second
            obtain ⟨up, final⟩ := second
            intro upper
            refine prior.snoc fun z mem => ?_
            rcases upper.2 z mem with earlier | eq
            · rcases offset.2 z earlier with old | eq
              · exact .inl old
              · exact .inr ⟨_, _, _, rfl, atom, .inl eq⟩
            · have eq : up = moveOf z.1 := eq
              exact .inr ⟨_, _, _, rfl, atom, .inr ⟨dots, close, by rw [eq]⟩⟩
          · refine prior.snoc fun z mem => ?_
            rcases offset.2 z mem with old | eq
            · exact .inl old
            · exact .inr ⟨_, _, _, rfl, atom, .inl eq⟩
        · exact prior.snoc fun _ mem => .inl mem)
    intro z mem
    rcases all z mem with old | used
    · exact .inl old
    · exact .inr (.inr ⟨amp, base, _, rfl, used⟩)
  · intro z mem
    exact ((held_atom (scope := scope) (ended := ended) (held := held) a).2 z mem).imp_right Or.inl

end Holding

section Execution

variable {P : Type} {r : StrandReach} {prm : RowParams} {src : Source} {act : ActId}
  {scope : List (String × String)} {fuel : Nat} {x y : String} {s : Tree}

/-- A range reads its lower endpoint first. After the move the remaining
operand evaluations need only keep references out of the trace. -/
theorem spends_ends (straight : r.redirect = []) (there : scope.lookup x = some y) {a b : Tree}
    (used : a = moveOf x ∨ b = moveOf x) {k : Held → Held → Row P} (rest : ∀ lo hi, Quiet r (k lo hi)) :
    Spends r (.binding act y)
      (withAtom prm src act scope fuel a fun lo => withAtom prm src act scope fuel b (k lo)) := by
  rcases used with rfl | rfl
  · exact spends_move straight there fun lo => (quiet_operands.operands prm src act scope fuel).1 b _
      (fun _ => .outside "") (rest lo)
  · exact ((spends_operands _).operands prm src act scope fuel).1 a _ (fun _ => .outside "") fun lo =>
      spends_move straight there (rest lo)

theorem HeldOffset.ends (uses : HeldOffset x s) {a b : Tree} (pair : rangeEnds? s = some (a, b)) :
    a = moveOf x ∨ b = moveOf x := by
  obtain ⟨bracket, lo, tail, kids, _, move⟩ := uses
  unfold rangeEnds? at pair
  rw [kids] at pair
  cases bracket with
  | node => cases pair
  | leaf =>
    rcases move with rfl | ⟨dots, close, rfl⟩
    · dsimp only at pair
      split at pair
      · cases pair
        exact .inl rfl
      · cases pair
    · change some (lo, moveOf x) = some (a, b) at pair
      cases pair
      exact .inr rfl

theorem HeldOffset.index (uses : HeldOffset x s) {t : Tok} {a : Tree} {tail : List Tree}
    (kids : s.kids = .leaf t :: a :: tail) (single : ¬hasNode tail "range_tail" = true) :
    a = moveOf x := by
  obtain ⟨_, _, _, eq, _, move⟩ := uses
  rw [kids] at eq
  cases eq
  rcases move with eq | ⟨dots, close, eq⟩
  · exact eq
  · rw [eq] at single
    exact absurd rfl single

def OffsetIn (x : String) (steps : List Tree) : Prop := ∃ step ∈ steps, HeldOffset x step

theorem OffsetIn.tail {ss : List Tree} (used : OffsetIn x (s :: ss)) (off : ¬HeldOffset x s) : OffsetIn x ss := by
  obtain ⟨step, mem, uses⟩ := used
  rcases List.mem_cons.1 mem with rfl | later
  · exact absurd uses off
  · exact ⟨step, later, uses⟩

/-- A move used as the index of a single element is taken before any
slot reads, both for storage and for a run reference. -/
private theorem spends_index (straight : r.redirect = []) (there : scope.lookup x = some y)
    {a : Tree} {k : Held → Row P} (uses : a = moveOf x) (rest : ∀ h, Quiet r (k h)) :
    Spends r (.binding act y) (withAtom prm src act scope fuel a k) := by
  subst a
  exact spends_move straight there rest

/-- A path to a borrowed place may alternate between storage and runs.
A step that takes a range continues with an element of that run. -/
theorem spends_offsets (straight : r.redirect = []) (there : scope.lookup x = some y)
    (prm : RowParams) (src : Source) (act : ActId) (fuel : Nat) (k : KeyedPlace → Row P)
    (rest : ∀ q, Quiet r (k q)) :
    (∀ p ss, OffsetIn x ss → Spends r (.binding act y) (withSteps prm src act scope fuel p ss k)) ∧
    (∀ h s ss, OffsetIn x (s :: ss) → Spends r (.binding act y) (withRangeStep prm src act scope fuel h s ss k)) ∧
    (∀ h ss, OffsetIn x ss → Spends r (.binding act y) (withElement prm src act scope fuel h ss k)) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp only [withSteps, withRangeStep, withElement] <;>
      exact (stops_outside _).spends _
  | succ fuel ih =>
    obtain ⟨steps, range, element⟩ := ih
    have before := (spends_operands (P := P) (r := r) (.binding act y)).operands prm src act scope fuel
    have quiet := (quiet_operands (P := P) (r := r)).operands prm src act scope fuel
    refine ⟨?_, ?_, ?_⟩
    · intro p ss used
      cases ss with
      | nil =>
        obtain ⟨_, mem, _⟩ := used
        cases mem
      | cons s ss =>
        by_cases here : HeldOffset x s
        · obtain ⟨bracket, a, tail, kids, atom, _⟩ := id here
          obtain ⟨args, rfl⟩ : ∃ args, a = .node "atom" args := by
            cases a with
            | leaf => exact absurd (show "" = "atom" from atom) (by decide)
            | node prod args => exact ⟨args, by rw [show prod = "atom" from atom]⟩
          cases bracket with
          | node =>
            simp only [withSteps, kids]
            exact (stops_outside _).spends _
          | leaf =>
            simp only [withSteps, kids]
            split
            · exact range _ _ _ used
            · rename_i single
              split
              · refine spends_index straight there (here.index kids single) fun h => ?_
                simp only [withSlot]
                repeat' first
                  | exact quiet_outside _
                  | exact quiet.2.2.1 _ _ _ (fun _ => .outside "") rest
                  | (apply quiet_operands.read (l := fun _ => .outside ""); intro)
                  | split
              · refine spends_index straight there (here.index kids single) fun h => ?_
                split
                · exact quiet_operands.keyBytes _ _ (fun _ => .outside "") fun _ =>
                    quiet.2.2.1 _ _ _ (fun _ => .outside "") rest
                · exact quiet_outside _
              · exact (stops_outside _).spends _
        · have later := used.tail here
          simp only [withSteps, withSlot]
          repeat' first
            | exact (stops_outside _).spends _
            | exact steps _ _ later
<<<<<<< HEAD
=======
            | exact (spends_operands _).keyBytes _ _ (fun _ => .outside "") fun _ => steps _ _ later
>>>>>>> 08d1598a8b464e1c070fa53a6af6ef2caadd2610
            | exact range _ _ _ later
            | exact range _ _ _ used
            | exact element _ _ later
            | subst ss
            | (apply (spends_operands _).read (l := fun _ => .outside ""); intro)
            | (apply before.1 _ _ (fun _ => .outside ""); intro)
<<<<<<< HEAD
            | (apply (spends_operands _).keyBytes _ _ (fun _ => .outside ""); intro)
=======
>>>>>>> 08d1598a8b464e1c070fa53a6af6ef2caadd2610
            | split
    · intro h s ss used
      rw [withRangeStep]
      split
      · rename_i lo hi ends
        by_cases here : HeldOffset x s
        · refine spends_ends straight there (here.ends ends) fun _ _ => ?_
          exact quiet_operands.run _ _ _ _ _ (fun _ => .outside "") fun _ =>
            quiet.2.2.2.2.2 _ _ _ (fun _ => .outside "") rest
        · exact before.1 _ _ (fun _ => .outside "") fun _ => before.1 _ _ (fun _ => .outside "") fun _ =>
            (spends_operands _).run _ _ _ _ _ (fun _ => .outside "") fun _ => element _ _ (used.tail here)
      · exact (stops_outside _).spends _
    · intro h ss used
      cases ss with
      | nil =>
        rw [withElement]
        exact (stops_outside _).spends _
      | cons s ss =>
        rw [withElement]
        split
        · rename_i t a tail kids
          split
          · exact (stops_outside _).spends _
          · split
            · exact (stops_outside _).spends _
            · rename_i single
              by_cases here : HeldOffset x s
              · refine spends_index straight there (here.index kids single) fun i => ?_
                repeat' first
                  | exact quiet_outside _
                  | exact quiet.2.2.1 _ _ _ (fun _ => .outside "") rest
                  | split
              · refine before.1 _ _ (fun _ => .outside "") fun i => ?_
                repeat' first
                  | exact (stops_outside _).spends _
                  | exact steps _ _ (used.tail here)
                  | split
        · exact (stops_outside _).spends _

/-- A last step extracted by the walk is either the one that moves the
offset or leaves it in the path to its base. -/
private theorem offset_last {ks : List Tree} (used : OffsetIn x (ks.drop 1)) (last : ks.getLast? = some s) :
    OffsetIn x (ks.dropLast.drop 1) ∨ HeldOffset x s := by
  obtain ⟨pre, rfl⟩ := List.getLast?_eq_some_iff.mp last
  rw [List.dropLast_concat]
  cases pre with
  | nil =>
    obtain ⟨_, mem, _⟩ := used
    cases mem
  | cons first rest =>
    obtain ⟨step, mem, hit⟩ : OffsetIn x (rest ++ [s]) := used
    rcases List.mem_append.1 mem with earlier | final
    · exact .inl ⟨step, earlier, hit⟩
    · rw [List.mem_singleton.1 final] at hit
      exact .inr hit

private theorem offset_holder {ks : List Tree} (used : OffsetIn x (ks.drop 1))
    (ref : (ks.drop 1).getLast?.any isReferentStep = true) : OffsetIn x (ks.dropLast.drop 1) := by
  obtain ⟨last, at_, is⟩ := (Option.any_eq_true _ _).1 ref
  have eq : ks.getLast? = some last := by
    cases ks with
    | nil => cases at_
    | cons b steps =>
      cases steps with
      | nil => cases at_
      | cons => exact at_
  refine (offset_last used eq).resolve_right ?_
  rintro ⟨_, _, _, kids, _⟩
  simp [isReferentStep, kids] at is

<<<<<<< HEAD
=======
/-- The selector of an entries borrow is a place, so a moved offset
of the enclosing borrow occurs in the map prefix. -/
private theorem offset_map {p m sel : Tree} (used : OffsetIn x (p.kids.drop 1))
    (borrow : entriesBorrow? (prm.key src) p = some (m, sel)) : OffsetIn x (m.kids.drop 1) := by
  unfold entriesBorrow? at borrow
  obtain ⟨⟨_, _, _⟩, last, borrow⟩ := Option.bind_eq_some_iff.1 borrow
  dsimp only at borrow
  split at borrow
  · cases borrow
    unfold placedLast? at last
    split at last
    · rename_i step at_
      split at last
      · rename_i o ks c kids
        cases last
        exact (offset_last used at_).resolve_right (by simp [HeldOffset, kids, moveOf])
      · cases last
    · cases last
  · cases borrow

>>>>>>> 08d1598a8b464e1c070fa53a6af6ef2caadd2610
private theorem offset_entries {p b holder : Tree} (used : OffsetIn x (p.kids.drop 1))
    (measure : measured? prm src p = some (b, .entries)) (ref : referentHolder? b = some holder) :
    OffsetIn x (holder.kids.drop 1) := by
  unfold measured? namedLast? at measure
  split at measure
  · rename_i last at_
    split at measure
    · rename_i a t kids
      obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 measure
      cases eq
      have base := (offset_last used at_).resolve_right (by
        rintro ⟨_, _, _, shape, atom, _⟩
        rw [kids] at shape
        cases shape
        exact absurd (show "" = "atom" from atom) (by decide))
      unfold referentHolder? at ref
      split at ref
      · rename_i is
        cases ref
        exact offset_holder base is
      · cases ref
    · cases measure
  · cases measure

<<<<<<< HEAD
/-- The final subscript of an entries selection is a place atom.
A move of a held offset must therefore occur in the map's path. -/
private theorem offset_map {p m selector : Tree} (used : OffsetIn x (p.kids.drop 1))
    (takes : entriesBorrow? (prm.key src) p = some (m, selector)) :
    OffsetIn x (m.kids.drop 1) := by
  unfold entriesBorrow? at takes
  obtain ⟨⟨base, step, q⟩, placed, takes⟩ := Option.bind_eq_some_iff.1 takes
  dsimp only at takes
  split at takes
  · cases takes
    unfold placedLast? at placed
    split at placed
    · rename_i last at_
      split at placed
      · rename_i left ks right kids
        cases placed
        refine (offset_last used at_).resolve_right fun hit => ?_
        have eq := hit.index kids (by change ¬false = true; decide)
        cases eq
      · cases placed
    · cases placed
  · cases takes

=======
>>>>>>> 08d1598a8b464e1c070fa53a6af6ef2caadd2610
private theorem offset_run {p : Tree} {run : RunBorrow} (used : OffsetIn x (p.kids.drop 1))
    (takes : runBorrow? p = some run) :
    OffsetIn x ((run.holder.getD run.base).kids.drop 1) ∨ run.lo = moveOf x ∨ run.hi = moveOf x := by
  unfold runBorrow? at takes
  obtain ⟨last, at_, takes⟩ := Option.bind_eq_some_iff.1 takes
  split at takes
  · rename_i t lo tail kids
    obtain ⟨node, found, takes⟩ := Option.bind_eq_some_iff.1 takes
    split at takes
    · cases takes
      rcases offset_last used at_ with base | step
      · left
        dsimp only
        split
        · rename_i ref
          exact offset_holder base ref
        · exact base
      · right
        apply step.ends
        unfold rangeEnds?
        rw [kids]
        dsimp only
        simp only [found]
    · cases takes
  · cases takes

theorem spends_place_offset (straight : r.redirect = []) (there : scope.lookup x = some y)
    {p : Tree} (used : OffsetIn x (p.kids.drop 1)) {k : KeyedPlace → Row P} (rest : ∀ q, Quiet r (k q)) :
    Spends r (.binding act y) (withPlace prm src act scope fuel p k) := by
  cases fuel with
  | zero =>
    rw [withPlace]
    exact (stops_outside _).spends _
  | succ fuel =>
    rw [withPlace]
    split
    · rename_i t steps kids
      rw [kids] at used
      split
      · exact (spends_offsets straight there prm src act fuel k rest).1 _ steps used
      · exact (stops_outside _).spends _
    · exact (stops_outside _).spends _

theorem spends_run_offset (straight : r.redirect = []) (there : scope.lookup x = some y)
    {p : Tree} (used : OffsetIn x (p.kids.drop 1)) {run : RunBorrow} (takes : runBorrow? p = some run)
    {k : Held → Row P} (rest : ∀ h, Quiet r (k h)) :
    Spends r (.binding act y) (withRunOf prm src act scope fuel run k) := by
  cases fuel with
  | zero =>
    rw [withRunOf]
    exact (stops_outside _).spends _
  | succ fuel =>
    rw [withRunOf]
    have quiet := (quiet_operands (P := P) (r := r)).operands prm src act scope fuel
    have after : ∀ base lo hi, Quiet r (withRun (prm.subscript src run.step) base lo hi k) :=
      fun _ _ _ => quiet_operands.run _ _ _ _ _ (fun _ => .outside "") rest
    rcases offset_run used takes with base | ends
    · exact spends_place_offset straight there base fun q => quiet_operands.runBase _ _ _ (fun _ => .outside "")
        fun h => quiet.1 _ _ (fun _ => .outside "") fun lo => quiet.1 _ _ (fun _ => .outside "") (after h lo)
    · exact ((spends_operands _).operands prm src act scope fuel).2.1 _ _ (fun _ => .outside "") fun q =>
        (spends_operands _).runBase _ _ _ (fun _ => .outside "") fun h => spends_ends straight there ends (after h)

/-- Whether a held value is moved directly or used to locate a reference,
a successful walk consumes the whole binding. -/
theorem spends_slot (straight : r.redirect = []) (there : scope.lookup x = some y)
    {a : Tree} (uses : UsesSlot x a) {k : Held → Row P} (rest : ∀ h, Quiet r (k h)) :
    Spends r (.binding act y) (withAtom prm src act scope fuel a k) := by
  rcases uses with rfl | ⟨amp, base, steps, kids, offset⟩
  · exact spends_move straight there rest
  cases fuel with
  | zero =>
    rw [withAtom]
    exact (stops_outside _).spends _
  | succ fuel =>
    have used : OffsetIn x ((Tree.node "place" (base :: steps)).kids.drop 1) := offset
    simp only [withAtom, kids]
    split
    · rename_i run takes
      exact spends_run_offset straight there used takes rest
    · split
<<<<<<< HEAD
      · rename_i m selector takes
        exact spends_place_offset straight there (offset_map used takes) fun q =>
          (quiet_operands.operands prm src act scope fuel).2.1 _ _ (fun _ => .outside "") fun key =>
            quiet_operands.mapEntries q key _ (fun _ => .outside "") rest
=======
      · rename_i m sel borrow
        refine spends_place_offset straight there (offset_map used borrow) fun q => ?_
        exact (quiet_operands.operands prm src act scope fuel).2.1 sel _ (fun _ => .outside "") fun t =>
          quiet_operands.mapEntries q t k (fun _ => .outside "") rest
>>>>>>> 08d1598a8b464e1c070fa53a6af6ef2caadd2610
      · split
        · rename_i b measure
          split
          · rename_i holder ref
            exact spends_place_offset straight there (offset_entries used measure ref) fun q =>
              quiet_operands.read (l := fun _ => .outside "") q.place
                (quiet_operands.entriesLength _ (fun _ _ => .outside "") fun _ _ => rest _)
          · exact (stops_outside _).spends _
        · exact spends_place_offset straight there used fun q => rest q.borrowed

theorem spends_slots (straight : r.redirect = []) (there : scope.lookup x = some y) :
    ∀ {ns : List Tree}, (∃ a ∈ ns, UsesSlot x a) → ∀ {k : List Held → Row P}, (∀ hs, Quiet r (k hs)) →
      Spends r (.binding act y) (withAtoms prm src act scope fuel ns k)
  | [], ⟨_, mem, _⟩, _, _ => absurd mem List.not_mem_nil
  | n :: ns, ⟨a, mem, use⟩, k, rest => by
    rw [withAtoms]
    rcases List.mem_cons.1 mem with rfl | later
    · exact spends_slot straight there use fun h => (quiet_operands (r := r)).atoms prm src act scope fuel ns _
        (fun vs => k (h :: vs)) fun hs => rest _
    · exact ((spends_operands _).operands prm src act scope fuel).1 n _ (fun h => withAtoms prm src act scope fuel ns
        fun vs => k (h :: vs)) fun _ => spends_slots straight there ⟨a, later, use⟩ fun hs => rest _

end Execution

section Second

variable {scope : List (String × String)} {s e : Tree} {move : PartMove}

<<<<<<< HEAD
/-- The actual operand list used to rebuild the statement. An in-place
update retains its target at the front of the list. -/
theorem second_uses_slots (moves : partMove? scope s = some move) (one : rowExprs s = [e])
    (W : DescribeProof.RootTypes.Written e) :
    ∃ ops, move.stmt = .node s.prod (withRowExprs s [withOperands e ops]).kids ∧
      ops.length = (operandsOf e).length ∧ (∀ a ∈ ops, a.prod = "atom") ∧
      ∀ z ∈ move.held, ∃ a ∈ ops, UsesSlot z.1 a := by
=======
/-- What the second row reads for an operand before which none is held: the
operand itself, a borrow of the same mark, or a move of the first held
binding. -/
theorem holdOperand_first (ended : List String) (a : Tree) :
    (holdOperand scope ended [] a).1 = a ∨
      (∃ amp p q, a.kids = [.node "borrow_expr" [amp, p]] ∧
        (holdOperand scope ended [] a).1.kids = [.node "borrow_expr" [amp, q]]) ∨
      (holdOperand scope ended [] a).1 = moveOf s!"#held{0}" := by
  generalize eq : holdOperand scope ended [] a = r
  unfold holdOperand at eq
  split at eq
  · next amp base steps kids =>
    subst eq
    exact .inr (.inl ⟨amp, _, _, kids, rfl⟩)
  · unfold holdAtom at eq
    split at eq
    · subst eq
      exact .inl rfl
    · subst eq
      exact .inr (.inr rfl)

/-- The actual operand list used to rebuild the statement. An in-place
update retains its target at the front of the list, and the operands after it
use the held bindings. -/
theorem second_uses_rest (moves : partMove? scope s = some move) (one : rowExprs s = [e])
    (W : DescribeProof.RootTypes.Written e) :
    ∃ ops, move.stmt = .node s.prod (withRowExprs s [withOperands e ops]).kids ∧
      ops.length = (operandsOf e).length ∧ (∀ a ∈ ops, a.prod = "atom") ∧
      (∀ z ∈ move.held, ∃ a ∈ ops.drop (updateOperands s), UsesSlot z.1 a) ∧
      (updateOperands s = 0 → ∀ a as, operandsOf e = a :: as →
        ∃ ended bs, ops = (holdOperand scope ended [] a).1 :: bs) := by
>>>>>>> 08d1598a8b464e1c070fa53a6af6ef2caadd2610
  unfold partMove? at moves
  generalize endedOwners scope s = ended at moves
  cases ended with
  | nil => cases moves
  | cons owner owners =>
    have moves := Option.some.inj moves
    rw [one] at moves
<<<<<<< HEAD
    let I : List Tree → List Tree × List (String × Tree) → Prop :=
      fun pre st => st.1.length = pre.length ∧ (∀ a ∈ st.1, a.prod = "atom") ∧
        ∀ z ∈ st.2, ∃ a ∈ st.1, UsesSlot z.1 a
    have slots := folded_along (I := I) ((operandsOf e).drop (updateOperands s))
      ((operandsOf e).take (updateOperands s))
      ((operandsOf e).take (updateOperands s), [])
      ⟨rfl, fun a mem => W.atoms a (List.mem_of_mem_take mem), fun _ mem => absurd mem List.not_mem_nil⟩
=======
    let kept := ((operandsOf e).take (updateOperands s)).length
    let I : List Tree → List Tree × List (String × Tree) → Prop :=
      fun pre st => st.1.length = pre.length ∧ (∀ a ∈ st.1, a.prod = "atom") ∧ kept ≤ st.1.length ∧
        (∀ z ∈ st.2, ∃ a ∈ st.1.drop kept, UsesSlot z.1 a) ∧
        (kept = 0 → (pre = [] ∧ st = ([], [])) ∨
          ∃ a as bs, pre = a :: as ∧ st.1 = (holdOperand scope (owner :: owners) [] a).1 :: bs)
    have slots := folded_along (I := I) ((operandsOf e).drop (updateOperands s))
      ((operandsOf e).take (updateOperands s))
      ((operandsOf e).take (updateOperands s), [])
      ⟨rfl, fun a mem => W.atoms a (List.mem_of_mem_take mem), Nat.le_refl _,
        fun _ mem => absurd mem List.not_mem_nil,
        fun none_ => .inl ⟨List.length_eq_zero_iff.1 none_, by rw [List.length_eq_zero_iff.1 none_]⟩⟩
>>>>>>> 08d1598a8b464e1c070fa53a6af6ef2caadd2610
      (f := fun (done, held) a =>
        let (a', held) := holdOperand scope (owner :: owners) held a
        (done ++ [a'], held))
      (by
<<<<<<< HEAD
        rintro pre ⟨done, held⟩ a ha ⟨len, atoms, prior⟩
        have prod := (holdOperand_held (scope := scope) (ended := owner :: owners) held
          (W.atoms a (List.mem_of_mem_drop ha))).1
        change done.length = pre.length at len
        dsimp only [I]
        have uses := holdOperand_uses (scope := scope) (ended := owner :: owners) (held := held) a
        revert prod uses
        generalize holdOperand scope (owner :: owners) held a = next
        obtain ⟨arg, saved⟩ := next
        intro prod uses
        refine ⟨by simp [len], ?_, ?_⟩
=======
        rintro pre ⟨done, held⟩ a ha ⟨len, atoms, low, prior, first⟩
        have prod := (holdOperand_held (scope := scope) (ended := owner :: owners) held
          (W.atoms a (List.mem_of_mem_drop ha))).1
        change done.length = pre.length at len
        change kept ≤ done.length at low
        dsimp only [I]
        have first : kept = 0 → ∃ b as bs, pre ++ [a] = b :: as ∧
            done ++ [(holdOperand scope (owner :: owners) held a).1] =
              (holdOperand scope (owner :: owners) [] b).1 :: bs := fun none_ => by
          rcases first none_ with ⟨rfl, eq⟩ | ⟨b, as, bs, rfl, eq⟩
          · cases eq
            exact ⟨a, [], [], rfl, rfl⟩
          · have eq : done = _ := eq
            exact ⟨b, as ++ [a], bs ++ [(holdOperand scope (owner :: owners) held a).1], rfl, by rw [eq]; rfl⟩
        have uses := holdOperand_uses (scope := scope) (ended := owner :: owners) (held := held) a
        revert prod uses first
        generalize holdOperand scope (owner :: owners) held a = next
        obtain ⟨arg, saved⟩ := next
        intro prod first uses
        refine ⟨by simp [len], ?_, by rw [List.length_append]; omega, ?_, fun none_ => .inr (first none_)⟩
>>>>>>> 08d1598a8b464e1c070fa53a6af6ef2caadd2610
        · intro b mem
          rcases List.mem_append.1 mem with old | last
          · exact atoms b old
          · rw [List.mem_singleton.1 last]
            exact prod
        intro z mem
<<<<<<< HEAD
=======
        rw [List.drop_append_of_le_length low]
>>>>>>> 08d1598a8b464e1c070fa53a6af6ef2caadd2610
        rcases uses z mem with old | new
        · obtain ⟨b, hb, used⟩ := prior z old
          exact ⟨b, List.mem_append_left _ hb, used⟩
        · exact ⟨arg, List.mem_append_right _ List.mem_cons_self, new⟩)
    rw [List.take_append_drop] at slots
    subst moves
<<<<<<< HEAD
    exact ⟨_, rfl, slots⟩
=======
    refine ⟨_, rfl, slots.1, slots.2.1, fun z mem => ?_, fun none_ a as eq => ?_⟩
    rotate_left
    · rcases slots.2.2.2.2 (by simp only [kept, none_, List.take_zero, List.length_nil]) with
        ⟨empty, _⟩ | ⟨b, bs, cs, full, shape⟩
      · rw [eq] at empty
        cases empty
      · rw [eq] at full
        cases full
        exact ⟨_, cs, shape⟩
    obtain ⟨a, ha, used⟩ := slots.2.2.2.1 z mem
    have full : kept = updateOperands s := by
      have some_ := List.length_pos_of_mem ha
      rw [List.length_drop, slots.1] at some_
      simp only [kept, List.length_take] at some_ ⊢
      omega
    rw [full] at ha
    exact ⟨a, ha, used⟩

theorem second_uses_slots (moves : partMove? scope s = some move) (one : rowExprs s = [e])
    (W : DescribeProof.RootTypes.Written e) :
    ∃ ops, move.stmt = .node s.prod (withRowExprs s [withOperands e ops]).kids ∧
      ops.length = (operandsOf e).length ∧ (∀ a ∈ ops, a.prod = "atom") ∧
      ∀ z ∈ move.held, ∃ a ∈ ops, UsesSlot z.1 a := by
  obtain ⟨ops, stmt, len, atoms, uses, _⟩ := second_uses_rest moves one W
  exact ⟨ops, stmt, len, atoms, fun z mem =>
    let ⟨a, ha, used⟩ := uses z mem
    ⟨a, List.mem_of_mem_drop ha, used⟩⟩
>>>>>>> 08d1598a8b464e1c070fa53a6af6ef2caadd2610

theorem held_lookup (pos : SPos) {z : String × Tree} (mem : z ∈ move.held) :
    (move.names pos ++ scope).lookup z.1 = some (binderName z.1 pos) := by
  unfold PartMove.names
  generalize move.held = held at mem ⊢
  induction held with
  | nil => cases mem
  | cons h held ih =>
    obtain ⟨x, a⟩ := h
    rw [List.map_cons, List.cons_append, List.lookup_cons]
    by_cases same : z.1 = x
    · rw [same, beq_self_eq_true]
    · rw [beq_eq_false_iff_ne.2 same]
      exact ih ((List.mem_cons.1 mem).resolve_left fun eq => same (congrArg Prod.fst eq))

<<<<<<< HEAD
/-- After evaluating these operands, including references, the trace has
no valid reference into a held binding. -/
theorem second_unselected {P : Type} {m : Machine P} {strand : StrandId} {r : StrandReach}
    {prm : RowParams} {src : Source} {act : ActId} {pos : SPos} {fuel : Nat} {ops : List Tree}
    (slots : ∀ z ∈ move.held, ∃ a ∈ ops, UsesSlot z.1 a) (straight : r.redirect = [])
    (recording : m.record = true) {k : List Held → Row P} (rest : ∀ hs, Quiet r (k hs))
    {store t : Store} {acc events : List RowEvent} {c : Control P}
    (ran : execRow r (withAtoms prm src act (move.names pos ++ scope) fuel ops k) store acc = .ok t events c) :
    ∀ z ∈ move.held, Unselected (m.emit strand (events.map RowEvent.toEvKind)).trace
      (.binding act (binderName z.1 pos)) := by
  intro z mem
  have spent := spends_slots (prm := prm) (src := src) (act := act) (fuel := fuel) straight
    (held_lookup (scope := scope) pos mem) (slots z mem) rest
  obtain ⟨pre, v, more, rfl, quiet⟩ := spent _ _ _ _ _ ran
  exact unselected_emit recording rfl rfl rfl quiet

=======
>>>>>>> 08d1598a8b464e1c070fa53a6af6ef2caadd2610
end Second

end Kernel.FormsProof

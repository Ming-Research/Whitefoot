module

public import Whitefoot.DescribeProof.RowTargets
public import Whitefoot.SourceCopies

/-!
# The new references of each source row (part L8, #2350)

Each row of a source evaluates the expressions its statement writes (`Fits`),
forms a reference to a state for an atomic statement, and binds references to
the payloads of a match through the place its scrutinee takes. The other values
it writes or passes on are owned or were read from the store. So its form is
that of `RowTargets.lean` under a condition on the statement's own atoms.

What it writes is a binding keyed by a position, a slot of the construct table
or the place a walk reaches, and a call of a source function names its
arguments as the source does. None has an opened state's name. A definition
the library supplies names its own (`Supplies`).
-/

@[expose] public section


namespace Kernel.DescribeProof.RowTargets

open KnownReferents (Args Arguments)

variable {P : Type} {Y : P → Prop} {act : ActId} {R : ActId → String → Prop} {W : Place → Prop} {prm : RowParams}
  {src : Source}
  {scope : List (String × String)} {fuel : Nat}

/-! ## The statement's expressions -/

/-- The statements whose row evaluates the first expression they hold. -/
def tests : List String := ["value_if", "set_stmt", "give_stmt", "if_stmt", "match_stmt"]

/-- The operands of each expression a statement's row evaluates satisfy `A`. -/
structure Fits (A : Tree → Prop) (s : Tree) : Prop where
  expr : ∀ e, s.kids.find? (·.prod == "expr") = some e → s.prod ∈ tests → Args A e
  exprs : s.prod = "return_stmt" → ∀ e ∈ s.kids.filter (·.prod == "expr"), Args A e
  alone : s.prod = "expr_stmt" → ∀ c l, s.kids = c :: l → Args A (.node "expr" [c])
  tuple : s.prod = "let_stmt" → ∀ c, s.kids.find? (·.prod == "call") = some c → Args A (.node "expr" [c])
  value : ∀ v e, valueForm? s = some v → v.kids.find? (·.prod == "expr") = some e → Args A e
  right : s.prod = "let_stmt" → ∀ r e, s.kids.find? (·.prod == "ordinary_let_rhs") = some r ∨
    s.kids.find? (·.prod == "propagate_let_rhs") = some r → r.kids.find? (·.prod == "expr") = some e → Args A e
  counted : s.prod = "for_stmt" → ∀ q, ArgFree (binderName ((bindsIn s 0).headD "") q)

variable {A : Tree → Prop} {s e : Tree}

private theorem tested {n : String} (h : s.prod = n) (m : n ∈ tests) : s.prod ∈ tests := h ▸ m

private theorem one_of {l : List Tree} (h : l = [e]) : e ∈ l := by
  rw [h]
  exact List.mem_cons_self

private theorem called {g : SourceFn} {as : List (String × Tree)} (h : callOf prm src e = some (g, as))
    (ok : Args A e) : Arguments A as := KnownReferents.call_args ok h

private theorem spawned {g : SourceFn} {as : List (String × Tree)} (h : spawnOf prm src e = some (g, as))
    (ok : Args A e) : Arguments A as := by
  unfold spawnOf at h
  split at h
  · next ck call =>
    have kids : e.kids = [.node "call" ck] := by
      unfold spawnCall? at call
      split at call
      · next kids =>
        split at call
        · cases call
          exact kids
        · cases call
      · cases call
    split at h
    · obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      exact KnownReferents.paired_args ok kids _
    · cases h
  · cases h

private theorem placed {caller : String} {mark : Option String} {t : CallTarget} {as : List Tree}
    (h : instanceOf? prm src caller mark e = some (t, as)) (ok : Args A e) : ∀ a ∈ as, A a := by
  obtain ⟨ck, kids, rfl⟩ := KnownReferents.instance_args h
  exact KnownReferents.args_call ok kids

private theorem placedIn {caller : String} {mark : Option String} {t : CallTarget} {as : List Tree} {o : Option Tree}
    (h : (o.bind fun c => instanceOf? prm src caller mark (.node "expr" [c])) = some (t, as))
    (ok : ∀ c, o = some c → Args A (.node "expr" [c])) : ∀ a ∈ as, A a := by
  obtain ⟨c, is, h⟩ := Option.bind_eq_some_iff.mp h
  exact placed h (ok c is)

private theorem tailed {f : SourceFn} {as : List Tree} (h : tailArgs prm src f e = some as) (ok : Args A e) :
    ∀ a ∈ as, A a := by
  unfold tailArgs at h
  split at h
  · next ck kids =>
    split at h
    · split at h
      · split at h
        · cases h
          exact KnownReferents.args_call ok kids
        · cases h
      · cases h
    · cases h
  · cases h

private theorem updated {u : UpdateCall} (h : updateOf prm src s = some u)
    (ok : ∀ e, s.kids.find? (·.prod == "expr") = some e → Args A e) : Arguments A u.rest := by
  unfold updateOf at h
  split at h
  · next g x a rest found =>
    obtain ⟨e, is, called⟩ := Option.bind_eq_some_iff.mp found
    split at h
    · obtain ⟨⟨_, _⟩, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact fun y hy => KnownReferents.call_args (ok e is) called y (List.mem_cons_of_mem _ hy)
    · cases h
  · cases h

private theorem updatedAt {caller : String} {u : TargetUpdate} (h : targetUpdateOf? prm src caller s = some u)
    (ok : ∀ e, s.kids.find? (·.prod == "expr") = some e → Args A e) : ∀ a ∈ u.rest, A a := by
  unfold targetUpdateOf? at h
  split at h
  · next t a rest found =>
    obtain ⟨e, is, inst⟩ := Option.bind_eq_some_iff.mp found
    split at h
    · obtain ⟨⟨_, _⟩, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact fun y hy => placed inst (ok e is) y (List.mem_cons_of_mem _ hy)
    · cases h
  · cases h

/-- The place a match dispatches on through a reference starts where a borrow of
it may. -/
theorem through_ok {N : String → Prop} {p : Tree} (h : scrutineeThrough? e = some p)
    (ok : Args (AtomOk prm src scope N) e) : PlaceOk scope N p := by
  unfold Args operandsOf at ok
  unfold scrutineeThrough? at h
  split at h
  · next w p' kids =>
    cases h
    rw [kids] at ok
    exact (ok (.node "atom" [.node "borrow_expr" [w, p]]) List.mem_cons_self w p rfl).2.1
  · split at h
    · next is =>
      cases h
      rintro n ⟨x, ss, kids, none_, _⟩
      have deref := (Bool.and_eq_true_iff.mp is).2
      rw [kids, List.tail_cons, none_] at deref
      cases deref
    · cases h
  · cases h

/-- The value read at that place is no borrow. -/
theorem dispatched_ok {N : String → Prop} {p : Tree} (h : scrutineeThrough? e = some p)
    (ok : Args (AtomOk prm src scope N) e) : Args (AtomOk prm src scope N) (dispatchedExpr e) := by
  have kind : p.prod = "place" := by
    unfold Args operandsOf at ok
    unfold scrutineeThrough? at h
    split at h
    · next w p' kids =>
      cases h
      rw [kids] at ok
      exact (ok (.node "atom" [.node "borrow_expr" [w, p]]) List.mem_cons_self w p rfl).1
    · split at h
      · next is =>
        cases h
        exact eq_of_beq (Bool.and_eq_true_iff.mp is).1
      · cases h
    · cases h
  unfold dispatchedExpr
  rw [h]
  intro a ha
  have ha : a ∈ [Tree.node "atom" [p]] := ha
  obtain rfl := List.mem_singleton.mp ha
  intro w q kids
  have same : p = .node "borrow_expr" [w, q] := (List.cons.inj kids).1
  rw [same] at kind
  exact absurd kind (by change "borrow_expr" ≠ "place"; decide)

/-! ## Names no opened state has -/

theorem hidden_unopened (x : String) (pos : SPos) : namesOpened (hiddenName x pos) = false :=
  binder_unopened ("#" ++ x) pos

private theorem slot_unopened (i : Nat) : (listSlot act i).Unopened := by
  refine binding_unopened (unopened_plain ?_)
  show '@' ∉ ("#list" ++ toString i).toList
  rw [String.toList_append]
  intro mem
  rcases List.mem_append.mp mem with start | digit
  · exact absurd start (by decide +kernel)
  · have digit : '@' ∈ i.repr.toList := digit
    rw [Nat.toList_repr] at digit
    exact absurd (Nat.isDigit_of_mem_toDigits (by decide) (by decide) digit) (by decide)

private theorem mapped {A : Type} {l : List A} {g : A → String} (h : ∀ x, namesOpened (g x) = false) :
    ∀ p ∈ l.map fun x => Place.binding act (g x), p.Unopened := by
  intro p hp
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
  exact binding_unopened (h x)

private theorem put_names {A : Type} {l : List A} {g : A → String} (h : ∀ x, W (Place.binding act (g x))) :
    ∀ p ∈ l.map fun x => Place.binding act (g x), W p := by
  intro p hp
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
  exact h x

private theorem no_dests : ∀ p ∈ ([] : List Place), p.Unopened := fun _ no => nomatch no

private theorem one_dest {q : Place} (h : q.Unopened) : ∀ p ∈ [q], p.Unopened := by
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  exact h

private theorem no_dest : ∀ p, (none : Option Place) = some p → p.Unopened := fun _ no => nomatch no

private theorem some_dest {q : Place} (h : q.Unopened) : ∀ p, some q = some p → p.Unopened := fun _ is => by
  cases is
  exact h

/-- The names the construct table gives the bindings it writes: one keyed by a
position, a slot of a result list, or the one that holds a displaced value. -/
inductive Made : String → Prop
  | binder (x : String) (pos : SPos) : Made (binderName x pos)
  | hidden (x : String) (pos : SPos) : Made (hiddenName x pos)
  | listed (i : Nat) : Made s!"#list{i}"
  | displaced : Made displacedName

/-- The places a row may write besides the target of an assignment: a binding
the construct table names, and a place a reference in `R` leads to. -/
structure Puts (W : Place → Prop) (act : ActId) (R : ActId → String → Prop) : Prop where
  made : ∀ n, Made n → W (Place.binding act n)
  reached : ∀ p, RootOk R p → W p

/-- The place an assignment's target names may be written. -/
def TargetPuts (W : Place → Prop) (act : ActId) (R : ActId → String → Prop) (scope : List (String × String))
    (s : Tree) : Prop :=
  s.prod = "set_stmt" → ∀ p, s.kids.find? (·.prod == "place") = some p → ∀ q : KeyedPlace,
    Only (fun b n => R b n ∨ (b = act ∧ Base scope p n)) q.borrowed → PlacePaths.Below p q.place → W q.place

/-- A row may write anywhere where no one asks. -/
theorem Puts.any : Puts (fun _ => True) act R := ⟨fun _ _ => True.intro, fun _ _ => True.intro⟩

/-- What the walk takes of the library's definitions: each is entered at a point
of `Y`. -/
def Supplies (mk : SourcePt → List Passed → P) (prm : RowParams) (Y : P → Prop) : Prop :=
  ∀ caller at_ t entry, prm.target caller at_ = some t → t.kind = .supplied entry → Y (mk entry [])

/-- The entry of an instance, if the library supplies one, is such a point. -/
def Entered (mk : SourcePt → List Passed → P) (Y : P → Prop) (t : CallTarget) : Prop :=
  ∀ entry, t.kind = .supplied entry → Y (mk entry [])

/-! ## Controls and calls -/

theorem args_values {args : List (String × Held)} (h : ArgsOnly R args) : ∀ v ∈ args.map (·.2), Only R v := by
  intro v hv
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
  exact h a ha

private theorem ret_forms {vs : List Owned} : Forms Y R W (.finish (.ret vs)) := by
  refine .finish True.intro fun v hv => ?_
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
  exact owned_only w

private theorem finishing {c : Control P} (h : Forms Y R W (.finish c)) : Forms Y R W (.finish c) := h

theorem writeAll_forms {writes : List (Place × Held)} {next : Row P}
    (hw : ∀ w ∈ writes, w.1.Unopened ∧ W w.1 ∧ Only R w.2)
    (h : Forms Y R W next) : Forms Y R W (writeAll writes next) := by
  induction writes with
  | nil => exact h
  | cons w ws ih =>
    obtain ⟨p, v⟩ := w
    have one := hw (p, v) List.mem_cons_self
    exact .write one.1 one.2.1 one.2.2 (ih fun x hx => hw x (List.mem_cons_of_mem _ hx))

private theorem bound_args {refs : List String} {args : List (String × Held)} (h : ArgsOnly R args) :
    ArgsOnly R (boundArgs refs args) := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact h a ha
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact h b (List.mem_filter.mp hb).1

private theorem bound_names {refs : List String} {args : List (String × Held)} (h : ArgsNamed args) :
    ArgsNamed (boundArgs refs args) := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact h a ha
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact entry_unopened (h b (List.mem_filter.mp hb).1)

private theorem pass_names : ∀ {ps : List (String × PassMode)} {hs : List Held} {args : List (String × Held)},
    passArgs ps hs = .ok args → (∀ p ∈ ps, namesOpened p.1 = false) → ArgsNamed args
  | [], [], _, h, _ => by
    cases h
    intro a ha
    cases ha
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | (x, mode) :: ps, v :: hs, args, h, names => by
    rw [passArgs] at h
    split at h
    · cases h
    · rename_i rest found
      have more := pass_names found fun p hp => names p (List.mem_cons_of_mem _ hp)
      have first := names _ List.mem_cons_self
      split at h
      all_goals first
        | (cases h; done)
        | (cases h
           intro a ha
           rcases List.mem_cons.mp ha with rfl | ha
           · exact first
           · exact more a ha)

private theorem pass_args : ∀ {ps : List (String × PassMode)} {hs : List Held} {args : List (String × Held)},
    passArgs ps hs = .ok args → (∀ v ∈ hs, Only R v) → ArgsOnly R args
  | [], [], _, h, _ => by
    cases h
    intro a ha
    cases ha
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | (x, mode) :: ps, v :: hs, args, h, only => by
    rw [passArgs] at h
    split at h
    · cases h
    · rename_i rest found
      have more := pass_args found fun v hv => only v (List.mem_cons_of_mem _ hv)
      have first := only _ List.mem_cons_self
      split at h
      all_goals first
        | (cases h; done)
        | (cases h
           intro a ha
           rcases List.mem_cons.mp ha with rfl | ha
           · exact first
           · exact more a ha)

theorem passed_forms {ps : List (String × PassMode)} {hs : List Held} {k : List (String × Held) → Row P}
    (values : ∀ v ∈ hs, Only R v)
    (hk : ∀ args, ArgsOnly R args → ((∀ p ∈ ps, namesOpened p.1 = false) → ArgsNamed args) →
      Forms Y R W (k args)) :
    Forms Y R W (withPassed ps hs k) := by
  unfold withPassed
  split
  · rename_i passed
    exact hk _ (bound_args (pass_args passed values)) fun names => bound_names (pass_names passed names)
  · exact .outside _

variable {mk : SourcePt → List Passed → P}

/-- The places a host writes are those the arguments of its parameters
select. -/
private theorem written_unopened {args : List (String × Held)} (h : ArgsOnly R args) {writes : List String} :
    ∀ p ∈ writes.flatMap fun x => ((args.lookup x).bind (·.targets)).getD [], p.Unopened := by
  intro p hp
  obtain ⟨x, _, hp⟩ := List.mem_flatMap.mp hp
  cases found : args.lookup x with
  | none =>
    rw [found] at hp
    exact absurd hp (by simp)
  | some v =>
    rw [found] at hp
    exact (h _ (StateProof.mem_of_lookup _ found) p (List.mem_append_left _ hp)).free.unopened

theorem enter_forms {t : CallTarget} (lib : Entered mk Y t) {hs : List Held} (values : ∀ v ∈ hs, Only R v)
    {dest : Place} (to : dest.Unopened) {resume : Option P} : Forms Y R W (enterTarget mk t hs dest resume) := by
  unfold enterTarget
  refine passed_forms values fun args ha _ => ?_
  cases resume with
  | none => exact .outside _
  | some r =>
    cases kind : t.kind with
    | supplied entry => exact .finish ⟨.inr (lib entry kind), one_dest to⟩ (args_values ha)
    | host fn writes ends =>
      dsimp only
      repeat' first
        | exact .outside _
        | exact .finish ⟨to, written_unopened ha⟩ no_values
        | exact .finish True.intro no_values
        | split

theorem apply_forms {op : ObjectOp} {h : Held} {dest : Place} (to : dest.Unopened) {next : P} :
    Forms Y R W (op.apply h dest next) := by
  cases op with
  | create kind walk =>
    cases h with
    | owned v => exact .finish to no_values
    | ref _ _ => exact .outside _
    | range _ _ _ => exact .outside _
  | share =>
    cases h with
    | owned v => exact .outside _
    | range _ _ _ => exact .outside _
    | ref q ks =>
      simp only [ObjectOp.apply]
      refine .any fun x => ?_
      split
      · exact .finish to no_values
      · exact .outside _

theorem edge_forms {f : SourceFn} {fromPos : SPos} {ph : Nat} {established : List String} {target : Option Arrival}
    {first : List (Place × (Owned → List ObjId))} {own : List String} :
    Forms Y R W (edge mk prm posInfo f act fromPos ph established target first own) := by
  unfold edge
  dsimp only
  repeat' first
    | exact .outside _
    | exact .finish True.intro no_values
    | split

private theorem takeOne_forms {p : Place} {copy : Option Bool} {k : Held → Row P} (hp : RootFree p)
    (hk : ∀ h : Held, Only R h → Forms Y R W (k h)) : Forms Y R W (takeOne p copy k) := by
  cases copy with
  | none => exact .outside _
  | some copy =>
    cases copy with
    | false => exact .consume hp hk
    | true => exact .read hp hk

private theorem takeHeld_forms {ps : List (Place × Option Bool)} {k : List Held → Row P}
    (hp : ∀ e ∈ ps, RootFree e.1) (hk : ∀ hs : List Held, (∀ v ∈ hs, Only R v) → Forms Y R W (k hs)) :
    Forms Y R W (takeHeld ps k) := by
  induction ps generalizing k with
  | nil => exact hk [] no_values
  | cons e ps ih =>
    exact takeOne_forms (hp e List.mem_cons_self) fun h hh =>
      ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)) fun hs hhs => hk (h :: hs) (cons_values hh hhs)

private theorem propagate_forms {outcome : Owned → Except String (Bool × Owned)} {onOk : Owned → Row P}
    {onErr : Held → Row P} (ok : ∀ x, Forms Y R W (onOk x)) (err : ∀ h : Held, Only R h → Forms Y R W (onErr h))
    (h : Held) : Forms Y R W (propagateCont outcome onOk onErr h) := by
  cases h with
  | owned v =>
    simp only [propagateCont]
    split
    · exact ok _
    · exact err _ (owned_only _)
    · exact .outside _
  | ref _ _ => exact .outside _
  | range _ _ _ => exact .outside _

/-! ## Names the machine reads -/

theorem hash_free {x : String} (h : x.toList.head? = some '#') (opened : namesOpened x = false) : ArgFree x := by
  refine ⟨fun z eq => ?_, opened⟩
  rw [← eq, String.toList_append] at h
  have first : some '%' = some '#' := h
  cases first

private theorem hidden_free (x : String) (pos : SPos) : RootFree (Place.binding act (hiddenName x pos)) := by
  intro a n is
  cases is
  refine (hash_free ?_ (hidden_unopened x pos)).readable
  obtain ⟨more, chars⟩ := binder_starts ("#" ++ x) pos
  show (binderName ("#" ++ x) pos).toList.head? = some '#'
  rw [← chars, String.toList_append] <;> rfl

private theorem named_free {n : String} (h : ArgFree n) : RootFree (Place.binding act n) := by
  intro a m is
  cases is
  exact h.readable

private theorem list_free (i : Nat) : RootFree (listSlot act i) := by
  intro a n is
  have opened := slot_unopened i a n is
  cases is
  refine (hash_free ?_ opened).readable
  show ("#list" ++ toString i).toList.head? = some '#'
  rw [String.toList_append, show "#list".toList = ['#', 'l', 'i', 's', 't'] by decide] <;> rfl

private theorem kept_free {n : Nat} {pos : SPos} {copies : Nat → Option Bool} :
    ∀ e ∈ (((List.range n).map fun i => Place.binding act (hiddenName s!"ret{i}" pos)).zip (List.range n)).map
      (fun (p, i) => (p, copies i)), RootFree e.1 := by
  intro e he
  obtain ⟨⟨p, i⟩, mem, rfl⟩ := List.mem_map.mp he
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.of_mem_zip mem).1
  exact hidden_free _ _

private theorem listed_free {n : Nat} {copies : Nat → Option Bool} :
    ∀ e ∈ (List.range n).map fun i => (listSlot act i, copies i), RootFree e.1 := by
  intro e he
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
  exact list_free i

/-! ## The values a statement writes -/

private theorem zipped {ps : List Place} {hs : List Held} (names : ∀ p ∈ ps, p.Unopened) (puts : ∀ p ∈ ps, W p)
    (h : ∀ v ∈ hs, Only R v) : ∀ w ∈ ps.zip hs, w.1.Unopened ∧ W w.1 ∧ Only R w.2 :=
  fun _ hw => ⟨names _ (List.of_mem_zip hw).1, puts _ (List.of_mem_zip hw).1, h _ (List.of_mem_zip hw).2⟩

private theorem packed {ps : List Place} {vs : List Owned} (names : ∀ p ∈ ps, p.Unopened)
    (puts : ∀ p ∈ ps, W p) :
    ∀ w ∈ ps.zip (vs.map Held.owned), w.1.Unopened ∧ W w.1 ∧ Only R w.2 := by
  intro w hw
  refine ⟨names _ (List.of_mem_zip hw).1, puts _ (List.of_mem_zip hw).1, ?_⟩
  obtain ⟨o, _, eq⟩ := List.mem_map.mp (List.of_mem_zip hw).2
  rw [← eq]
  exact owned_only o

private theorem state_only {o : ObjId} : Only R (.ref ⟨.state o, []⟩) :=
  ref_only (fun _ _ is => nomatch is) fun _ no => nomatch no

private theorem stated (puts : Puts W act R) {ts : List (String × Tree)} {os : List ObjId} {pos : SPos} :
    ∀ w ∈ (ts.zip os).map fun t => (Place.binding act (binderName t.1.1 pos), Held.ref ⟨.state t.2, []⟩),
      w.1.Unopened ∧ W w.1 ∧ Only R w.2 := by
  intro w hw
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw
  exact ⟨binding_unopened (binder_unopened _ _), puts.made _ (.binder _ _), state_only⟩

private theorem parted (puts : Puts W act R) {fbs : List (String × String)} {pos : SPos} {v : Owned}
    {fields : List String} :
    ∀ w ∈ fbs.filterMap fun (fld, b) =>
        (fields.findIdx? (· == fld)).bind fun i =>
          ((partsOf v)[i]?.bind id).map fun pv => (Place.binding act (binderName b pos), Held.owned pv),
      w.1.Unopened ∧ W w.1 ∧ Only R w.2 := by
  intro w hw
  obtain ⟨⟨fld, b⟩, _, e⟩ := List.mem_filterMap.mp hw
  obtain ⟨i, _, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨pv, _, rfl⟩ := Option.map_eq_some_iff.mp e
  exact ⟨binding_unopened (binder_unopened _ _), puts.made _ (.binder _ _), owned_only pv⟩

private theorem nowhere : ∀ q, (none : Option KeyedPlace) = some q → Only R q.borrowed := fun _ e => by cases e

private theorem selected {p : KeyedPlace} (h : Only R p.borrowed) : ∀ q, some p = some q → Only R q.borrowed :=
  fun _ e => by
    cases e
    exact h

/-- The bindings an arm writes: owned payloads, or references below the place
the scrutinee takes. -/
private theorem armed (puts : Puts W act R) {arms : List Tree} {k : Nat} {v : Owned} {blk : SPos}
    {through : Option KeyedPlace}
    (ht : ∀ q, through = some q → Only R q.borrowed) :
    ∀ w ∈ (match arms[k]?, (arms[k]?.bind fun a => firstLeaf? a.kids) with
      | some a, some _ =>
        match prm.arm src a with
        | some (_, fields) =>
          (armBinders a).filterMap fun (fld, b) =>
            (fields.findIdx? (· == fld)).bind fun i =>
              ((partsOf v)[i]?.bind id).map fun pv =>
                (Place.binding act (binderName b blk), match through with
                  | some q => (q.below [i]).borrowed
                  | none => Held.owned pv)
        | _ => []
      | _, _ => [] : List (Place × Held)), w.1.Unopened ∧ W w.1 ∧ Only R w.2 := by
  intro w hw
  split at hw
  · split at hw
    · obtain ⟨⟨fld, b⟩, _, e⟩ := List.mem_filterMap.mp hw
      obtain ⟨i, _, e⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨pv, _, rfl⟩ := Option.map_eq_some_iff.mp e
      refine ⟨binding_unopened (binder_unopened _ _), puts.made _ (.binder _ _), ?_⟩
      cases through with
      | none => exact owned_only pv
      | some q => exact keyed (p := q) rfl (ht q rfl)
    · cases hw
  · cases hw

/-! ## The statement's row -/

section Statements

variable (free : ScopeFree scope)
include free

theorem call_forms {g : SourceFn} {as : List (String × Tree)} {dests : List Place} {resume : Option P}
    (ok : Arguments (AtomOk prm src scope (R act)) as) (names : ∀ a ∈ as, OpenName a.1)
    (to : ∀ d ∈ dests, d.Unopened) : Forms Y R W (callRow mk prm src act scope fuel g as dests resume) := by
  unfold callRow
  refine args_forms free ok (fun a ha => (names a ha).bound) fun args ha named => ?_
  cases resume with
  | none => exact .outside _
  | some r => exact .finish ⟨.inl (bound_names named), to⟩ (args_values (bound_args ha))

/-- The place an assignment writes. -/
private theorem target_set {s p : Tree} {k : KeyedPlace → Row P} (sets : TargetPuts W act R scope s)
    (kind : s.prod = "set_stmt") (found : s.kids.find? (·.prod == "place") = some p)
    (hk : ∀ q : KeyedPlace, RootFree q.place → W q.place → Forms Y R W (k q)) :
    Forms Y R W (withPlace prm src act scope fuel p k) :=
  place_set free fun q hq below => hk q (Only.place hq).free (sets kind p found q hq below)

theorem target_forms {t : CallTarget} (lib : Entered mk Y t) {as : List Tree} {dest : Place} {resume : Option P}
    (ok : ∀ a ∈ as, AtomOk prm src scope (R act) a) (to : dest.Unopened) :
    Forms Y R W (targetRow mk prm src act scope fuel t as dest resume) :=
  atoms_forms free ok fun _ values => enter_forms lib values to

private theorem taken_forms {place : Tree} {moves : Bool} {enter : Place → Held → Row P}
    (hk : ∀ q, RootFree q → ∀ h : Held, Only R h → Forms Y R W (enter q h)) :
    Forms Y R W (takeUpdated prm src act scope fuel place moves enter) := by
  unfold takeUpdated
  refine place_any free fun q hq => ?_
  split
  · exact .consume hq (hk q.place hq)
  · exact .read hq (hk q.place hq)

private theorem update_forms {u : UpdateCall} {resume : Option P}
    (ok : Arguments (AtomOk prm src scope (R act)) u.rest)
    (names : OpenName u.param ∧ ∀ a ∈ u.rest, OpenName a.1) :
    Forms Y R W (updateRow mk prm src act scope fuel u resume) := by
  unfold updateRow
  refine taken_forms free fun q hq v hv =>
    args_forms free ok (fun a ha => (names.2 a ha).bound) fun args ha named => ?_
  cases resume with
  | none => exact .outside _
  | some r =>
    refine .finish ⟨.inl (bound_names fun a mem => ?_), one_dest hq.unopened⟩
      (args_values (bound_args fun a mem => ?_))
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact names.1.bound
      · exact named a mem
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact hv
      · exact ha a mem

private theorem targetUpdate_forms {u : TargetUpdate} (lib : Entered mk Y u.target) {resume : Option P}
    (ok : ∀ a ∈ u.rest, AtomOk prm src scope (R act) a) :
    Forms Y R W (targetUpdateRow mk prm src act scope fuel u resume) := by
  unfold targetUpdateRow
  exact taken_forms free fun _ hq _ hv => atoms_forms free ok fun _ values =>
    enter_forms lib (cons_values hv values) hq.unopened

private theorem startTarget_forms {t : CallTarget} (lib : Entered mk Y t) {as : List Tree} {dest : Option Place}
    {resume : Option P} (ok : ∀ a ∈ as, AtomOk prm src scope (R act) a) (to : ∀ d, dest = some d → d.Unopened) :
    Forms Y R W (startTargetRow mk prm src act scope fuel t as dest resume) := by
  unfold startTargetRow
  refine atoms_forms free ok fun _ values => passed_forms values fun args ha _ => ?_
  repeat' first
    | exact .outside _
    | exact .finish ⟨.inr (lib _ (by assumption)), to⟩ (args_values ha)
    | split

private theorem tail_forms {pt : SourcePt} {f : SourceFn} (own : FnNames f) {as : List Tree}
    (ok : ∀ a ∈ as, AtomOk prm src scope (R act) a) :
    Forms Y R W (tailRow mk prm src posInfo pt act scope fuel f as) := by
  unfold tailRow
  refine atoms_forms free ok fun _ values => passed_forms values fun args ha named =>
    .finish (named fun p hp => ?_) (args_values ha)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
  exact (own.params x hx).bound

end Statements

/-- Close that the operands of an expression a statement's row evaluates are
its own. -/
local macro "args_fit " fits:term : tactic => `(tactic|
  first
    | exact Fits.expr $fits _ (by assumption) (tested (by assumption) (by decide))
    | exact Fits.right $fits (by assumption) _ _ (.inl (by assumption)) (by assumption)
    | exact Fits.right $fits (by assumption) _ _ (.inr (by assumption)) (by assumption)
    | exact Fits.value $fits _ _ (by assumption) (by assumption)
    | exact Fits.tuple $fits (by assumption) _ (by assumption)
    | exact Fits.alone $fits (by assumption) _ _ (by assumption)
    | exact Fits.exprs $fits (by assumption) _ (one_of (by assumption)))

private theorem instance_entered (lib : Supplies mk prm Y) {caller : String} {marked : Option String} {e : Tree}
    {t : CallTarget} {as : List Tree} (h : instanceOf? prm src caller marked e = some (t, as)) : Entered mk Y t := by
  obtain ⟨at_, given⟩ := instanceOf?_target h
  exact fun entry kind => lib _ _ _ entry given kind

private theorem bound_entered (lib : Supplies mk prm Y) {caller : String} {marked : Option String} {o : Option Tree}
    {t : CallTarget} {as : List Tree}
    (h : (o.bind fun c => instanceOf? prm src caller marked (.node "expr" [c])) = some (t, as)) : Entered mk Y t := by
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp h
  exact instance_entered lib found

private theorem update_entered (lib : Supplies mk prm Y) {caller : String} {u : TargetUpdate}
    (h : targetUpdateOf? prm src caller s = some u) : Entered mk Y u.target := by
  unfold targetUpdateOf? at h
  split at h
  · rename_i found
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
    split at h
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact instance_entered lib found
    · cases h
  · cases h

private theorem foundOf {n k : Tree} {q : Tree → Bool} (is : n.kids.find? q = some k) (h : n.Clean) : k.Clean :=
  SourceNames.found h is

/-- The expressions a statement's row evaluates have open names, as the
statement has. -/
private structure Neat (s : Tree) : Prop where
  expr : ∀ e, s.kids.find? (·.prod == "expr") = some e → e.Clean
  exprs : ∀ e ∈ s.kids.filter (·.prod == "expr"), e.Clean
  alone : ∀ c l, s.kids = c :: l → (Tree.node "expr" [c]).Clean
  tuple : ∀ c, s.kids.find? (·.prod == "call") = some c → (Tree.node "expr" [c]).Clean
  value : ∀ v e, valueForm? s = some v → v.kids.find? (·.prod == "expr") = some e → e.Clean
  right : ∀ r e, s.kids.find? (·.prod == "ordinary_let_rhs") = some r ∨
    s.kids.find? (·.prod == "propagate_let_rhs") = some r → r.kids.find? (·.prod == "expr") = some e → e.Clean

private theorem neat_of (h : s.Clean) : Neat s where
  expr _ is := foundOf is h
  exprs _ mem := SourceNames.kid h (List.mem_filter.mp mem).1
  alone _ _ is := SourceNames.single (SourceNames.first h is)
  tuple _ is := SourceNames.single (foundOf is h)
  value _ _ form is := foundOf is (SourceNames.value h form)
  right _ _ side is := side.elim (fun r => foundOf is (foundOf r h)) fun r => foundOf is (foundOf r h)

private theorem displaced_unopened : namesOpened displacedName = false := by decide +kernel

/-- Close that an expression a statement's row reads has open names. -/
local macro "tree_clean " neat:term : tactic => `(tactic|
  first
    | exact Neat.expr $neat _ (by assumption)
    | exact Neat.right $neat _ _ (.inl (by assumption)) (by assumption)
    | exact Neat.right $neat _ _ (.inr (by assumption)) (by assumption)
    | exact Neat.value $neat _ _ (by assumption) (by assumption)
    | exact Neat.tuple $neat _ (by assumption)
    | exact Neat.alone $neat _ _ (by assumption)
    | exact Neat.exprs $neat _ (one_of (by assumption)))

/-- Close that a place a statement's row writes has no opened state's name. -/
local macro "place_unopened" : tactic => `(tactic|
  first
    | with_reducible exact RootFree.unopened (by assumption)
    | with_reducible exact binding_unopened (hidden_unopened _ _)
    | with_reducible exact binding_unopened (binder_unopened _ _)
    | with_reducible exact slot_unopened _
    | with_reducible exact binding_unopened displaced_unopened)

/-- Close that a place a statement's row writes is one it may. -/
local macro "place_put " puts:term : tactic => `(tactic|
  first
    | with_reducible assumption
    | with_reducible exact Puts.made $puts _ (.hidden _ _)
    | with_reducible exact Puts.made $puts _ (.binder _ _)
    | with_reducible exact Puts.made $puts _ .displaced)

/-- Close that bindings a statement's row writes for a list are ones it may. -/
local macro "names_put " puts:term : tactic => `(tactic|
  (with_reducible refine put_names ?_
   intro _
   place_put $puts))

/-- Close that bindings a statement's row writes for a list have none. -/
local macro "names_unopened" : tactic => `(tactic|
  (with_reducible refine mapped ?_
   intro _
   first
     | with_reducible exact hidden_unopened _ _
     | with_reducible exact binder_unopened _ _))

/-- Close that places a statement's row writes in turn have none. -/
local macro "places_unopened" : tactic => `(tactic|
  first
    | with_reducible exact no_dests
    | names_unopened
    | exact one_dest (by place_unopened))

/-- Close that a value a statement's row writes is one the row may. -/
local macro "value_only" : tactic => `(tactic|
  first
    | with_reducible assumption
    | exact owned_only _
    | assumption)

set_option maxHeartbeats 2000000 in
theorem stmt_forms {f : SourceFn} {pt : SourcePt} {pi : PosInfo} (lib : Supplies mk prm Y) (puts : Puts W act R)
    (sets : TargetPuts W act R pi.scope pi.stmt)
    (fns : SourceNames.Fns src) (own : FnNames f) (clean : pi.stmt.Clean) (free : ScopeFree pi.scope)
    (fits : Fits (AtomOk prm src pi.scope (R act)) pi.stmt) :
    Forms Y R W (stmtRow mk prm src posInfo pt act f pi) := by
  have pick : ∀ {c : Prop} [Decidable c] {a b : Row P}, Forms Y R W a → Forms Y R W b →
      Forms Y R W (if c then a else b) := by
    intro c _ a b ha hb
    split
    · exact ha
    · exact hb
  have neat := neat_of clean
  simp only [stmtRow, routeReturn]
  refine pick edge_forms ?_
  -- As in `SourceCopies.lean`, each alternative first matches the row's head
  -- without unfolding, so that one that does not apply fails at once.
  repeat' first
    | with_reducible exact .outside _
    | with_reducible exact edge_forms
    | (with_reducible refine apply_forms ?_
       place_unopened)
    | (with_reducible refine finishing ?_
       first
         | with_reducible exact ret_forms
         | exact .finish True.intro no_values
         | exact .finish ⟨.inl (by assumption), no_dest⟩ (args_values (by assumption))
         | exact .finish ⟨.inl (by assumption), some_dest (by place_unopened)⟩ (args_values (by assumption))
         | dsimp only
         | split)
    | (with_reducible refine call_forms free ?_ ?_ ?_
       · exact called (by assumption) (by args_fit fits)
       · exact SourceNames.call_open fns (by assumption) (by tree_clean neat)
       · places_unopened)
    | (with_reducible refine update_forms free ?_ ?_
       · exact updated (by assumption) fun _ is => Fits.expr fits _ is (tested (by assumption) (by decide))
       · exact SourceNames.update_open fns clean (by assumption))
    | (with_reducible refine targetUpdate_forms free ?_ ?_
       · exact update_entered lib (by assumption)
       · exact updatedAt (by assumption) fun _ is => Fits.expr fits _ is (tested (by assumption) (by decide)))
    | (with_reducible refine tail_forms free own ?_
       exact tailed (by assumption) (by args_fit fits))
    | (with_reducible refine target_forms free ?_ ?_ ?_
       · first
           | exact instance_entered lib (by assumption)
           | exact bound_entered lib (by assumption)
       · first
           | exact placed (by assumption) (by args_fit fits)
           | exact placedIn (by assumption) (Fits.tuple fits (by assumption))
       · place_unopened)
    | (with_reducible refine startTarget_forms free ?_ ?_ ?_
       · exact instance_entered lib (by assumption)
       · exact placed (by assumption) (by args_fit fits)
       · first
           | exact no_dest
           | exact some_dest (by place_unopened))
    | (with_reducible refine propagate_forms ?_ ?_ _ <;> intros)
    | (with_reducible refine writeAll_forms ?_ ?_
       · first
           | (with_reducible refine packed ?_ ?_
              · names_unopened
              · names_put puts)
           | (with_reducible refine zipped ?_ ?_ ?_
              · names_unopened
              · names_put puts
              · first
                  | with_reducible assumption
                  | with_reducible exact cons_values (by value_only) no_values)
           | exact armed puts (through := none) nowhere
           | exact armed puts (through := some _) (selected (by assumption))
           | exact stated puts
           | exact parted puts)
    | (with_reducible refine .write ?_ ?_ ?_ ?_
       · place_unopened
       · place_put puts
       · value_only)
    | (with_reducible refine takeHeld_forms ?_ ?_
       · first
           | exact kept_free
           | exact listed_free
       intro _ _)
    | (with_reducible refine takeOne_forms ?_ ?_
       · exact hidden_free _ _
       intro _ _)
    | (with_reducible refine .consume ?_ ?_
       · assumption
       intro _ _)
    | (with_reducible refine .read ?_ ?_
       · first
           | assumption
           | with_reducible exact hidden_free _ _
           | exact named_free (fits.counted (by assumption) _)
       intro _ _)
    | (with_reducible refine .any ?_; intro _)
    | (with_reducible refine args_forms free ?_ ?_ ?_
       · exact spawned (by assumption) (by args_fit fits)
       · exact fun a ha => (SourceNames.spawn_open fns (by assumption) (by tree_clean neat) a ha).bound
       intro _ _ _)
    | (with_reducible refine handles_forms free ?_; intro _)
    | (with_reducible refine place_forms free ?_ ?_
       · exact through_ok (by assumption) (by args_fit fits)
       intro _ _)
    | (with_reducible refine target_set free sets (by assumption) (by assumption) ?_; intro _ _ _)
    | (with_reducible refine place_any free ?_; intro _ _)
    | (with_reducible refine atom_any free ?_; intro _)
    | (with_reducible refine expr_forms free puts.reached ?_ ?_
       · first
           | args_fit fits
           | exact dispatched_ok (by assumption) (by args_fit fits)
       intro _ _)
    | (with_reducible refine exprs_forms free puts.reached ?_ ?_
       · exact Fits.exprs fits (by assumption)
       intro _ _)
    | dsimp only
    | split

theorem hold_forms {pt : SourcePt} {pi : PosInfo} {m : PartMove} (puts : Puts W act R) (free : ScopeFree pi.scope)
    (ok : ∀ a ∈ m.held, AtomOk prm src pi.scope (R act) a.2) (second : Nat) :
    Forms Y R W (holdRow mk prm src pt act pi m second) := by
  unfold holdRow
  split
  · exact .outside _
  · revert ok
    generalize m.held = held
    intro ok
    induction held with
    | nil => exact .finish True.intro no_values
    | cons entry _ ih =>
      obtain ⟨x, a⟩ := entry
      simp only [holdAll]
      exact atom_forms free (ok (x, a) List.mem_cons_self) fun v hv =>
        .write (binding_unopened (binder_unopened _ _)) (puts.made _ (.binder _ _)) hv
          (ih fun e he => ok e (List.mem_cons_of_mem _ he))

private theorem value_forms {pt : SourcePt} {next : P} {e : Tree} {i : Nat} (lib : Supplies mk prm Y)
    (puts : Puts W act R) (fns : SourceNames.Fns src) (clean : e.Clean) (free : ScopeFree scope)
    (ok : Args (AtomOk prm src scope (R act)) e) :
    Forms Y R W (match callOf prm src e with
      | some (g, as) => callRow mk prm src act scope fuel g as [listSlot act i] (some next)
      | none =>
        match instanceOf? prm src pt.fn none e with
        | some (t, as) => targetRow mk prm src act scope fuel t as (listSlot act i) (some next)
        | none =>
          match objectOf prm src e with
          | some (op, [a]) => withAtom prm src act scope fuel a fun h => op.apply h (listSlot act i) next
          | some _ => .outside "an object's creation or share with other than one argument"
          | none => withExpr prm src act scope fuel e fun h => .write (listSlot act i) h (.finish (.goto next))) := by
  repeat' first
    | exact .outside _
    | exact call_forms free (called (by assumption) ok) (SourceNames.call_open fns (by assumption) clean)
        (one_dest (slot_unopened i))
    | exact target_forms free (instance_entered lib (by assumption)) (placed (by assumption) ok) (slot_unopened i)
    | exact atom_any free fun _ => apply_forms (slot_unopened i)
    | exact expr_forms free puts.reached ok fun _ hh =>
        .write (slot_unopened i) (puts.made _ (.listed i)) hh (.finish True.intro no_values)
    | split

/-- What the source owes of an expression of a result list that holds a call. -/
structure Listed (prm : RowParams) (src : Source) (N : String → Prop) (pt : SourcePt) (pi : PosInfo) (e : Tree) :
    Prop where
  whole : Args (AtomOk prm src pi.scope N) e
  held : ∀ m, partMove? pi.scope (.node "return_stmt" [e]) = some m →
    ∀ a ∈ m.held, AtomOk prm src pi.scope N a.2
  second : ∀ i m, partMove? pi.scope (.node "return_stmt" [e]) = some m →
    ScopeFree ((listedItem pi.scope i e).names pt.pos m ++ pi.scope) ∧
      Args (AtomOk prm src ((listedItem pi.scope i e).names pt.pos m ++ pi.scope) N) ((rowExprs m.stmt).headD e)

/-- The expression a part move leaves of one of a result list. -/
private theorem moved_clean (h : s.Clean) (he : e.Clean) : ((rowExprs s).headD e).Clean := by
  cases eq : rowExprs s with
  | nil => exact he
  | cons x xs => exact SourceNames.rowExprs_clean h x (by rw [eq]; exact List.mem_cons_self)

theorem list_forms {pt : SourcePt} {pi : PosInfo} {es : List Tree} {i : Nat} {second : Bool}
    (lib : Supplies mk prm Y) (puts : Puts W act R) (fns : SourceNames.Fns src) (clean : ∀ e ∈ es, e.Clean)
    (plain : ScopePlain pi.scope) (free : ScopeFree pi.scope) (ok : ∀ e ∈ es, Listed prm src (R act) pt pi e) :
    Forms Y R W (listRow mk prm src pt act pi es i second) := by
  unfold listRow
  split
  · exact .outside _
  · rename_i e found
    have one := ok e (List.mem_of_getElem? found)
    have tidy := clean e (List.mem_of_getElem? found)
    dsimp only
    split
    · exact value_forms lib puts fns tidy free one.whole
    · rename_i m moves
      split
      · have rest := (SourceNames.partMove_plain plain (SourceNames.single tidy) moves).1
        exact value_forms lib puts fns (moved_clean rest tidy) (one.second i m moves).1 (one.second i m moves).2
      · refine hold_forms puts free ?_ _
        intro a ha
        obtain ⟨x, hx, eq⟩ := PartMove.original_mem (m := m) (index := some i) ha
        rw [← eq]
        exact one.held m moves x hx

/-- What the source owes of the statement at a point: its atoms fit in the scope
their row reads them in, that of the second row where the statement moves a
part. -/
structure PointFits (prm : RowParams) (src : Source) (N : String → Prop) (pt : SourcePt) (pi : PosInfo) :
    Prop where
  free : ScopeFree pi.scope
  whole : statementMove? prm src pt.fn pi.scope pi.stmt = none → Fits (AtomOk prm src pi.scope N) pi.stmt
  held : ∀ m, statementMove? prm src pt.fn pi.scope pi.stmt = some m → ∀ a ∈ m.held, AtomOk prm src pi.scope N a.2
  second : ∀ m, statementMove? prm src pt.fn pi.scope pi.stmt = some m → ScopeFree (m.names pt.pos ++ pi.scope) ∧
    Fits (AtomOk prm src (m.names pt.pos ++ pi.scope) N) m.stmt
  listed : ∀ ph es i second, listStage? prm src pt.fn pi.stmt ph = some (es, i, second) →
    ∀ e ∈ es, Listed prm src N pt pi e

/-- The target of the statement at a point may be written by its one row, or by
its second where the statement moves a part. -/
def PointPuts (prm : RowParams) (src : Source) (W : Place → Prop) (act : ActId) (R : ActId → String → Prop)
    (pt : SourcePt) (pi : PosInfo) : Prop :=
  (statementMove? prm src pt.fn pi.scope pi.stmt = none → TargetPuts W act R pi.scope pi.stmt) ∧
    ∀ m, statementMove? prm src pt.fn pi.scope pi.stmt = some m → TargetPuts W act R (m.names pt.pos ++ pi.scope) m.stmt

theorem PointPuts.any {pt : SourcePt} {pi : PosInfo} : PointPuts prm src (fun _ => True) act R pt pi :=
  ⟨fun _ _ _ _ _ _ _ => True.intro, fun _ _ _ _ _ _ _ _ => True.intro⟩

theorem source_forms {pt : SourcePt} {f : SourceFn} (lib : Supplies mk prm Y) (fns : SourceNames.Fns src)
    (puts : Puts W act R)
    (sets : src.fn? pt.fn = some f → ∀ pi, posInfo f pt.pos = some pi → PointPuts prm src W act R pt pi)
    (ok : pt.caller = none → src.fn? pt.fn = some f → ∀ pi, posInfo f pt.pos = some pi →
      PointFits prm src (R act) pt pi) (fn : src.fn? pt.fn = some f) :
    Forms Y R W (sourceRowWith mk prm src posInfo pt act) := by
  cases caller : pt.caller with
  | some a =>
    simp only [sourceRowWith, caller]
    exact .outside _
  | none =>
    cases info : posInfo f pt.pos with
    | none =>
      simp only [sourceRowWith, caller, fn, info]
      exact .outside _
    | some pi =>
      have fits := ok caller fn pi info
      have sets := sets fn pi info
      have own := SourceNames.fnOf fns fn
      have tidy := SourceNames.posInfo_plain own info
      cases stage : listStage? prm src pt.fn pi.stmt pt.phase with
      | some listed =>
        obtain ⟨es, i, second⟩ := listed
        simp only [sourceRowWith, caller, fn, info, stage]
        exact list_forms lib puts fns (SourceCopies.listStage_clean tidy.stmt stage) tidy.scope fits.free
          (fits.listed _ _ _ _ stage)
      | none =>
        cases moves : statementMove? prm src pt.fn pi.scope pi.stmt with
        | none =>
          simp only [sourceRowWith, caller, fn, info, stage, moves]
          exact stmt_forms lib puts (sets.1 moves) fns own tidy.stmt fits.free (fits.whole moves)
        | some m =>
          by_cases start : pt.phase = 0
          · simp only [sourceRowWith, caller, fn, info, stage, moves, ite_eq_left start]
            exact hold_forms puts fits.free (fits.held m moves) _
          · have row := stmt_forms (mk := mk) (act := act) (R := R) (W := W) (f := f)
              (pt := { pt with phase := if pt.phase = afterPartMove then 0 else pt.phase })
              (pi := { pi with stmt := m.stmt, scope := m.names pt.pos ++ pi.scope }) lib puts
              (sets.2 m moves) fns own
              (SourceNames.partMove_plain tidy.scope tidy.stmt (statementMove_some moves)).1
              (fits.second m moves).1 (fits.second m moves).2
            simp only [sourceRowWith, caller, fn, info, stage, moves, ite_eq_right start]
            simpa only [caller] using row

#print axioms stmt_forms
#print axioms source_forms

end Kernel.DescribeProof.RowTargets

module

public import Whitefoot.ConcurrencyProof.StrandOrigins
public import Whitefoot.OwnProofs.CallCover
public import Whitefoot.OwnProofs.CallEntry
public import Whitefoot.OwnProofs.CreationTrail
public import Whitefoot.OwnProofs.ExitActs
public import Whitefoot.OwnProofs.HandleMoves
public import Whitefoot.OwnProofs.RowCreate
public import Whitefoot.OwnProofs.RowPrefixBindings
public import Whitefoot.OwnProofs.StateRuns
public import Whitefoot.OwnProofs.StatementBindingsTyped
public import Whitefoot.OwnProofs.StrandJoins
public import Whitefoot.OwnProofs.TypedHandles

/-!
# The handles a machine holds name objects of their types

`Typed R H m` says that every handle machine `m` holds at a place with a type
names an object the list `H` has at that type: below the bindings the frames
declare, below the state of an
object of `H`, and in the result of a strand still to be joined, at the type of
the binding that receives it; and that a statement binding is declared with the
type `H` has of the shared object it names. The kind and the type are those the
handle's own type names, so the type is that at which a statement on a shared
object reads its state.

`says` is the part of it about the store, which the parts of a step keep
(`HandleMoves.Moves`), and `Typed.passed` gives what the machine before a step
says at the types of the frames after it.
-/

@[expose] public section


namespace Kernel
namespace HandleTypes

open HandleMoves StrandJoins StatementBindings HandleCount Strands

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m₂ : Machine P}
  {H H' : List (ObjId × ObjKind × Ty)} {hist : Option (List (ObjId × ObjKind × Ty))} {xs : List (Strand P)} {s t : Store}

/-- Function `fn` gives binding `x` of its activations type `t`: it declares
the binding, in own mode. -/
def Named (R : SeqRun C P Ty) (fn : Nat) (x : String) (t : Ty) : Prop :=
  ∃ b, R.prog[fn]? = some b ∧ b.decl? x = some (t, .own)

/-- The types of the roots of the strands `xs`: of a frame's binding, what its
function gives it; of a binding of the entry's caller, the type its caller
gives it; and of an object's state or frozen value, the type `H` has of it. -/
def TypedRoot (R : SeqRun C P Ty) (H : List (ObjId × ObjKind × Ty)) (xs : List (Strand P)) : Root → Ty → Prop
  | .binding a x, t =>
    (∃ y ∈ xs, ∃ c ∈ y.frames, c.act = a ∧ ∃ fn k, R.nodeOf c.point = some (fn, k) ∧ Named R fn x t) ∨
      R.nodeOf.callerTy (.binding a x) = some t
  | .state o, t => (o, .shared, t) ∈ H
  | .frozen o, t => (o, .frozen, t) ∈ H
  | _, _ => False

omit [Code C P] [DecidableEq Ty] in
/-- An object's root has only the type `H` has of the object. -/
theorem typed_object {k : ObjKind} {o : ObjId} {t' : Ty}
    (root : TypedRoot R H xs (k.root o) t') : (o, k, t') ∈ H := by
  cases k with
  | shared => exact root
  | frozen => exact root
  | word => exact False.elim root

/-- Strand `y` is to join strand `i`, which a frame with activation `a`
started. -/
def Linked (y : Strand P) (a : ActId) (i : StrandId) : Prop :=
  (∃ g rest, y.frames = g :: rest ∧ g.act = a ∧ i ∈ awaited y.mode) ∨ ∃ g ∈ y.frames, g.act = a ∧ i ∈ g.children

/-- Below every root with a type a store holds only handles of objects of the
list, at their types; without a list it says nothing. -/
def says (R : SeqRun C P Ty) (hist : Option (List (ObjId × ObjKind × Ty))) (xs : List (Strand P)) : Says where
  holds s := ∀ H, hist = some H → ∀ r t, TypedRoot R H xs r t → Good R.tc H s r t
  less back h H eq r t root := (h H eq r t root).same (back r)
  take := fun {s t q} put h H eq r ty root => by
    by_cases same : r = q.root
    · rw [same] at root ⊢
      exact (h H eq _ _ root).put put fun _ h => nomatch h
    · exact (h H eq _ _ root).apart put same

omit [Code C P] [DecidableEq Ty] in
/-- A write keeps `says` where the value holds only handles of the list at the
type of the place, if it has one. -/
theorem says_put {q : Place} {v : Held}
    (new : ∀ H, hist = some H → ∀ T, TypedRoot R H xs q.root T →
      ∃ ty, RowKept.walk R.tc s ⟨q.root, []⟩ T q.path = some ty ∧ GoodHeld R.tc H ty v)
    (put : s.put q (some v) = some t) (h : (says R hist xs).holds s) : (says R hist xs).holds t := by
  intro H eq r ty root
  by_cases same : r = q.root
  · rw [same] at root ⊢
    refine (h H eq _ _ root).put put fun w hw => .inl ?_
    obtain rfl := Option.some.inj hw
    exact new H eq ty root
  · exact (h H eq _ _ root).apart put same

omit [Code C P] [DecidableEq Ty] in
/-- `says_put` of a whole root. -/
theorem says_root {r : Root} {v : Held}
    (new : ∀ H, hist = some H → ∀ T, TypedRoot R H xs r T → GoodHeld R.tc H T v)
    (h : (says R hist xs).holds s) : (says R hist xs).holds (s.setRoot r (some v)) :=
  says_put (q := ⟨r, []⟩) (fun H eq T root => ⟨T, by simp [RowKept.walk], new H eq T root⟩) (Store.put_root _ _ _) h

/-- An end of life the strand owes delivers to a binding of its first frame,
declared with the type of a close's result for the type the list has of the
object. -/
def Delivers (R : SeqRun C P Ty) (H : List (ObjId × ObjKind × Ty)) (y : Strand P) : Prop :=
  ∀ o d, Pending.endOfLife o (some d) ∈ y.pending → ∃ f callers x fn k b tx t, y.frames = f :: callers ∧
    d = Place.binding f.act x ∧ R.nodeOf f.point = some (fn, k) ∧ R.prog[fn]? = some b ∧
    b.decl? x = some (tx, .own) ∧ closeResult R.tc tx t = true ∧ (o, .shared, t) ∈ H

omit [Code C P] in
theorem Delivers.mono {y : Strand P} (h : Delivers R H y) (sub : ∀ p ∈ H, p ∈ H') : Delivers R H' y := by
  intro o d mem
  obtain ⟨f, callers, x, fn, k, b, tx, t, frames, place, point, body, decl, result, listed⟩ := h o d mem
  exact ⟨f, callers, x, fn, k, b, tx, t, frames, place, point, body, decl, result, sub _ listed⟩

omit [Code C P] in
/-- A strand that owes nothing owes no delivery. -/
theorem Delivers.empty {y : Strand P} (h : y.pending = []) : Delivers R H y := fun o d mem => by
  rw [h] at mem
  cases mem

/-- What a list of creations says of the handles a machine holds. -/
structure Typed (R : SeqRun C P Ty) (H : List (ObjId × ObjKind × Ty)) (m : Machine P) : Prop where
  roots : ∀ r t, TypedRoot R H m.strands r t → Good R.tc H m.store r t
  /-- A statement binding is declared with the type of the object it names. -/
  binders : ∀ o d, BinderNames R m o d → ∃ t, d = some (t, .ref) ∧ (o, .shared, t) ∈ H
  results : ∀ y ∈ m.strands, ∀ v, y.result = some v → ∀ a x, y.resultTo = some (Place.binding a x) →
    (∃ z ∈ m.strands, Linked z a y.id) → ∀ t, TypedRoot R H m.strands (.binding a x) t → GoodHeld R.tc H t v
  delivers : ∀ y ∈ m.strands, Delivers R H y

/-- What machine `m` holds, at the types of the frames of the machine `m₂` its
step leaves and by its list. -/
structure Passed (R : SeqRun C P Ty) (H : List (ObjId × ObjKind × Ty)) (m m₂ : Machine P) : Prop where
  roots : ∀ r t, TypedRoot R H m₂.strands r t → Good R.tc H m.store r t
  binders : ∀ o d, BinderNames R m₂ o d → ∃ t, d = some (t, .ref) ∧ (o, .shared, t) ∈ H
  results : ∀ y ∈ m.strands, ∀ v, y.result = some v → ∀ a x, y.resultTo = some (Place.binding a x) →
    (∃ z ∈ m.strands, Linked z a y.id) → ∀ t, TypedRoot R H m₂.strands (.binding a x) t → GoodHeld R.tc H t v
  delivers : ∀ y ∈ m.strands, Delivers R H y

omit [Code C P] [DecidableEq Ty] in
/-- A frame that goes on in its function keeps the types of its bindings. -/
theorem old_root {c : Frame P} (old : Old R m c) {fn k : Nat} (point : R.nodeOf c.point = some (fn, k)) {x : String}
    {t : Ty} (named : Named R fn x t) : TypedRoot R H m.strands (.binding c.act x) t := by
  obtain ⟨y, hy, g, hg, act, node⟩ := old
  obtain ⟨j, hj⟩ := node fn k point
  exact .inl ⟨y, hy, g, hg, act, fn, j, hj, named⟩

/-- The activation of a frame that started a strand to be joined exists. -/
theorem linked_live {now : Prop} {K : Machine P → Prop} (reach : R.ReachedOver now K m) {z : Strand P} (hz : z ∈ m.strands)
    {a : ActId} {i : StrandId} (h : Linked z a i) : a ∈ m.store.acts := by
  have found := strand?_of_nodup (reached_inv1 reach.1 reach.2.2.1).1.1 hz
  rcases h with ⟨g, rest, frames, rfl, _⟩ | ⟨g, hg, rfl, _⟩
  · exact reach.2.2.1.frameLive found (by rw [frames]; exact List.mem_cons_self)
  · exact reach.2.2.1.frameLive found hg

omit [DecidableEq Ty] in
/-- A root with a type after a step has that type before, or its activation or
its object is new. -/
theorem TypedRoot.before {y : StrandId} (grows : Grows R H H' m y) (frames : Frames R m m₂) {r : Root} {t : Ty}
    (root : TypedRoot R H' m₂.strands r t) :
    TypedRoot R H m.strands r t ∨ (∃ a x, r = .binding a x ∧ a ∉ m.store.acts) ∨
      ∃ k o t', r = ObjKind.root k o ∧ Creates R m y o (k, t') := by
  cases r with
  | binding a x =>
    rcases root with ⟨z, hz, c, hc, act, fn, k, point, named⟩ | outer
    rotate_left
    · exact .inl (.inr outer)
    subst act
    rcases frames z hz c hc with old | new
    · exact .inl (old_root old point named)
    · exact .inr (.inl ⟨_, _, rfl, new.2⟩)
  | state o => exact (grows.back o (.shared, t) root).imp id fun new => .inr ⟨.shared, o, t, rfl, new⟩
  | frozen o => exact (grows.back o (.frozen, t) root).imp id fun new => .inr ⟨.frozen, o, t, rfl, new⟩
  | _ => exact root.elim

/-- The step passes on what its machine holds. -/
theorem Typed.passed {now : Prop} {K : Machine P → Prop} (typed : Typed R H m) (reach : R.ReachedOver now K m)
    (registry : Registry m) (active : Active m.store) {y : StrandId} (grows : Grows R H H' m y) (back : Back R m m₂)
    (begun : (∀ o d, BinderNames R m₂ o d → BinderNames R m o d) ∨
      ∀ st ∈ m.strands, ∀ f s os, beginCapture R.code m st = some (f, s, os) → ∀ o ∈ os, ∃ t, (o, .shared, t) ∈ H) :
    Passed R H' m m₂ := by
  obtain ⟨frames, names⟩ := back
  refine ⟨fun r t root => ?_, fun o d h => ?_, fun y hy v result a x to linked t root => ?_, fun y hy =>
    (typed.delivers y hy).mono grows.keeps⟩
  · rcases root.before grows frames with old | ⟨a, x, rfl, new⟩ | ⟨k, o, t', rfl, new⟩
    · exact (typed.roots r t old).mono grows.keeps
    · exact good_root fun v here => absurd (active _ _ _ here) new
    · refine good_root fun v here => ?_
      obtain ⟨_, there, _⟩ := registry.state k o v here
      rw [(creates_fresh new).1] at there
      cases there
  · rcases names o d h with old | ⟨t, eq, _, _, _, one, capture⟩
    · obtain ⟨t, eq, mem⟩ := typed.binders o d old
      exact ⟨t, eq, grows.keeps _ mem⟩
    · rcases begun with same | begun
      · obtain ⟨t, eq, mem⟩ := typed.binders o d (same o d h)
        exact ⟨t, eq, grows.keeps _ mem⟩
      obtain ⟨st, hst, f, s, os, cap, ho⟩ := capture
      obtain ⟨u, mem⟩ := begun st hst f s os cap o ho
      have same : u = t := one u (grows.created o _ mem)
      rw [same] at mem
      exact ⟨t, eq, grows.keeps _ mem⟩
  · obtain ⟨z, hz, link⟩ := linked
    rcases root.before grows frames with old | ⟨a', x', eq, new⟩ | ⟨k, _, _, eq, _⟩
    · exact (typed.results y hy v result a x to ⟨z, hz, link⟩ t old).mono grows.keeps
    · rw [← (Root.binding.inj eq).1] at new
      exact absurd (linked_live reach hz link) new
    · cases k <;> cases eq

omit [Code C P] [DecidableEq Ty] in
/-- A strand that awaits nothing, and whose frames started no strand but those
the frames with their activations had started before, links as before. -/
theorem Linked.back {y y' : Strand P} (mode : awaited y'.mode = [])
    (frames : ∀ g ∈ y'.frames, ∀ i ∈ g.children, ∃ g' ∈ y.frames, g'.act = g.act ∧ i ∈ g'.children) {a : ActId}
    {i : StrandId} (h : Linked y' a i) : Linked y a i := by
  rcases h with ⟨_, _, _, _, mem⟩ | ⟨g, hg, act, mem⟩
  · rw [mode] at mem
    cases mem
  · obtain ⟨g', hg', act', mem⟩ := frames g hg i mem
    exact .inr ⟨g', hg', act'.trans act, mem⟩

/-! ## The types a function gives its bindings -/

omit [Code C P] [DecidableEq Ty] in
/-- A declared binding has the type of its declaration alone. -/
theorem Named.decl {fn : Nat} {b : Body Ty} {x : String} {t t' : Ty}
    {mode : BindMode} (body : R.prog[fn]? = some b) (here : b.decl? x = some (t', mode)) (named : Named R fn x t) :
    t = t' ∧ mode = .own := by
  obtain ⟨b', body', decl⟩ := named
  obtain rfl := Option.some.inj (body.symm.trans body')
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (here.symm.trans decl))
  exact ⟨rfl, rfl⟩

/-- What a binding of a frame of the machine has after the step is what its
function gives it. -/
theorem root_named {now : Prop} {K : Machine P → Prop} (reach : R.ReachedOver now K m) (frames : Frames R m m₂) {y : Strand P}
    (hy : y ∈ m.strands) {f : Frame P} (hf : f ∈ y.frames) {fn j : Nat} (point : R.nodeOf f.point = some (fn, j))
    {x : String} {t : Ty} (root : TypedRoot R H m₂.strands (.binding f.act x) t) : Named R fn x t := by
  rcases root with ⟨z, hz, c, hc, act, fn', k, there, named⟩ | outer
  rotate_left
  · rw [StackOrder.callerTy_none reach hy hf x] at outer
    cases outer
  rcases frames z hz c hc with ⟨y', hy', g, hg, same, node⟩ | new
  · obtain ⟨j', at_⟩ := node fn' k there
    obtain ⟨_, rfl⟩ := ExitActs.frames_unique reach hy' hy hg hf (same.trans act)
    rw [point] at at_
    rw [(Prod.mk.inj (Option.some.inj at_)).1]
    exact named
  · rw [act] at new
    have found := strand?_of_nodup (reached_inv1 reach.1 reach.2.2.1).1.1 hy
    exact absurd (reach.2.2.1.frameLive found hf) new.2

omit [DecidableEq Ty] in
/-- A handle has one entry at most, its object's with the kind and the content
type its own type names. -/
theorem goodHeld_handle {tc : TypeCells Ty} {ty : Ty} {o : ObjId}
    (mem : ∀ u, tc.object ty = some u → (o, u) ∈ H) : GoodHeld tc H ty (.owned (.handle o)) := by
  intro o' u' h
  obtain ⟨l, e, at_, type_, _, state'⟩ := mem_typed.mp (show (o', u') ∈ typedHandles tc ty (.handle o) from h)
  cases l with
  | nil =>
    obtain rfl : o = o' := by simpa [Owned.at?] using at_
    obtain rfl : ty = e := by simpa [typeAtPath] using type_
    exact mem u' state'
  | cons _ _ => simp [Owned.at?] at at_

/-! ## What a control writes -/

/-- The typed handles a control takes from its row to where it puts them: those
of a new state, of the arguments it binds and of the returned values, each value
at the type the function `b` or the callee declares, the object of a further
handle, at the kind and the content type of the handle it was read from, and the
objects of a begun statement (`handlesBegun`). -/
def handlesCarried (tc : TypeCells Ty) (prog : OwnProgram Ty) (b : Body Ty) : Ev Ty → Control P → List (ObjId × ObjKind × Ty)
  | .share _ _ t, .create _ _ v _ _ => typedHandles tc t v
  | .call f _ _ _ false, .call _ args _ _ | .call f _ _ _ true, .tail _ args _ | .update _ f _ _, .call _ args _ _
  | .start f _ _, .start _ args _ _ _ => handlesPassed tc prog f args
  | .ret _ _, .ret vs => (b.results.zip vs).flatMap fun (t, v) => typedHandles tc t v
  | .handle _ h, .share o _ _ => (((b.placeTy tc h).bind tc.object).map (o, ·)).toList
  | .atomicBegin _ h g, .atomicBegin o hd _ => handlesBegun tc b h g o hd
  | _, _ => []

omit [Code C P] [DecidableEq Ty] in
/-- An argument of a call or a start holds only passed handles at the type its
binding has. -/
theorem passed_good (formed : namesFormed R.prog = true) {fn : Nat} {args : List (String × Held)}
    (names : args.map Prod.fst = ((R.prog[fn]?).map Body.boundNames).getD [])
    (handed : ∀ p ∈ handlesPassed R.tc R.prog fn args, p ∈ H) {x : String} {v : Held} (mem : (x, v) ∈ args) {t : Ty}
    (named : Named R fn x t) : GoodHeld R.tc H t v := by
  obtain ⟨b, body⟩ : ∃ b, R.prog[fn]? = some b := by
    cases body : R.prog[fn]? with
    | some b => exact ⟨b, rfl⟩
    | none =>
      have mem := List.mem_map_of_mem (f := Prod.fst) mem
      rw [names, body] at mem
      cases mem
  rw [body] at names
  have names : args.map Prod.fst = b.boundNames := names
  have tys : paramTys R.prog fn = b.params.map (·.2.1) := by simp [paramTys, body]
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp mem
  have name : b.boundNames[i]? = some x := by
    rw [← names, List.getElem?_map, at_]
    rfl
  unfold Body.boundNames at name
  by_cases less : i < (b.params.map (·.1)).length
  · rw [List.getElem?_append_left less, List.getElem?_map] at name
    obtain ⟨⟨x', t', mode⟩, param, same⟩ := Option.map_eq_some_iff.mp name
    have same : x' = x := same
    subst same
    have checked := List.all_eq_true.mp formed b (List.mem_of_getElem? body)
    have unique : b.boundNames.Nodup := of_decide_eq_true (Bool.and_eq_true_iff.mp checked).1
    have decl := StructuralRow.param_decl unique (List.mem_of_getElem? param)
    obtain ⟨rfl, _⟩ := named.decl body decl
    intro o u held
    refine handed _ (List.mem_flatMap.mpr ⟨(t, x', v), List.mem_iff_getElem?.mpr ⟨i, ?_⟩, held⟩)
    rw [List.getElem?_zip_eq_some]
    exact ⟨by rw [tys, List.getElem?_map, param]; rfl, at_⟩
  · -- past the parameters a call binds the entry targets, whose names no declaration has
    rw [List.getElem?_append_right (Nat.le_of_not_lt less), List.getElem?_map] at name
    obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.mp name
    obtain ⟨b', body', decl⟩ := named
    have user := Creation.declared_name formed body' decl
    rw [Creation.entry_machine] at user
    cases user

omit [Code C P] [DecidableEq Ty] in
/-- The arguments bound in a new activation keep `says`. -/
theorem says_args {a : ActId} {args : List (String × Held)} (active : Active s) (fresh : a ∉ s.acts)
    (names : (args.map Prod.fst).Nodup)
    (new : ∀ H, hist = some H → ∀ x v, (x, v) ∈ args → ∀ t, TypedRoot R H xs (.binding a x) t → GoodHeld R.tc H t v)
    (h : (says R hist xs).holds s) : (says R hist xs).holds (bindArgs s a args) := by
  intro H eq r t root
  by_cases here : ∃ x, r = .binding a x
  · obtain ⟨x, rfl⟩ := here
    refine good_root fun v found => ?_
    by_cases bound : x ∈ args.map Prod.fst
    · obtain ⟨⟨x', w⟩, mem, same⟩ := List.mem_map.mp bound
      have same : x' = x := same
      subst same
      rw [bindArgs_root names mem] at found
      obtain rfl := Option.some.inj found
      exact new H eq x' w mem t root
    · exact absurd (active a x v ((bind_fold_other args (s.beginActivation a) bound).symm.trans found)) fresh
  · exact (h H eq r t root).same fun v found =>
      (bindArgs_other s a args r fun x same => here ⟨x, same⟩).symm.trans found

omit [Code C P] [DecidableEq Ty] in
/-- The type at a place's position under its root is the walk's to it, in any
store that has the root's value. -/
theorem typeUnder_walk {tc : TypeCells Ty} {T want : Ty} {q : Place}
    (same : ∀ v, s.root? q.root = some v → t.root? q.root = some v)
    (h : typeUnder tc s T ⟨q.root, []⟩ q = some want) : RowKept.walk tc t ⟨q.root, []⟩ T q.path = some want := by
  unfold typeUnder at h
  split at h
  · cases h
  · simp only [List.length_nil, List.drop_zero] at h
    split at h
    · rename_i empty
      rw [List.isEmpty_iff.mp empty]
      simpa [RowKept.walk] using h
    · split at h
      · rename_i v get
        rw [RowKept.walk_owned (q := ⟨q.root, []⟩) (same _ get)]
        exact h
      · cases h

/-- A strand to be joined whose result a binding receives has a result of the
type the function that started it declares the binding with. -/
theorem linked_fits {now : Prop} {K : Machine P → Prop} (reach : R.ReachedOver now K m) (nd : (m.strands.map Strand.id).Nodup)
    {y z : Strand P} (hy : y ∈ m.strands) (hz : z ∈ m.strands) {a : ActId} {x : String} (link : Linked z a y.id)
    (to : y.resultTo = some (Place.binding a x)) :
    ∃ g ∈ z.frames, g.act = a ∧ ∃ fn k b t, R.nodeOf g.point = some (fn, k) ∧ R.prog[fn]? = some b ∧
      b.decl? x = some (t, .own) ∧ ResultFits R.tc R.prog R.nodeOf y t := by
  have shape := (reached_strands reach.1 reach.2.2.1).2.2 z hz
  have take : ∀ g ∈ z.frames, g.act = a → ChildOf R.tc R.prog R.nodeOf m.strands g y.id →
      ∃ g ∈ z.frames, g.act = a ∧ ∃ fn k b t, R.nodeOf g.point = some (fn, k) ∧ R.prog[fn]? = some b ∧
        b.decl? x = some (t, .own) ∧ ResultFits R.tc R.prog R.nodeOf y t := by
    rintro g hg act ⟨y', at_, child⟩
    have found : strandAt m.strands y.id = some y := strand?_of_nodup nd hy
    obtain rfl := Option.some.inj (found.symm.trans at_)
    exact ⟨g, hg, act, child x (by rw [to, act])⟩
  rcases link with ⟨g, rest, frames, act, mem⟩ | ⟨g, hg, act, mem⟩
  · rcases shape.mode with mode | ⟨g', rest', ids, next, frames', mode, waits⟩ | ⟨_, _, _, _, _, _, _, mode, _⟩ |
      ⟨_, _, _, _, _, _, _, mode⟩
    · rw [mode] at mem
      cases mem
    · rw [mode] at mem
      obtain ⟨rfl, _⟩ := List.cons.inj (frames.symm.trans frames')
      obtain ⟨_, _, _, _, _, _, _, _, _, children⟩ := waits
      exact take g (by rw [frames]; exact List.mem_cons_self) act (children _ mem)
    · rw [mode] at mem
      cases mem
    · rw [mode] at mem
      cases mem
  · exact take g hg act (shape.children g hg _ mem)

end HandleTypes
end Kernel

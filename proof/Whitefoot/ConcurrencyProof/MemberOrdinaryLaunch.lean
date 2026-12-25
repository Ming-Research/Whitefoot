import Whitefoot.ConcurrencyProof.MemberOrdinaryStep

/-! # Fresh origins at a launch

Starting a context, starting a member and pushing an in-order member
frame all allocate one child of the running origin. The counter makes
that identifier fresh for both the strand table and the member list.
Only the context takes a new side of a context boundary.
-/

namespace Kernel.Ordinary

variable {P : Type} {m u v w : Machine P} {a b : Strand P} {o : StrandId}
  {args : List (String × Held)}

def childId (v : Machine P) (o : StrandId) := o ++ [(v.counts o).started]

theorem notReserved (v : Machine P) (o : StrandId) : ¬ Lineage.Reserved v (childId v o) :=
  fun h => Nat.lt_irrefl _ (h o _ (Lineage.self _))

theorem reservedChild (ok : Lineage.Reserved v o)
    (counts : ∀ y, w.counts y =
      if y = o then { v.counts o with started := (v.counts o).started + 1 } else v.counts y) :
    Lineage.Reserved w (childId v o) := by
  intro x i pre
  rw [counts]
  rcases Lineage.lastChild pre with old | eq
  · have lt := ok x i old
    split
    · subst x
      exact Nat.lt_succ_of_lt lt
    · exact lt
  · obtain ⟨rfl, rfl⟩ := Lineage.sameEdge eq
    simp

private theorem extendIndex (idx : Index v) (origin : Lineage.Reserved v o)
    (d : Option (Strand P)) (key : Option MemberKey)
    (strands : w.strands = v.strands ++ d.toList)
    (members : w.members = v.members ++ key.toList.map (fun k => (childId v o, k)))
    (counts : ∀ y, w.counts y =
      if y = o then { v.counts o with started := (v.counts o).started + 1 } else v.counts y)
    (objects : w.objects = v.objects)
    (child : ∀ x, d = some x → x.id = childId v o ∧
      (∀ f ∈ x.frames, f.origin = x.id) ∧ (x.member = false → key = none)) :
    Index w := by
  have splitStrands (x : Strand P) : x ∈ w.strands ↔ x ∈ v.strands ∨ d = some x := by
    rw [strands, List.mem_append]
    cases d <;> simp [eq_comm]
  have splitKeys (x : StrandId) (k : MemberKey) :
      (x, k) ∈ w.members ↔ (x, k) ∈ v.members ∨ x = childId v o ∧ key = some k := by
    rw [members, List.mem_append]
    cases key <;> simp [eq_comm]
  have later (y : StrandId) : (v.counts y).started ≤ (w.counts y).started := by
    rw [counts]
    split
    · subst y
      exact Nat.le_succ _
    · exact Nat.le_refl _
  have fresh (x : Strand P) (hx : x ∈ v.strands) : x.id ≠ childId v o :=
    fun eq => notReserved v o (eq ▸ idx.ids x hx)
  have known := reservedChild origin counts
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    apply lookupOfUnique _ hx
    intro r hr s hs eq
    rcases (splitStrands r).mp hr with left | left <;>
      rcases (splitStrands s).mp hs with right | right
    · exact idx.unique left right eq
    · exact (fresh r left (eq.trans (child s right).1)).elim
    · exact (fresh s right (eq.symm.trans (child r left).1)).elim
    · exact Option.some.inj (left.symm.trans right)
  · intro x hx
    rcases (splitStrands x).mp hx with old | born
    · exact FrameStep.reservedGrow (idx.ids x old) later
    · rw [(child x born).1]
      exact known
  · intro x hx f hf
    rcases (splitStrands x).mp hx with old | born
    · exact FrameStep.reservedGrow (idx.frames x old f hf) later
    · rw [(child x born).2.1 f hf, (child x born).1]
      exact known
  · intro y k mem
    rcases (splitKeys y k).mp mem with old | ⟨eq, _⟩
    · exact FrameStep.reservedGrow (idx.members _ _ old) later
    · rw [eq]
      exact known
  · rintro y k mem ⟨x, look, plain⟩
    have found := List.mem_of_find?_eq_some look
    have id := Machine.strand?_id look
    rcases (splitStrands x).mp found with old | born
    · rcases (splitKeys y k).mp mem with prior | ⟨eq, _⟩
      · exact idx.apart _ _ prior ⟨x, by rw [← id]; exact idx.lookup x old, plain⟩
      · exact fresh x old (id.trans eq)
    · obtain ⟨eq, _, noKey⟩ := child x born
      rcases (splitKeys y k).mp mem with prior | ⟨_, added⟩
      · have used := idx.members _ _ prior
        rw [← id, eq] at used
        exact notReserved v o used
      · rw [noKey plain] at added
        cases added
  · intro q present
    have old : v.obj? q ≠ none := by simpa only [Machine.obj?, objects] using present
    have lt := idx.objects q old
    rw [counts]
    split
    · rename_i eq
      rw [eq] at lt
      exact lt
    · exact lt

/-- Presentations of the three updates as one birth. The list equalities
allow the unchanged table to be used directly when no record is added. -/
theorem Stage.birth (stage : Stage m u a v) (origin : u.originOf a.id = o) (known : Lineage.Reserved v o)
    (d : Option (Strand P)) (key : Option MemberKey)
    (strands : w.strands = v.strands ++ d.toList)
    (members : w.members = v.members ++ key.toList.map (fun k => (childId v o, k)))
    (counts : w.origins =
      (v.setCounts o { v.counts o with started := (v.counts o).started + 1 }).origins)
    (objects : w.objects = v.objects) (trace : w.trace = v.trace)
    (store : w.store = bindArgs v.store (childId v o, 0) args)
    (child : ∀ x, d = some x → x.id = childId v o ∧
      (∀ f ∈ x.frames, f.origin = x.id) ∧ (x.member = false → key = none))
    (places : ∀ arg ∈ args, ∀ p ∈ arg.2.places, Local m (childId v o) p) :
    Stage m u a w := by
  have count (y : StrandId) : w.counts y =
      if y = o then { v.counts o with started := (v.counts o).started + 1 } else v.counts y := by
    rw [← Lineage.countsSet]
    simp only [Machine.counts, counts]
  obtain ⟨refs, acts⟩ := stage.refs.bind (childId v o, 0) args places
  refine ⟨extendIndex stage.index known d key strands members count objects child,
    by rw [store]; exact refs, ?_, ?_, by rw [trace]; exact stage.log, ?_, ?_⟩
  · intro x hx
    rw [strands]
    exact List.mem_append_left _ (stage.keep x hx)
  · intro x hx
    rw [members]
    exact List.mem_append_left _ (stage.members x hx)
  · intro q z
    simpa only [Zero, Machine.obj?, objects] using stage.zero q z
  · intro act changed
    rw [store, acts, List.mem_cons] at changed
    by_cases eq : act = (childId v o, 0)
    · subst act
      rw [origin]
      refine .inr ⟨⟨_, rfl⟩, ?_⟩
      rintro ⟨x, found, _⟩
      have used := stage.index.ids x (stage.keep x (List.mem_of_find?_eq_some found))
      rw [Machine.strand?_id found] at used
      exact notReserved v o used
    · exact stage.acts act (by simpa [eq] using changed)

theorem bindChecks (W : Access → Prop) (act : ActId) (args : List (String × Held)) :
    ∀ k ∈ bindEvents act args, Checks W k := by
  intro k hk
  obtain ⟨⟨name, val⟩, _, eq⟩ := List.mem_filterMap.mp hk
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp eq
  trivial

theorem startChecks (W : Access → Prop) (x : StrandId) (args : List (String × Held)) :
    ∀ k ∈ EvKind.start x :: bindEvents (x, 0) args, Checks W k := by
  intro k hk
  rcases List.mem_cons.mp hk with rfl | mem
  · trivial
  · exact bindChecks _ _ _ _ mem

theorem Current.stageOrigin (cur : Current m u a) (stage : Stage m u a v) :
    Lineage.Reserved v (u.originOf a.id) ∧ Same m a.id (u.originOf a.id) ∧ a.id <+: u.originOf a.id := by
  have present := stage.keep a cur.mem
  have same : u.originOf a.id = a.origin := by
    rw [Machine.originOf, cur.state.index.lookup a cur.mem]
  rw [same]
  refine ⟨?_, cur.ok.sameOrigin, ?_⟩
  · unfold Strand.origin
    split
    · rename_i f fs frames
      exact stage.index.frames _ present f (by rw [frames]; exact List.mem_cons_self)
    · exact stage.index.ids _ present
  · unfold Strand.origin
    split
    · rename_i f fs frames
      exact (cur.ok.frames f (by rw [frames]; exact List.mem_cons_self)).above
    · exact Lineage.self _

def Passes (m : Machine P) (s : StrandId) (entries : List (P × List (String × Held))) : Prop :=
  ∀ e ∈ entries, ∀ arg ∈ e.2, ∀ p ∈ arg.2.places, Local m s p

private theorem firstFrame (m : Machine P) (s : StrandId) (entry : P) :
    FrameOK m s { point := entry, act := (s, 0), origin := s } :=
  ⟨rfl, Lineage.self _, .refl, by simp, by simp⟩

theorem Current.spawn (cur : Current m u a) (stage : Stage m u a v)
    (same : v.strands = u.strands) (origin : u.originOf a.id = o) (entry : P)
    (args : List (String × Held)) (dest : Option Place) (walk : Option (Owned → List ObjId))
    (values : ∀ arg ∈ args, ∃ val, arg.2 = .owned val)
    (loc : ∀ p, dest = some p → Local m a.id p) :
    let child := childId v o
    let started : Strand P :=
      { id := child, frames := [{ point := entry, act := (child, 0), origin := child }], resultTo := dest,
        resultRelease := walk }
    let withChild := { v with
      store := bindArgs v.store (child, 0) args
      strands := v.strands ++ [started] }
    let result := (withChild.setCounts o { v.counts o with started := (v.counts o).started + 1 }).emit
      a.id (.start child :: bindEvents (child, 0) args)
    Stage m u a result ∧ ∀ b, Added m u result b := by
  intro child started withChild result
  obtain ⟨known, rel, _⟩ := cur.stageOrigin stage
  rw [origin] at known rel
  have born : Stage m u a (withChild.setCounts o { v.counts o with started := (v.counts o).started + 1 }) := by
    refine stage.birth (args := args) origin known (some started) none rfl ?_ rfl rfl rfl rfl ?_ ?_
    · exact (List.append_nil _).symm
    · rintro _ eq
      cases eq
      exact ⟨rfl, by simp [started], fun _ => rfl⟩
    · intro arg ha p hp
      obtain ⟨val, eq⟩ := values arg ha
      simp [eq, Held.places, Held.targets, Held.support, RefSupport.places, Held.base, Held.selectors] at hp
  refine ⟨born.emit cur _ (startChecks _ _ _), ?_⟩
  intro b d hd
  unfold result at hd
  rw [Machine.emit_strands] at hd
  change d ∈ v.strands ++ [started] at hd
  rcases List.mem_append.mp hd with old | fresh
  · exact .inl (same ▸ old)
  have eq := List.mem_singleton.mp fresh
  subst d
  right
  refine ⟨?_, rfl, rfl, rfl, fun _ => rfl, by simp [started]⟩
  refine ⟨?_, by simp [started, Copies, Strand.reach], by simp [started], by simp [started],
    ?_, by simp [started], by simp [started]⟩
  · intro f hf
    cases List.mem_singleton.mp hf
    exact firstFrame _ _ _
  · intro x i eq p destEq
    have sameOrigin := (Lineage.sameEdge (show o ++ [(v.counts o).started] = x ++ [i] from eq)).1
    rw [← sameOrigin]
    exact (loc p destEq).change rel.symm

private theorem initialValues (pairs : List (Nat × Cell)) :
    ∀ arg ∈ pairs.filterMap (fun (i, cl) =>
      cl.family.initialCopy.map fun h => (copyName i, h)), arg.2.places = [] := by
  intro arg mem
  obtain ⟨⟨i, cl⟩, _, eq⟩ := List.mem_filterMap.mp mem
  obtain ⟨h, value, rfl⟩ := Option.map_eq_some_iff.mp eq
  cases family : cl.family <;> simp [family, Family.initialCopy] at value
  subst h
  rfl

private theorem memberCopies (child : StrandId) (pairs : List (Nat × Cell))
    (r : StrandReach) (prior : Copies m child r) :
    Copies m child { redirect := (pairs.map fun (i, cl) =>
      (cl.cell, copyPlace (child, 0) i)) ++ r.redirect } := by
  intro e he
  rcases List.mem_append.mp he with fresh | old
  · obtain ⟨⟨i, cl⟩, _, rfl⟩ := List.mem_map.mp fresh
    constructor
    · intro act name eq
      change Root.binding (child, 0) (copyName i) = .binding act name at eq
      cases eq
      exact .refl
    · have starts : (copyName i).startsWith copyPrefix = true := by
        apply String.startsWith_string_iff.mpr
        exact ⟨(toString i).toList, by simp [copyName]⟩
      simp [copyPlace, Place.binding, Place.outsideCopies, starts]
  · exact prior _ old

/-- The child can be put under any join that includes it. This lets
the recursive launch add the other children without changing its reach. -/
def UnderJoin (m : Machine P) (a d : Strand P) (cells : List Cell) (next : P) (ids : List StrandId) :=
  ∀ all : List StrandId, (∀ i ∈ ids, i ∈ all) →
    NewStrand m { a with steps := a.steps + 1, mode := .joining all cells next } d

private theorem underJoin (cur : Current m u a) (pending : a.pending = [])
    (origin : u.originOf a.id = o) (stage : Stage m u a v)
    (entry next : P) (cells : List Cell) (pairs : List (Nat × Cell))
    (same : Same m a.id (childId v o)) {ids : List StrandId} (mem : childId v o ∈ ids) :
    let x := childId v o
    let member : Strand P :=
      { id := x, frames := [{ point := entry, act := (x, 0), origin := x }], member := true,
        starter := a.id, redirect := (pairs.map fun (i, cl) =>
          (cl.cell, copyPlace (x, 0) i)) ++ a.reach.redirect,
        within := a.reach.holding, withinReadOnly := a.reach.readOnly }
    UnderJoin m a member cells next ids := by
  intro x member all sub
  have prior : Copies m x a.reach := fun e he =>
    ⟨(cur.ok.copies e he).1.change same.symm, (cur.ok.copies e he).2⟩
  have above := (cur.stageOrigin stage).2.2
  rw [origin] at above
  refine ⟨?_, rfl, rfl, rfl, by simp [member], ?_⟩
  · refine ⟨?_, ?_, by simp [member], by simp [member], by simp [member], by simp [member],
      by simp [member]⟩
    · intro f hf
      cases List.mem_singleton.mp hf
      exact firstFrame _ _ _
    · exact memberCopies x pairs a.reach prior
  · intro _
    refine ⟨?_, same.symm, ⟨all, cells, next, rfl, sub _ mem⟩, pending, rfl, cur.active⟩
    change a.id.length < (childId v o).length
    simp [childId]
    have := above.length_le
    omega

theorem Current.taken (cur : Current m u a) (pending : a.pending = [])
    (origin : u.originOf a.id = o) (cells : List Cell) (next : P) (site : Nat)
    {entries : List (P × List (String × Held))} {ids : List StrandId} {k : Nat}
    (run : startMembers v a.id o site cells a.reach k entries = (w, ids)) :
    (∀ x ∈ v.members, x ∈ w.members) ∧
    (Compatible m w → Stage m u a v → Passes m a.id entries →
      Stage m u a w ∧ (∀ x ∈ ids, (∃ i, x = o ++ [i]) ∧ Same m a.id x) ∧
      ∀ d ∈ w.strands, d ∈ v.strands ∨ UnderJoin m a d cells next ids) := by
  induction entries generalizing v w ids k with
  | nil =>
    cases run
    exact ⟨fun _ h => h, fun _ s _ => ⟨s, by simp, fun _ h => .inl h⟩⟩
  | cons pair rest ih =>
    obtain ⟨entry, args⟩ := pair
    let child := childId v o
    let pairs := (List.range cells.length).zip cells
    let initial : List (String × Held) := pairs.filterMap fun (i, cl) =>
      cl.family.initialCopy.map fun h => (copyName i, h)
    let member : Strand P :=
      { id := child, frames := [{ point := entry, act := (child, 0), origin := child }], member := true,
        starter := a.id, redirect := (pairs.map fun (i, cl) =>
          (cl.cell, copyPlace (child, 0) i)) ++ a.reach.redirect,
        within := a.reach.holding, withinReadOnly := a.reach.readOnly }
    let key : MemberKey := { origin := o, site, index := k, taken := true }
    let born := { v with
      store := bindArgs v.store (child, 0) (args ++ initial)
      strands := v.strands ++ [member]
      members := v.members ++ [(child, key)] }
    let counted := born.setCounts o { v.counts o with started := (v.counts o).started + 1 }
    let middle := counted.emit a.id (.start child :: bindEvents (child, 0) args)
    change (let (endState, tail) := startMembers middle a.id o site cells a.reach (k + 1) rest;
            (endState, child :: tail)) = (w, ids) at run
    cases tailRun : startMembers middle a.id o site cells a.reach (k + 1) rest with
    | mk last tail =>
      rw [tailRun] at run
      simp only [Prod.mk.injEq] at run
      obtain ⟨rfl, rfl⟩ := run
      obtain ⟨keep, finish⟩ := ih tailRun
      have keys : middle.members = v.members ++ [(child, key)] := by
        unfold middle Machine.emit
        split <;> rfl
      refine ⟨fun x hx => keep x (by rw [keys]; exact List.mem_append_left _ hx), ?_⟩
      intro compatible stage pass
      obtain ⟨known, same, _⟩ := cur.stageOrigin stage
      rw [origin] at known same
      have distinct := compatible child key (keep _ (by rw [keys]; simp))
      have family : Same m a.id child := same.trans (Same.child distinct)
      have data : Stage m u a counted := by
        refine stage.birth (args := args ++ initial) origin known (some member) (some key)
          rfl rfl rfl rfl rfl rfl ?_ ?_
        · rintro _ eq
          cases eq
          exact ⟨rfl, by simp [member], by simp [member]⟩
        · intro arg ha p hp
          rcases List.mem_append.mp ha with passed | copy
          · exact (pass (entry, args) List.mem_cons_self arg passed p hp).change family.symm
          · rw [initialValues pairs arg copy] at hp
            cases hp
      have advanced : Stage m u a middle := data.emit cur _ (startChecks _ _ _)
      obtain ⟨result, children, new⟩ := finish compatible advanced
        (fun e he => pass e (List.mem_cons_of_mem _ he))
      refine ⟨result, ?_, ?_⟩
      · intro id hid
        rcases List.mem_cons.mp hid with eq | mem
        · exact ⟨⟨_, eq⟩, eq ▸ family⟩
        · exact children _ mem
      · intro d hd
        rcases new d hd with present | nested
        · unfold middle at present
          rw [Machine.emit_strands] at present
          change d ∈ v.strands ++ [member] at present
          rcases List.mem_append.mp present with old | fresh
          · exact .inl old
          · have eq := List.mem_singleton.mp fresh
            subst d
            exact .inr (underJoin cur pending origin stage entry next cells pairs family List.mem_cons_self)
        · exact .inr (fun all sub => nested all (fun i hi => sub i (List.mem_cons_of_mem _ hi)))

theorem Current.inOrder (cur : Current m u a) (origin : u.originOf a.id = o) (site : Nat)
    {entries : List (P × List (String × Held))} {fs : List (Frame P)} {k : Nat}
    (run : inOrderMembers v o site k entries = (w, fs)) :
    w.strands = v.strands ∧ (∀ x ∈ v.members, x ∈ w.members) ∧
    (Compatible m w → Stage m u a v → Passes m a.id entries →
      Stage m u a w ∧ ∀ f ∈ fs, Lineage.Reserved w f.origin ∧ FrameOK m a.id f) := by
  induction entries generalizing v w fs k with
  | nil =>
    cases run
    exact ⟨rfl, fun _ h => h, fun _ s _ => ⟨s, by simp⟩⟩
  | cons pair rest ih =>
    obtain ⟨entry, args⟩ := pair
    let child := childId v o
    let frame : Frame P := { point := entry, act := (child, 0), origin := child }
    let key : MemberKey := { origin := o, site, index := k, taken := false }
    let born := { v with
      store := bindArgs v.store (child, 0) args
      members := v.members ++ [(child, key)] }
    let middle := born.setCounts o { v.counts o with started := (v.counts o).started + 1 }
    change (let (endState, tail) := inOrderMembers middle o site (k + 1) rest;
            (endState, frame :: tail)) = (w, fs) at run
    cases tailRun : inOrderMembers middle o site (k + 1) rest with
    | mk last tail =>
      rw [tailRun] at run
      simp only [Prod.mk.injEq] at run
      obtain ⟨rfl, rfl⟩ := run
      obtain ⟨strands, keep, finish⟩ := ih tailRun
      refine ⟨strands, fun x hx => keep x (List.mem_append_left _ hx), ?_⟩
      intro compatible stage pass
      obtain ⟨known, same, above⟩ := cur.stageOrigin stage
      rw [origin] at known same above
      have listed := keep (child, key) (List.mem_append_right _ List.mem_cons_self)
      have family : Same m a.id child := same.trans (Same.child (compatible _ _ listed))
      have data : Stage m u a middle := by
        refine stage.birth (args := args) origin known none (some key)
          (List.append_nil _).symm rfl rfl rfl rfl rfl (by simp) ?_
        intro arg ha p hp
        exact (pass (entry, args) List.mem_cons_self arg ha p hp).change family.symm
      obtain ⟨result, frames⟩ := finish compatible data (fun e he => pass e (List.mem_cons_of_mem _ he))
      refine ⟨result, ?_⟩
      intro f hf
      rcases List.mem_cons.mp hf with eq | later
      · subst f
        exact ⟨result.index.members _ _ listed, rfl, List.IsPrefix.trans above ⟨_, rfl⟩,
          family, by simp [frame], by simp [frame]⟩
      · exact frames f later

end Kernel.Ordinary

/-! ## Old names

These names moved to the declarations below when their repeats were merged
(#1917). They are kept only so that work begun before the merge still builds.
#1951 deletes this section. Use the new names in new proofs. -/

theorem Kernel.Ordinary.lastEdge : type_of% @Kernel.Lineage.sameEdge := @Kernel.Lineage.sameEdge

theorem Kernel.Ordinary.Known.child :
    type_of% @Kernel.Ordinary.reservedChild := @Kernel.Ordinary.reservedChild

theorem Kernel.Ordinary.Known.fresh :
    type_of% @Kernel.Ordinary.notReserved := @Kernel.Ordinary.notReserved

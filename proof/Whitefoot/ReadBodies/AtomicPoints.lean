module

public import Whitefoot.ReadBodies.Launches

/-!
# The atomic statements of bodies that were read (SHARE-2)

The row of an atomic statement and the node of its begin select the target
with the same `atomicChoice`. A begin whose choice fails has no reading, and
one point with no reading leaves the program without bodies. So a program
with bodies has a target at each atomic point that has a node. The proofs
use only that the two read one function, whatever its reasons to fail.
-/

@[expose] public section


namespace Kernel.ReadBodies

variable {Ty : Type} [DecidableEq Ty]

theorem bind_ok {ε α β : Type} {x : Except ε α} {g : α → Except ε β} {b : β}
    (h : (x >>= g) = .ok b) : ∃ a, x = .ok a ∧ g a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem mapError_ok {ε ε' α : Type} {x : Except ε α} {g : ε → ε'} {a : α}
    (h : x.mapError g = .ok a) : x = .ok a := by
  cases x with
  | error e => cases h
  | ok b => exact congrArg Except.ok (Except.ok.inj h)

/-- A loop that ends without an exception has done each of its steps. `keeps`
lists the elements that the state has gathered. -/
theorem loop_ok {ε α β : Type} {P : α → Prop} {keeps : β → List α} {g : α → β → Except ε (ForInStep β)}
    (step : ∀ x b s, g x b = .ok s → ∃ b', s = .yield b' ∧ P x ∧ keeps b' = keeps b ++ [x]) :
    ∀ {xs : List α} {b c : β}, forIn xs b g = .ok c → (∀ x ∈ xs, P x) ∧ keeps c = keeps b ++ xs
  | [], b, c, h => by
    rw [List.forIn_nil] at h
    obtain rfl := Except.ok.inj h
    exact ⟨fun _ mem => absurd mem List.not_mem_nil, (List.append_nil _).symm⟩
  | x :: xs, b, c, h => by
    rw [List.forIn_cons] at h
    obtain ⟨s, now, rest⟩ := bind_ok h
    obtain ⟨b', rfl, holds, gathered⟩ := step x b s now
    obtain ⟨all, eq⟩ := loop_ok step rest
    refine ⟨fun y mem => ?_, by rw [eq, gathered, List.append_assoc]; rfl⟩
    rcases List.mem_cons.mp mem with rfl | later
    · exact holds
    · exact all y later

/-! ## One point -/

/-- The nodes of an atomic statement's first point hold its begin, whose
reading has a target. -/
theorem pointNodes_chosen {inp : Inputs Ty} {f : SourceFn} {types : BodyTypes Ty} {pos : SPos} {m : Made Ty}
    {r : Unit × Made Ty} {pi : PosInfo} (here : inp.info f pos = some pi) (kind : pi.stmt.prod = "atomic_stmt")
    (read : (pointNodes inp f types pos 0).run m = .ok r) :
    ∃ k ro, atomicChoice inp.prm inp.src { fn := f.name, pos, phase := 0 } (atomicTargets pi.stmt).length =
      .ok (k, ro) := by
  have stage : listStage? inp.prm inp.src f.name pi.stmt 0 = none := by rw [listStage?, kind] <;> rfl
  have whole : partMove? pi.scope pi.stmt = none := by
    have ended : endedOwners pi.scope pi.stmt = [] := by simp [endedOwners, rowExprs, kind] <;> rfl
    rw [partMove?, ended]
  unfold pointNodes at read
  simp only [here, need, pure_bind, stage, whole] at read
  unfold stmtNodes at read
  simp only [kind] at read
  exact beginAtomic_chosen read

/-- A point that was read had its nodes made, from some state. -/
theorem readPoint_nodes {inp : Inputs Ty} {f : SourceFn} {types : BodyTypes Ty} {p : BodyPt} {m m' : Made Ty}
    (read : readPoint inp f types p m = .ok m') :
    ∃ (s : Made Ty) (r : Unit × Made Ty), (pointNodes inp f types p.1 p.2).run s = .ok r := by
  unfold readPoint at read
  obtain ⟨r, nodes, _⟩ := bind_ok read
  exact ⟨_, r, nodes⟩

/-! ## The points of a body -/

omit [DecidableEq Ty] in
private theorem starts_keys {pts : Drafts Ty} : ∀ {acc : List (BodyPt × Nat)} {n : Nat},
    ((pts.foldl (init := (acc, n)) fun (acc, n) (p, ds) => (acc ++ [(p, n)], n + ds.length)).1).map Prod.fst =
      acc.map Prod.fst ++ pts.map Prod.fst := by
  induction pts with
  | nil => intro acc n; exact (List.append_nil _).symm
  | cons x rest ih =>
    intro acc n
    rw [List.foldl_cons, ih]
    simp

/-- The points of a numbered body are those of its drafts. -/
theorem number_points {f : SourceFn} {sig : Body Ty} {pts : Drafts Ty} {m : Made Ty} {b : ReadBody Ty}
    (ok : number f sig pts m = .ok b) : b.points.map Prod.fst = pts.map Prod.fst := by
  unfold number at ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain rfl := Except.ok.inj ok
  exact starts_keys

private theorem returned_points {b : ReadBody Ty} {pts : Drafts Ty} {p : BodyPt}
    (mem : p ∈ (b.returnsAtOnce pts).map Prod.fst) : p ∈ pts.map Prod.fst := by
  unfold ReadBody.returnsAtOnce at mem
  simp only [List.map_map, List.mem_map, List.mem_filter, Function.comp] at mem
  obtain ⟨_, ⟨⟨x, inside, rfl⟩, _⟩, rfl⟩ := mem
  exact List.mem_map.mpr ⟨x, inside, rfl⟩

/-- What is placed among the nodes adds no first point of a statement. -/
def Placing.KeepsFirst (place : Placing Ty) : Prop :=
  ∀ f ds ds', place f ds = .ok ds' → ∀ q, (q, 0) ∈ ds'.map Prod.fst → (q, 0) ∈ ds.map Prod.fst

/-- Each first point of a body that was read had its nodes made. -/
theorem readBody_first {inp : Inputs Ty} {f : SourceFn} {place : Placing Ty} (keeps : place.KeepsFirst)
    {b : ReadBody Ty} (ok : readBody inp f place = .ok b) {q : SPos} (mem : (q, 0) ∈ b.points.map Prod.fst) :
    ∃ (types : BodyTypes Ty) (s : Made Ty) (r : Unit × Made Ty), (pointNodes inp f types q 0).run s = .ok r := by
  unfold readBody at ok
  dsimp only at ok
  split at ok
  case h_2 => cases ok
  rename_i types _
  split at ok
  case h_2 => cases ok
  split at ok
  · obtain ⟨_, bad, _⟩ := bind_ok ok
    cases bad
  split at ok
  · obtain ⟨_, bad, _⟩ := bind_ok ok
    cases bad
  obtain ⟨state, loop, ok⟩ := bind_ok ok
  obtain ⟨placed, put, ok⟩ := bind_ok ok
  obtain ⟨kept, first, ok⟩ := bind_ok ok
  have mem := returned_points (number_points (mapError_ok ok) ▸ mem)
  have mem := keeps _ _ _ (mapError_ok put) q mem
  have all := loop_ok
    (P := fun p : BodyPt => ∃ (s : Made Ty) (r : Unit × Made Ty), (pointNodes inp f types p.1 p.2).run s = .ok r)
    (keeps := fun s => s.2.map Prod.fst)
    (step := fun p s next now => by
      obtain ⟨made, read, now⟩ := bind_ok now
      obtain rfl := Except.ok.inj now
      exact ⟨_, rfl, readPoint_nodes (mapError_ok read), by simp⟩) loop
  rw [all.2] at mem
  exact ⟨types, all.1 _ mem⟩

/-! ## The bodies of a program -/

private theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {a : α} {b : β} :
    ∀ {xs : List (α × β)}, xs.lookup a = some b → (a, b) ∈ xs
  | [], h => nomatch h
  | (x, y) :: xs, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i same
      obtain rfl := eq_of_beq same
      obtain rfl := Option.some.inj h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

/-- A function with a node at a point was read from its source. -/
theorem readBodies_part {inp : Inputs Ty} {place : Placing Ty} {r : ReadBodies Ty}
    (ok : readBodies inp place = .ok r) {fn : String} {p : BodyPt} {n : Nat × Nat}
    (at_ : r.nodeAt fn p = some n) :
    ∃ f b, inp.src.fn? fn = some f ∧ readBody inp f place = .ok b ∧ p ∈ b.points.map Prod.fst := by
  unfold ReadBodies.nodeAt at at_
  obtain ⟨i, found, at_⟩ := Option.bind_eq_some_iff.mp at_
  obtain ⟨b, part, at_⟩ := Option.bind_eq_some_iff.mp at_
  obtain ⟨j, point, _⟩ := Option.map_eq_some_iff.mp at_
  obtain ⟨⟨name, body⟩, listed, eq⟩ := Option.bind_eq_some_iff.mp part
  obtain rfl : body = some b := eq
  obtain ⟨lt, named, _⟩ := List.findIdx?_eq_some_iff_getElem.mp found
  have same : name = fn := by
    rw [List.getElem?_eq_getElem lt] at listed
    rw [Option.some.inj listed] at named
    exact eq_of_beq named
  subst same
  unfold readBodies at ok
  dsimp only at ok
  split at ok
  case isFalse => cases ok
  obtain rfl := Except.ok.inj ok
  simp only [List.map_map, List.getElem?_map] at listed
  obtain ⟨⟨name', sig⟩, _, eq⟩ := Option.map_eq_some_iff.mp listed
  simp only [Function.comp, Prod.mk.injEq] at eq
  obtain ⟨rfl, body⟩ := eq
  obtain ⟨res, src, res_ok⟩ := Option.bind_eq_some_iff.mp body
  obtain ⟨f, fnd, rfl⟩ := Option.map_eq_some_iff.mp src
  cases read : readBody inp f place with
  | error e => rw [read] at res_ok; cases res_ok
  | ok b' =>
    rw [read] at res_ok
    obtain rfl := Option.some.inj res_ok
    exact ⟨f, _, fnd, read, List.mem_map.mpr ⟨(p, j), lookup_mem point, rfl⟩⟩

/-- Every atomic statement whose first point has a node has a target, for the
parameters and the source the bodies were read from. -/
theorem readBodies_chosen {inp : Inputs Ty} {place : Placing Ty} (keeps : place.KeepsFirst) {r : ReadBodies Ty}
    (ok : readBodies inp place = .ok r) {fn : String} {pos : SPos} {n : Nat × Nat}
    (at_ : r.nodeAt fn (pos, 0) = some n) {f : SourceFn} {pi : PosInfo} (source : inp.src.fn? fn = some f)
    (here : inp.info f pos = some pi) (kind : pi.stmt.prod = "atomic_stmt") :
    ∃ k ro, atomicChoice inp.prm inp.src { fn, pos, phase := 0 } (atomicTargets pi.stmt).length = .ok (k, ro) := by
  obtain ⟨g, b, found, read, mem⟩ := readBodies_part ok at_
  obtain rfl := Option.some.inj (source.symm.trans found)
  obtain ⟨types, s, made, nodes⟩ := readBody_first keeps read mem
  have named : f.name = fn := by simpa using List.find?_some source
  exact named ▸ pointNodes_chosen here kind nodes

/-! ## Bodies with launches -/

private theorem later_phase {p q : SPos} {k : Nat} (later : k ≠ 0) (eq : (p, k) = (q, 0)) : False :=
  later (congrArg Prod.snd eq)

omit [DecidableEq Ty] in
private theorem redirect_keys {to : BodyPt → BodyPt} {ds : Drafts Ty} :
    (redirect to ds).map Prod.fst = ds.map Prod.fst := by
  simp [redirect, List.map_map, Function.comp_def]

private theorem launchRun_first {f : SourceFn} {s : SourceSite} {ds : Drafts Ty} {q : SPos}
    (mem : (q, 0) ∈ (launchRun f s ds).map Prod.fst) : (q, 0) ∈ ds.map Prod.fst := by
  unfold launchRun at mem
  obtain ⟨y, inside, eq⟩ := List.mem_map.mp mem
  obtain ⟨x, old, inside⟩ := List.mem_flatMap.mp inside
  have moved := List.mem_map_of_mem (f := Prod.fst) old
  rw [redirect_keys] at moved
  have kept : x.1 ∈ ds.map Prod.fst := moved
  split at inside
  · rcases List.mem_append.mp inside with new | same
    · exfalso
      split at new <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at new
      · rcases new with rfl | rfl
        · have phase := congrArg Prod.snd eq
          simp_all [runReadPoint, runLaunchPoint]
        · exact later_phase (k := runLaunchPoint) (by decide) eq
      · subst new
        exact later_phase (k := runLaunchPoint) (by decide) eq
    · rw [List.mem_singleton.mp same] at eq
      exact eq ▸ kept
  · rw [List.mem_singleton.mp inside] at eq
    exact eq ▸ kept

private theorem leaveRun_first {prm : RowParams} {src : Source} {f : SourceFn} {s : SourceSite} {ds : Drafts Ty}
    {q : SPos} (mem : (q, 0) ∈ (leaveRun prm src f s ds).map Prod.fst) : (q, 0) ∈ ds.map Prod.fst := by
  unfold leaveRun at mem
  split at mem
  · exact mem
  · dsimp only at mem
    split at mem
    · exact mem
    · split at mem
      · exact mem
      · obtain ⟨y, inside, eq⟩ := List.mem_map.mp mem
        have old : ∀ (z : BodyPt × List (Draft Ty)) (g : BodyPt × List (Draft Ty) → BodyPt × List (Draft Ty)),
            (∀ x, (g x).1 = x.1) → z ∈ ds.map g → z.1 ∈ ds.map Prod.fst := fun z g same mem => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
          exact same x ▸ List.mem_map.mpr ⟨x, hx, rfl⟩
        have same : ∀ (c : BodyPt × List (Draft Ty) → Bool) (g : BodyPt × List (Draft Ty) → List (Draft Ty)) x,
            (if c x then x else (x.1, g x)).1 = x.1 := fun c g x => by split <;> rfl
        rcases List.mem_append.mp inside with before | after
        · exact eq ▸ old y _ (same _ _) (List.mem_of_mem_take before)
        · rcases List.mem_cons.mp after with rfl | after
          · exact (later_phase (k := runLeavePhase) (by decide) eq).elim
          · exact eq ▸ old y _ (same _ _) (List.mem_of_mem_drop after)

omit [DecidableEq Ty] in
private theorem intoLoop_keys {entry : BodyPt} {ds : Drafts Ty} {e : Next} {p : BodyPt}
    (mem : p ∈ (intoLoop entry ds e).2.map Prod.fst) : p ∈ ds.map Prod.fst := by
  unfold intoLoop at mem
  repeat' split at mem
  all_goals first
    | exact mem
    | (obtain ⟨x, inside, eq⟩ := List.mem_map.mp mem
       exact List.mem_map.mpr ⟨x, (List.mem_filter.mp inside).1, eq⟩)

private theorem launchLoop_first {s : SourceSite} {ds ds' : Drafts Ty} (ok : launchLoop s ds = .ok ds') {q : SPos}
    (mem : (q, 0) ∈ ds'.map Prod.fst) : (q, 0) ∈ ds.map Prod.fst := by
  unfold launchLoop at ok
  dsimp only at ok
  split at ok
  · exact Except.ok.inj ok ▸ mem
  · split at ok
    · rename_i e _
      obtain rfl := Except.ok.inj ok
      obtain ⟨y, inside, eq⟩ := List.mem_map.mp mem
      obtain ⟨x, old, inside⟩ := List.mem_flatMap.mp inside
      have kept : x.1 ∈ ds.map Prod.fst := intoLoop_keys (List.mem_map.mpr ⟨x, old, rfl⟩)
      split at inside
      · rcases List.mem_cons.mp inside with rfl | inside
        · exact (later_phase (k := 2) (by decide) eq).elim
        · rw [List.mem_singleton.mp inside] at eq
          exact (later_phase (k := loopLaunchPhase) (by decide) eq).elim
      · split at inside
        · rw [List.mem_singleton.mp inside] at eq
          exact eq ▸ kept
        · rw [List.mem_singleton.mp inside] at eq
          exact eq ▸ kept
    · cases ok

/-- The launches of overlap sites stand at points of their own. -/
theorem placeLaunches_keepsFirst (prm : RowParams) (src : Source) (sites : List SourceSite) :
    (placeLaunches prm src sites : Placing Ty).KeepsFirst := by
  intro f ds ds' ok q mem
  unfold placeLaunches at ok
  generalize sites.filter (·.fn == f.name) = ss at ok
  induction ss generalizing ds with
  | nil =>
    rw [List.foldlM_nil] at ok
    exact Except.ok.inj ok ▸ mem
  | cons s ss ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid, now, rest⟩ := bind_ok ok
    have mem := ih mid rest
    split at now
    · split at now
      · obtain rfl := Except.ok.inj now
        exact leaveRun_first (launchRun_first mem)
      · exact Except.ok.inj now ▸ mem
    · exact launchLoop_first now mem

/-- The same of the bodies a reader takes from a code with overlap sites, for
the parameters the code runs with. -/
theorem readLaunched_chosen {inp : Inputs Ty} {sites : List SourceSite} {r : ReadBodies Ty}
    (ok : readLaunched inp sites = .ok r) {fn : String} {pos : SPos} {n : Nat × Nat}
    (at_ : r.nodeAt fn (pos, 0) = some n) {f : SourceFn} {pi : PosInfo} (source : inp.src.fn? fn = some f)
    (here : inp.info f pos = some pi) (kind : pi.stmt.prod = "atomic_stmt") :
    ∃ k ro, atomicChoice inp.prm inp.src { fn, pos, phase := 0 } (atomicTargets pi.stmt).length = .ok (k, ro) := by
  unfold readLaunched at ok
  obtain ⟨k, ro, chosen⟩ := readBodies_chosen (placeLaunches_keepsFirst _ _ _) ok at_ source here kind
  refine ⟨k, ro, Eq.trans ?_ chosen⟩
  generalize (atomicTargets pi.stmt).length = count
  match count with
  | 0 | 1 | _ + 2 => simp only [atomicChoice] <;> rfl

/-- No reason of `atomicChoice` stops a row at an atomic point that has a
node. The two readers of the bodies are the two ways of `readParallel`. -/
theorem atomicPoint_notStopped {inp : Inputs Ty} {sites : List SourceSite} {r : ReadBodies Ty}
    (ok : (if sites.isEmpty then readBodies inp else readLaunched inp sites) = .ok r) {fn : String} {pos : SPos}
    {n : Nat × Nat} (at_ : r.nodeAt fn (pos, 0) = some n) {f : SourceFn} {pi : PosInfo}
    (source : inp.src.fn? fn = some f) (here : inp.info f pos = some pi) (kind : pi.stmt.prod = "atomic_stmt")
    (why : String) :
    atomicChoice inp.prm inp.src { fn, pos, phase := 0 } (atomicTargets pi.stmt).length ≠ .error why := by
  have chosen : ∃ k ro, atomicChoice inp.prm inp.src { fn, pos, phase := 0 } (atomicTargets pi.stmt).length =
      .ok (k, ro) := by
    split at ok
    · exact readBodies_chosen (fun _ _ _ same _ mem => Except.ok.inj same ▸ mem) ok at_ source here kind
    · exact readLaunched_chosen ok at_ source here kind
  obtain ⟨k, ro, eq⟩ := chosen
  rw [eq]
  exact fun err => nomatch err

end Kernel.ReadBodies

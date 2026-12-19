import Whitefoot.TypeProof.InstanceChecks
import Whitefoot.TypeProof.SelectedItems

/-! # Reading the full written argument list (L3, piece 14.4)

The type projection forgets functions nested inside nominal types.
Use the elaborated head for its identity and the written children for
its arguments. A binding changes both the scope and the source of tokens.
-/

namespace Kernel.L3.FullArguments

open Modules (DeclRef DeclView FileId ModId Site TyW)

/-- Within one program a binding's own scope determines both its lists.
Keep the declaration itself even when the inventory has duplicate names. -/
structure Key where
  m : ModId
  f : FileId
  d : DeclView
  deriving DecidableEq

def key (sc : NameScope) : Key := ⟨sc.m, sc.f, sc.d⟩

def Key.scope (k : Key) (sc : NameScope) : NameScope :=
  NameScope.of sc.pr sc.l3 sc.p k.m k.f k.d

structure Table where
  known : List Key := []
  done : List (Key × List Argument) := []

def Table.get (t : Table) (k : Key) : Option (List Argument) :=
  (t.done.find? fun row => decide (row.1 = k)).map Prod.snd

inductive Answer where
  | ok (xs : List Argument)
  | need (k : Key)
  | bad

def Answer.thenRead (a : Answer) (f : List Argument → Answer) : Answer :=
  match a with
  | .ok xs => f xs
  | .need k => .need k
  | .bad => .bad

def many (one : TyW → Answer) : List TyW → Answer
  | [] => .ok []
  | w :: ws => (one w).thenRead fun xs =>
    (many one ws).thenRead fun ys => .ok (xs ++ ys)

/-- A single head can supply any number of arguments. Only a function
or nominal application recursively reads the children as actuals. -/
inductive Head where
  | ready (xs : List Argument)
  | node (build : List Argument → Argument) (items : List TyW)
  | binding (k : Key)
  | member (k : Key) (b : DeclView) (ordinal : Nat)
  | invalid

def typed (sc : NameScope) (pt : Point) (s : Site) (w : TyW) : Head :=
  match elabTy sc pt s w with
  | .error _ => .invalid
  | .ok ty =>
    match atomOf ty with
    | some a => .ready [a]
    | none =>
      match ty, w with
      | .named d _ _, .name _ n :: rest =>
        match takeItems (rest.length + 1) n rest with
        | some (items, []) => .node (.nominal d) items
        | _ => .invalid
      | _, _ => .invalid

def named (sc : NameScope) (pt : Point) (s : Site) (q : Modules.Path) (n : Nat) (rest : TyW) : Head :=
  match groupTarget sc pt s q with
  | none => typed sc pt s (.name q n :: rest)
  | some (.iface r _) =>
    match takeItems (rest.length + 1) n rest with
    | some (items, []) =>
      match introductionOf sc r items with
      | some (gi, g) => .ready (forwards sc gi g)
      | none => .invalid
    | _ => .invalid
  | some (.binding r b) =>
    if n = 0 ∧ rest = [] then
      match scopeOf sc r b with
      | some src => .binding (key src)
      | none => .invalid
    else .invalid

def callable (sc : NameScope) (pt : Point) (s : Site) (q : Modules.Path) (n a : Nat) (rest : TyW) : Head :=
  if a == 0 then
    match fnArgTarget sc q pt s with
    | .ok (.formal j) => if n = 0 ∧ rest = [] then .ready [.fnParam j] else .invalid
    | .ok (.member r b j) =>
      if n = 0 ∧ rest = [] then
        match scopeOf sc r b with
        | some src => .member (key src) b j
        | none => .invalid
      else .invalid
    | .ok target =>
      if target.takesArguments sc || n == 0 then
        match target.ordinaryRef, takeItems (rest.length + 1) n rest with
        | some r, some (items, []) => .node (.function r) items
        | _, _ => .invalid
      else .invalid
    | .error _ => .invalid
  else if n == 0 then
    match takeItems (rest.length + 1) a rest with
    | some (qualifier, []) =>
      match fnArgTarget sc q pt s qualifier with
      | .ok (.formal j) => .ready [.fnParam j]
      | _ => .invalid
    | _ => .invalid
  else .invalid

def decode (sc : NameScope) (pt : Point) (s : Site) : TyW → Head
  | [.const c] =>
    match elabConst sc pt s c with
    | .ok a => .ready [.constant a]
    | .error _ => .invalid
  | .fnArg q n a :: rest => callable sc pt s q n a rest
  | .name q n :: rest => named sc pt s q n rest
  | w => typed sc pt s w

def Head.run (h : Head) (t : Table) (children : List TyW → Answer) : Answer :=
  match h with
  | .ready xs => .ok xs
  | .node build items => (children items).thenRead fun xs => .ok [build xs]
  | .binding k =>
    match t.get k with
    | some xs => .ok xs
    | none => .need k
  | .member k b j =>
    match t.get k with
    | some xs =>
      match bindingMemberArg b j xs with
      | some x => if x.kind = .fn then .ok [x] else .bad
      | none => .bad
    | none => .need k
  | .invalid => .bad

def items (t : Table) (sc : NameScope) (pt : Point) (s : Site) : Nat → List TyW → Answer
  | 0, _ => .bad
  | depth + 1, ws =>
    many (fun w => (decode sc pt s w).run t (items t sc pt s depth)) ws

def readList (t : Table) (sc : NameScope) (pt : Point) (s : Site) (ws : List TyW) : Answer :=
  items t sc pt s (ws.flatten.length + 1) ws

def destination (src : NameScope) (q : Modules.Path) : Option NameScope :=
  match groupTarget src none (src.d.sitesAt 0 0 src.d.site).argument q with
  | some (.iface r i) => scopeOf src r i
  | _ => none

def body (t : Table) (src : NameScope) : Answer :=
  let b := src.d
  match b.bindsTo with
  | none => .bad
  | some (target, args) =>
    match destination src target with
    | none => .bad
    | some dst =>
      if b.entries.map (·.member) = dst.d.members.map (·.name) then
        (readList t src none (b.sitesAt 0 0 b.site).argument args).thenRead fun xs =>
          if xs.map (some ·.kind) = interfacePositions dst.d then
            (readList t src none b.site (b.entries.map entryItem)).thenRead fun ys => .ok (xs ++ ys)
          else .bad
      else .bad

/-- An attempt can discover a declaration or complete one. A second
request for a pending key leaves the other declarations to be tried. -/
def discover (t : Table) (k : Key) : Option Table :=
  if k ∈ t.known then none else some { t with known := k :: t.known }

def attempt (sc : NameScope) (t : Table) (k : Key) : Option Table :=
  match t.get k with
  | some _ => none
  | none =>
    match body t (k.scope sc) with
    | .ok xs => some { t with done := (k, xs) :: t.done }
    | .need other => discover t other
    | .bad => none

def advance (sc : NameScope) (t : Table) (root : Answer) : Option Table :=
  match root with
  | .need k => (discover t k).orElse fun _ => t.known.findSome? (attempt sc t)
  | _ => none

def settle (sc : NameScope) (root : Table → Answer) : Nat → Table → Answer × Table
  | 0, t => (root t, t)
  | n + 1, t =>
    let a := root t
    match advance sc t a with
    | none => (a, t)
    | some t' => settle sc root n t'

def run (sc : NameScope) (pt : Point) (s : Site) (ws : List TyW) : Answer × Table :=
  let root := fun t => readList t sc pt s ws
  let a := root {}
  match advance sc {} a with
  | none => (a, {})
  | some t => settle sc root (2 * bindingBound sc.p - 1) t

def read : FullReader := fun sc pt s ws =>
  match (run sc pt s ws).1 with
  | .ok xs => some xs
  | _ => none

variable {sc src : NameScope} {pt : Point} {s : Site} {t : Table} {k : Key}
  {xs ys : List Argument} {ws : List TyW} {r : DeclRef} {b : DeclView}

/-! ## A finite cover independent of graph validity -/

private def homes (p : Modules.Program) (f : FileId) : List ModId :=
  ⟨p.ownRoot, []⟩ :: (List.range (f.1.length + 1)).map fun i => ⟨f.1.take i, f.1.drop i⟩

private def keys (p : Modules.Program) : List Key :=
  p.records.flatMap fun (f, v) =>
    (homes p f).flatMap fun m => v.decls.map fun d => ⟨m, f, d⟩

private theorem key_count (p : Modules.Program) : (keys p).length = bindingBound p := by
  have row (f : FileId) (ds : List DeclView) (ms : List ModId) :
      (ms.flatMap fun m => ds.map fun d => Key.mk m f d).length = ms.length * ds.length := by
    induction ms with
    | nil => simp
    | cons m ms ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  unfold keys bindingBound
  generalize p.records = rs
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    obtain ⟨f, v⟩ := a
    simp only [List.flatMap_cons, List.length_append, row, ih, List.map_cons, List.sum_cons]
    simp [homes]

private theorem home {p : Modules.Program} {m : ModId} {f : FileId}
    (h : f ∈ p.recordsOf m) : m ∈ homes p f := by
  apply List.mem_cons.mpr
  unfold Modules.Program.recordsOf at h
  split at h
  · left
    rename_i hb
    unfold Modules.Program.isBundleModule at hb
    split at hb
    · exact eq_of_beq hb
    · contradiction
  · right
    have hd : f.1 = m.pkg ++ m.path := by
      rcases List.mem_append.mp h with hi | hi
      · split at hi
        · cases List.mem_singleton.mp hi
          rfl
        · contradiction
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi
        rfl
    apply List.mem_map.mpr
    refine ⟨m.pkg.length, List.mem_range.mpr ?_, ?_⟩
    · rw [hd, List.length_append]
      omega
    · simp [hd]

private theorem stored {rs : List (FileId × Modules.RecordView)} {f : FileId}
    {v : Modules.RecordView} (h : rs.lookup f = some v) : (f, v) ∈ rs := by
  induction rs with
  | nil => contradiction
  | cons a rs ih =>
    obtain ⟨g, w⟩ := a
    by_cases eq : f = g
    · subst g
      simp at h
      simp [h]
    · have ne : (f == g) = false := by simp [eq]
      exact List.mem_cons_of_mem _ (ih (by simpa only [List.lookup, ne] using h))

private theorem source_key (h : scopeOf sc r b = some src) :
    src.d = b ∧ (key src).scope sc = src ∧ key src ∈ keys sc.p ∧ r = .decl src.m b.name := by
  obtain ⟨⟨m, f⟩, found, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨rfl, rfl, ?_⟩
  cases r with
  | prel => contradiction
  | decl n name =>
    unfold declSource at found
    obtain ⟨g, hg, eq⟩ := Option.map_eq_some_iff.mp found
    cases eq
    have mem := List.find?_some hg
    obtain ⟨d, hd, same⟩ := List.any_eq_true.mp mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at same
    have he : d = b := same.2
    subst d
    refine ⟨?_, congrArg (DeclRef.decl m) (eq_of_beq same.1).symm⟩
    unfold Modules.Program.view at hd
    cases hv : sc.p.records.lookup f with
    | none =>
      rw [hv] at hd
      exact (List.not_mem_nil hd).elim
    | some v =>
      rw [hv] at hd
      unfold keys
      exact List.mem_flatMap.mpr ⟨(f, v), stored hv,
        List.mem_flatMap.mpr ⟨m, home (List.mem_of_find?_eq_some hg), List.mem_map.mpr ⟨b, hd, rfl⟩⟩⟩

/-- A cover of both of the checker's binding memos, including lookups
made before the program's module graph is checked. -/
def bindingKeys (p : Modules.Program) : List BindingKey :=
  (keys p).map fun k => ⟨.decl k.m k.d.name, k.d⟩

theorem bindingKeys_length (p : Modules.Program) : (bindingKeys p).length = bindingBound p := by
  rw [bindingKeys, List.length_map, key_count]

theorem bindingKeys_mem (h : scopeOf sc r b = some src) : BindingKey.mk r b ∈ bindingKeys sc.p := by
  obtain ⟨hd, _, mem, ref⟩ := source_key h
  exact List.mem_map.mpr ⟨key src, mem, by simp only [key, hd, ref]⟩

/-! ## The evidence stored for a completed declaration -/

private def Body (src : NameScope) (zs : List Argument) : Prop :=
  ∃ target args dst xs ys, src.d.bindsTo = some (target, args) ∧
    BindingTarget src target dst ∧
    Expands src none (src.d.sitesAt 0 0 src.d.site).argument args xs ∧
    xs.map (some ·.kind) = interfacePositions dst.d ∧
    src.d.entries.map (·.member) = dst.d.members.map (·.name) ∧
    Expands src none src.d.site (src.d.entries.map entryItem) ys ∧ zs = xs ++ ys

private theorem destination_iff {q : Modules.Path} {dst : NameScope} :
    destination src q = some dst ↔ BindingTarget src q dst := by
  constructor
  · unfold destination
    split
    · rename_i r i he
      exact fun h => ⟨r, i, he, h⟩
    · intro h; contradiction
  · rintro ⟨r, i, hg, hs⟩
    simp [destination, hg, hs]

private def Sound (sc : NameScope) (t : Table) : Prop :=
  ∀ k zs, t.get k = some zs → Body (k.scope sc) zs

private theorem Sound.inside (h : Sound sc t) (k : Key) : Sound (k.scope sc) t := h

private theorem binding_expands {q : Modules.Path}
    (hg : groupTarget sc pt s q = some (.binding r b))
    (hs : scopeOf sc r b = some src) (h : Body src xs) :
    Expands sc pt s [[.name q 0]] xs := by
  obtain ⟨target, args, dst, as, es, ha, ht, hx, hk, hm, he, rfl⟩ := h
  have e := (source_key hs).1
  rw [e] at ha hx hm he
  exact .binding _ _ _ _ _ _ _ _ _ _ _ _ hg hs ha ht hx hk hm he

/-- Even a demand made while reading an ill-formed list has a real source. -/
private def Valid (sc : NameScope) (P : List Argument → Prop) : Answer → Prop
  | .ok zs => P zs
  | .need k => k ∈ keys sc.p
  | .bad => True

private theorem bind_valid {a : Answer} {f : List Argument → Answer}
    {P Q : List Argument → Prop} (ha : Valid sc P a)
    (hf : ∀ zs, P zs → Valid sc Q (f zs)) : Valid sc Q (a.thenRead f) := by
  cases a with
  | ok zs => exact hf _ ha
  | need | bad => exact ha

private theorem many_valid {one : TyW → Answer}
    (h : ∀ w, Valid sc (Expands sc pt s [w]) (one w)) :
    Valid sc (Expands sc pt s ws) (many one ws) := by
  induction ws with
  | nil => exact Expands.nil _ _ _
  | cons w ws ih =>
    rw [many]
    exact bind_valid (h w) fun _ left => bind_valid ih fun _ right =>
      Expands.append _ _ _ _ _ _ _ left right

private theorem atom_sound {ty : Ty} {a : Argument} (h : atomOf ty = some a) :
    (∀ d ts cs, ty ≠ .named d ts cs) ∧ typePart a = some ty := by
  cases ty <;> simp [atomOf] at h
  all_goals subst a; exact ⟨by simp, rfl⟩

private theorem typed_valid {w : TyW} {children : List TyW → Answer}
    (hc : ∀ vs, Valid sc (Expands sc pt s vs) (children vs))
    (hn : ∀ q n rest, w = .name q n :: rest → groupTarget sc pt s q = none) :
    Valid sc (Expands sc pt s [w]) ((typed sc pt s w).run t children) := by
  unfold typed
  split
  · trivial
  next ty ht =>
    split
    next a ha => exact Expands.atom _ _ _ _ _ _ hn ht (atom_sound ha).1 (atom_sound ha).2
    · split
      next d ts cs q n rest =>
        split
        next vs hv =>
          exact bind_valid (hc vs) fun _ he => Expands.nominal _ _ _ _ _ _ _ _ _ _ _
            (hn _ _ _ rfl) hv ht he
        · trivial
      · trivial

private theorem named_valid {q : Modules.Path} {n : Nat} {rest : TyW} {children : List TyW → Answer}
    (ok : Sound sc t) (hc : ∀ vs, Valid sc (Expands sc pt s vs) (children vs)) :
    Valid sc (Expands sc pt s [.name q n :: rest]) ((named sc pt s q n rest).run t children) := by
  unfold named
  split
  next hg =>
    apply typed_valid hc
    intro a i ts he
    cases he
    exact hg
  next r d hg =>
    split
    next vs hv =>
      split
      next gi g hi => exact Expands.group _ _ _ _ _ _ _ _ _ _ _ hg hv hi
      · trivial
    · trivial
  next r b hg =>
    split
    next h =>
      obtain ⟨rfl, rfl⟩ := h
      split
      next src hs =>
        simp only [Head.run]
        split
        next zs hz =>
          have hb := ok _ _ hz
          rw [(source_key hs).2.1] at hb
          exact binding_expands hg hs hb
        · exact (source_key hs).2.2.1
      · trivial
    · trivial

private theorem callable_valid {q : Modules.Path} {n a : Nat} {rest : TyW} {children : List TyW → Answer}
    (ok : Sound sc t) (hc : ∀ vs, Valid sc (Expands sc pt s vs) (children vs)) :
    Valid sc (Expands sc pt s [.fnArg q n a :: rest]) ((callable sc pt s q n a rest).run t children) := by
  unfold callable
  split
  next ha =>
    have ea : a = 0 := eq_of_beq ha
    subst a
    split
    next j ht =>
      split
      next h =>
        obtain ⟨rfl, rfl⟩ := h
        exact Expands.formal _ _ _ _ _ _ _ _ rfl ht
      · trivial
    next r b j ht =>
      split
      next h =>
        obtain ⟨rfl, rfl⟩ := h
        split
        next src hs =>
          simp only [Head.run]
          split
          next zs hz =>
            split
            next x hx =>
              split
              next kind =>
                have hb := ok _ _ hz
                rw [(source_key hs).2.1] at hb
                exact Expands.boundMember _ _ _ _ _ _ _ _ _ _ ht hs
                  (binding_expands (fnArgTarget_member_prefix ht).2 hs hb) hx kind
              · trivial
            · trivial
          · exact (source_key hs).2.2.1
        · trivial
      · trivial
    next target ht =>
      split
      next valid =>
        split
        next r vs hr hv =>
          exact bind_valid (hc vs) fun _ he => Expands.function _ _ _ _ _ _ _ _ _ _ ht hr valid hv he
        · trivial
      · trivial
    · trivial
  next =>
    split
    next hn =>
      have en : n = 0 := eq_of_beq hn
      subst n
      split
      next qualifier hq =>
        split
        next j ht => exact Expands.formal _ _ _ _ _ _ _ _ hq ht
        · trivial
      · trivial
    · trivial

private theorem decode_valid {children : List TyW → Answer}
    (ok : Sound sc t) (hc : ∀ vs, Valid sc (Expands sc pt s vs) (children vs)) (w : TyW) :
    Valid sc (Expands sc pt s [w]) ((decode sc pt s w).run t children) := by
  cases w with
  | nil => exact typed_valid hc (by intros; contradiction)
  | cons tok rest =>
    cases tok with
    | name => exact named_valid ok hc
    | fnArg => exact callable_valid ok hc
    | const c =>
      cases rest with
      | nil =>
        simp only [decode]
        split
        next a ha => exact Expands.const _ _ _ _ _ ha
        · trivial
      | cons => exact typed_valid hc (by intro _ _ _ e; cases e)
    | _ => exact typed_valid hc (by intro _ _ _ e; cases e)

private theorem read_valid (ok : Sound sc t) (pt : Point) (s : Site) (ws : List TyW) :
    Valid sc (Expands sc pt s ws) (readList t sc pt s ws) := by
  unfold readList
  generalize ws.flatten.length + 1 = depth
  induction depth generalizing ws with
  | zero => trivial
  | succ n ih =>
    rw [items]
    exact many_valid (decode_valid ok ih)

private theorem body_valid (ok : Sound sc t) : Valid sc (Body sc) (body t sc) := by
  unfold body
  dsimp only
  split
  · trivial
  next target args ha =>
    split
    · trivial
    next dst ht =>
      split
      next hm =>
        apply bind_valid (read_valid ok _ _ _)
        intro as hx
        split
        next hk =>
          apply bind_valid (read_valid ok _ _ _)
          intro es he
          exact ⟨target, args, dst, as, es, ha, destination_iff.mp ht, hx, hk, hm, he, rfl⟩
        · trivial
      · trivial


/-! ## The bound counts progress, including discovery before completion -/

private structure Inv (sc : NameScope) (t : Table) : Prop where
  sound : Sound sc t
  unique : t.known.Nodup
  covered : t.known ⊆ keys sc.p
  once : (t.done.map Prod.fst).Nodup
  seen : t.done.map Prod.fst ⊆ t.known

private def score (t : Table) := t.known.length + t.done.length

private theorem Inv.limit (h : Inv sc t) : score t ≤ 2 * bindingBound sc.p := by
  have hk := h.unique.length_le_of_subset h.covered
  have hd := h.once.length_le_of_subset h.seen
  rw [key_count] at hk
  rw [List.length_map] at hd
  unfold score
  omega

private theorem unseen (miss : t.get k = none) : k ∉ t.done.map Prod.fst := by
  intro h
  obtain ⟨⟨j, zs⟩, hm, he⟩ := List.mem_map.mp h
  change j = k at he
  subst j
  unfold Table.get at miss
  have e := List.find?_eq_none.mp (Option.map_eq_none_iff.mp miss) (k, zs) hm
  simp at e

private theorem Inv.push (h : Inv sc t) (miss : t.get k = none) (seen : k ∈ t.known)
    (hb : Body (k.scope sc) xs) : Inv sc { t with done := (k, xs) :: t.done } := by
  refine ⟨?_, h.unique, h.covered, List.nodup_cons.mpr ⟨unseen miss, h.once⟩, ?_⟩
  · intro j ys get
    by_cases eq : k = j
    · subst j
      simp [Table.get] at get
      exact get ▸ hb
    · apply h.sound
      simpa [Table.get, eq] using get
  · intro j hj
    rcases List.mem_cons.mp hj with e | e
    · exact e.symm ▸ seen
    · exact h.seen e

variable {u : Table}

private theorem discover_progress (h : Inv sc t) (covered : k ∈ keys sc.p)
    (step : discover t k = some u) : Inv sc u ∧ score t < score u := by
  unfold discover at step
  split at step
  · contradiction
  next fresh =>
    cases step
    refine ⟨⟨h.sound, List.nodup_cons.mpr ⟨fresh, h.unique⟩, ?_, h.once, ?_⟩, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact covered
      · exact h.covered hj
    · intro j hj
      exact List.mem_cons_of_mem _ (h.seen hj)
    · simp [score]

private theorem attempt_progress (h : Inv sc t) (seen : k ∈ t.known)
    (step : attempt sc t k = some u) : Inv sc u ∧ score t < score u := by
  have hv := body_valid (h.sound.inside k)
  unfold attempt at step
  split at step
  · contradiction
  next miss =>
    cases hb : body t (k.scope sc) with
    | ok zs =>
      rw [hb] at hv step
      cases step
      exact ⟨h.push miss seen hv, by simp [score]⟩
    | need j =>
      rw [hb] at hv step
      exact discover_progress h hv step
    | bad => rw [hb] at step; contradiction

private theorem found_attempt {ks : List Key} (step : ks.findSome? (attempt sc t) = some u) :
    ∃ j ∈ ks, attempt sc t j = some u := by
  induction ks with
  | nil => contradiction
  | cons j ks ih =>
    cases he : attempt sc t j with
    | some v =>
      simp [he] at step
      exact ⟨j, by simp, step ▸ he⟩
    | none =>
      obtain ⟨i, hi, e⟩ := ih (by simpa [he] using step)
      exact ⟨i, List.mem_cons_of_mem _ hi, e⟩

private theorem advance_progress {a : Answer} {P : List Argument → Prop}
    (h : Inv sc t) (hv : Valid sc P a) (step : advance sc t a = some u) :
    Inv sc u ∧ score t < score u := by
  cases a with
  | ok | bad => contradiction
  | need j =>
    cases hd : discover t j with
    | some v =>
      have eq : v = u := by simpa [advance, hd] using step
      exact discover_progress h hv (eq ▸ hd)
    | none =>
      obtain ⟨i, hi, e⟩ := found_attempt (ks := t.known) (sc := sc) (t := t) (u := u)
        (by simpa [advance, hd] using step)
      exact attempt_progress h hi e

private def Settled (sc : NameScope) (root : Table → Answer) (out : Answer × Table) : Prop :=
  out.1 = root out.2 ∧ Sound sc out.2 ∧ advance sc out.2 out.1 = none

private theorem settled {root : Table → Answer} {P : List Argument → Prop}
    (valid : ∀ v, Sound sc v → Valid sc P (root v))
    (n : Nat) (h : Inv sc t) (enough : 2 * bindingBound sc.p ≤ score t + n) :
    Settled sc root (settle sc root n t) := by
  induction n generalizing t with
  | zero =>
    refine ⟨rfl, h.sound, ?_⟩
    change advance sc t (root t) = none
    cases he : advance sc t (root t) with
    | none => rfl
    | some u =>
      obtain ⟨ok, lt⟩ := advance_progress h (valid t h.sound) he
      have upper := ok.limit
      omega
  | succ n ih =>
    simp only [settle]
    cases he : advance sc t (root t) with
    | none => exact ⟨rfl, h.sound, he⟩
    | some u =>
      obtain ⟨ok, lt⟩ := advance_progress h (valid t h.sound) he
      exact ih ok (by omega)

private theorem run_stable (sc : NameScope) (pt : Point) (s : Site) (ws : List TyW) :
    Settled sc (fun v => readList v sc pt s ws) (run sc pt s ws) := by
  let root := fun v => readList v sc pt s ws
  have start : Inv sc {} :=
    ⟨by intro k zs h; contradiction, by simp, by simp, by simp, by simp⟩
  unfold run
  dsimp only
  cases he : advance sc {} (readList {} sc pt s ws) with
  | none => exact ⟨rfl, start.sound, he⟩
  | some u =>
    obtain ⟨inv, lt⟩ := advance_progress start (read_valid start.sound pt s ws) he
    exact settled (root := root) (fun _ h => read_valid h pt s ws) _ inv (by omega)

/-! ## A derivable list returns, or its first blocker is new

A blocked root makes every known declaration available for an attempt.
Under that condition a pending derivable binding would itself be able to
make progress. This argument needs no global acyclicity premise. -/

private def Still (sc : NameScope) (t : Table) : Prop :=
  ∀ j ∈ t.known, attempt sc t j = none

private def Gives (sc : NameScope) (t : Table) (a : Answer) (xs : List Argument) : Prop :=
  a = .ok xs ∨ ∃ j, a = .need j ∧ (Still sc t → j ∉ t.known)

private theorem Gives.bind {a : Answer} {f : List Argument → Answer}
    (h : Gives sc t a xs) (hnext : Gives sc t (f xs) ys) :
    Gives sc t (a.thenRead f) ys := by
  rcases h with rfl | ⟨j, rfl, hj⟩
  · exact hnext
  · exact .inr ⟨j, rfl, hj⟩

private theorem Gives.node {a : Answer} (h : Gives sc t a xs) (f : List Argument → Argument) :
    Gives sc t (a.thenRead fun zs => .ok [f zs]) [f xs] :=
  h.bind (.inl rfl)

private theorem items_single (t : Table) (sc : NameScope) (pt : Point) (s : Site) (n : Nat)
    (w : TyW) : items t sc pt s (n + 1) [w] =
      (decode sc pt s w).run t (items t sc pt s n) := by
  rw [items, many, many]
  cases (decode sc pt s w).run t (items t sc pt s n) <;> simp [Answer.thenRead]

private theorem items_cons (t : Table) (sc : NameScope) (pt : Point) (s : Site) (n : Nat)
    (w : TyW) (ws : List TyW) : items t sc pt s (n + 1) (w :: ws) =
      (items t sc pt s (n + 1) [w]).thenRead fun as =>
      (items t sc pt s (n + 1) ws).thenRead fun bs => .ok (as ++ bs) := by
  rw [items_single]
  simp only [items, many]

private theorem decode_atom {w : TyW} {ty : Ty} {a : Argument}
    (hn : ∀ q n rest, w = .name q n :: rest → groupTarget sc pt s q = none)
    (ht : elabTy sc pt s w = .ok ty) (ha : ∀ d ts cs, ty ≠ .named d ts cs)
    (hp : typePart a = some ty) : decode sc pt s w = .ready [a] := by
  have eq : typed sc pt s w = .ready [a] := by simp [typed, ht, atom_readback ha hp]
  cases w with
  | nil => exact eq
  | cons tok rest =>
    cases tok with
    | const c =>
      cases rest with
      | nil => exact (elabTy_const_ne_ok _ _ _ _ _ ht).elim
      | cons => exact eq
    | fnArg => exact (elabTy_fnArg_ne_ok _ _ _ _ _ _ _ _ ht).elim
    | name q n => simpa only [decode, named, hn q n rest rfl] using eq
    | _ => exact eq

private theorem new_key {j : Key} (h : discover t j = none) : j ∈ t.known := by
  by_cases mem : j ∈ t.known
  · exact mem
  · simp [discover, mem] at h

private theorem pending {target : Modules.Path} {dst : NameScope}
    (ha : src.d.bindsTo = some (target, ws)) (ht : BindingTarget src target dst)
    (hx : Gives src t (readList t src none (src.d.sitesAt 0 0 src.d.site).argument ws) xs)
    (hk : xs.map (some ·.kind) = interfacePositions dst.d)
    (hm : src.d.entries.map (·.member) = dst.d.members.map (·.name))
    (hy : Gives src t (readList t src none src.d.site (src.d.entries.map entryItem)) ys)
    (eq : (key src).scope sc = src) (miss : t.get (key src) = none) :
    Still sc t → key src ∉ t.known := by
  intro still mem
  have no := still _ mem
  have inner : Still src t := by
    have h : Still ((key src).scope sc) t := still
    rwa [eq] at h
  simp only [attempt, miss, eq, body, ha, destination_iff.mpr ht, ite_eq_left hm] at no
  rcases hx with ex | ⟨j, ex, fresh⟩
  · simp only [ex, Answer.thenRead, ite_eq_left hk] at no
    rcases hy with ey | ⟨j, ey, fresh⟩
    · rw [ey] at no
      contradiction
    · rw [ey] at no
      exact fresh inner (new_key no)
  · rw [ex] at no
    exact fresh inner (new_key no)

private theorem complete_items (ex : Expands sc pt s ws xs) (ok : Sound sc t)
    (depth : Nat) (enough : ws.flatten.length < depth) :
    Gives sc t (items t sc pt s depth ws) xs := by
  induction ex generalizing depth with
  | nil =>
    cases depth with
    | zero => omega
    | succ n => exact .inl rfl
  | append sc pt s w ws as bs _ _ head tail =>
    cases depth with
    | zero => omega
    | succ n =>
      rw [items_cons]
      simp only [List.flatten_cons, List.length_append] at enough
      have left := head ok (n+1) (by simp; omega)
      have right := tail ok (n+1) (by omega)
      exact left.bind (right.bind (.inl rfl))
  | const sc pt s c a hc =>
    cases depth with
    | zero => omega
    | succ n =>
      left
      simp [items_single, decode, hc, Head.run]
  | atom sc pt s w ty a hn ht ha hp =>
    cases depth with
    | zero => omega
    | succ n =>
      left
      rw [items_single, decode_atom hn ht ha hp]
      rfl
  | nominal sc pt s q k rest vs d ts cs args hn hv ht _ ih =>
    cases depth with
    | zero => omega
    | succ n =>
      have partition := Selection.partition_items hv
      simp only [List.append_nil] at partition
      have child := ih ok n (by rw [partition]; simp at enough; omega)
      rw [items_single]
      simp only [decode, named, hn, typed, ht, atomOf, hv, Head.run]
      exact child.node (.nominal d)
  | formal sc pt s q a rest qualifier j hq hj =>
    cases depth with
    | zero => omega
    | succ n =>
      left
      by_cases ha : a = 0
      · subst a
        simp [takeItems] at hq
        obtain ⟨rfl, rfl⟩ := hq
        simp [items_single, decode, callable, hj, Head.run]
      · simp [items_single, decode, callable, ha, hq, hj, Head.run]
  | function sc pt s q k rest vs target r args ht hr valid hv _ ih =>
    cases depth with
    | zero => omega
    | succ n =>
      have partition := Selection.partition_items hv
      simp only [List.append_nil] at partition
      have child := ih ok n (by rw [partition]; simp at enough; omega)
      rw [items_single]
      cases target <;> simp only [FnArgTarget.ordinaryRef] at hr
      all_goals try contradiction
      all_goals
        cases hr
        simpa only [decode, callable, beq_self_eq_true, ↓reduceIte, ht, valid, hv,
          FnArgTarget.ordinaryRef, Head.run] using child.node (.function _)
  | boundMember sc pt s q r b j src args selected ht hs _ hp kind ih =>
    cases depth with
    | zero => omega
    | succ n =>
      have hb := ih ok (n + 1) (by simpa using enough)
      have hg := (fnArgTarget_member_prefix ht).2
      simp only [items_single, decode, named, hg, and_self, ↓reduceIte, hs, Head.run] at hb
      simp only [items_single, decode, callable, beq_self_eq_true, ↓reduceIte, ht, and_self, hs, Head.run]
      cases get : t.get (key src) <;> simp only [get] at hb ⊢
      · obtain ⟨k, eq, fresh⟩ := hb.resolve_left (by intro eq; cases eq)
        exact .inr ⟨k, eq, fresh⟩
      · rcases hb with eq | ⟨_, ne, _⟩
        · cases eq; exact .inl (by simp [hp, kind])
        · cases ne
  | binding sc pt s q r b src target vs dst as es hg hs ha ht hx hk hm he app entries =>
    cases depth with
    | zero => omega
    | succ n =>
      simp only [items_single, decode, named, hg, and_self, ↓reduceIte, hs, Head.run]
      obtain ⟨hd, eq, _⟩ := source_key hs
      cases get : t.get (key src) with
      | some zs =>
        have hb := ok _ _ get
        rw [eq] at hb
        have same := expands_functional (binding_expands hg hs hb)
          (.binding _ _ _ _ _ _ _ _ _ _ _ _ hg hs ha ht hx hk hm he)
        exact .inl (congrArg Answer.ok same)
      | none =>
        have inner := ok.inside (key src)
        rw [eq] at inner
        subst b
        exact .inr ⟨_, rfl, pending ha ht (app inner _ (Nat.lt_succ_self _)) hk hm
          (entries inner _ (Nat.lt_succ_self _)) eq get⟩
  | group sc pt s q k rest vs r d gi g hg hv hi =>
    cases depth with
    | zero => omega
    | succ n =>
      left
      simp [items_single, decode, named, hg, hv, hi, Head.run]

private theorem complete (ex : Expands sc pt s ws xs) (ok : Sound sc t)
    (stable : advance sc t (readList t sc pt s ws) = none) :
    readList t sc pt s ws = .ok xs := by
  have result : Gives sc t (readList t sc pt s ws) xs :=
    complete_items ex ok _ (Nat.lt_succ_self _)
  rcases result with result | ⟨j, need, fresh⟩
  · exact result
  · rw [need] at stable
    cases hd : discover t j with
    | some u => simp [advance, hd] at stable
    | none =>
      have stuck : t.known.findSome? (attempt sc t) = none := by simpa [advance, hd] using stable
      exact (fresh (List.findSome?_eq_none_iff.mp stuck) (new_key hd)).elim

theorem reads : ReadsArguments read := by
  constructor
  · intro sc pt s ws xs h
    obtain ⟨eq, ok, _⟩ := run_stable sc pt s ws
    have hv := read_valid ok pt s ws
    change (run sc pt s ws).1 = readList (run sc pt s ws).2 sc pt s ws at eq
    rw [← eq] at hv
    unfold read at h
    cases he : (run sc pt s ws).1 <;> rw [he] at h hv <;> try contradiction
    cases h
    exact hv
  · intro sc pt s ws xs ex
    obtain ⟨eq, ok, stable⟩ := run_stable sc pt s ws
    rw [eq] at stable
    have result : (run sc pt s ws).1 = .ok xs := eq.trans (complete ex ok stable)
    exact ⟨xs, by simp [read, result]⟩

theorem absent : read sc pt s ws = none ↔ ¬ ∃ zs, Expands sc pt s ws zs := by
  simp only [← reads.exactly]
  cases read sc pt s ws <;> simp

end Kernel.L3.FullArguments

namespace Kernel

theorem fullArgumentsRead : FullArgumentsRead := ⟨L3.FullArguments.read, L3.FullArguments.reads⟩

end Kernel


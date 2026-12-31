module

public import Whitefoot.TypeProof.FullArguments

/-! # The memo for expansion through binding entries

The newest record for a key either marks a binding on the current path
or gives its complete result. A reading of an expansion along the path
enters no binding already on it (`Avoids`).
-/

@[expose] public section


namespace Kernel.L3.ExpansionMemo

open Modules (DeclRef DeclView Site TyW)

/-- All three observations the checker makes of an expansion. -/
structure Projects (as : List XArg) (xs : List Argument) : Prop where
  types : XArg.types as = typeParts xs
  consts : XArg.consts as = constants xs
  kinds : as.map XArg.kind = xs.map (fun a => a.kind.text)

def Resolved (as : List XArg) : Prop :=
  ∀ a ∈ as, ∀ q ws, a ≠ .raw q ws

/-- The checker's result for an expansion, with each function argument's own
list related in the same way. `O` holds what is known of the argument at an
entry a binding marked: the marked entry stands for exactly that argument. -/
inductive Done (O : EntryId → Argument → Prop) : List XArg → List Argument → Prop where
  | nil : Done O [] []
  | consTy {t a as xs} : typePart a = some t → Done O as xs → Done O (.ty t :: as) (a :: xs)
  | consConst {c as xs} : Done O as xs → Done O (.c c :: as) (.constant c :: xs)
  | consFormal {j as xs} : Done O as xs → Done O (.formal j :: as) (.fnParam j :: xs)
  | consEntry {r origin bs ys as xs} : (∀ k, origin = some k → O k (.function r ys)) →
      Done O bs ys → Done O as xs → Done O (.entry r bs origin :: as) (.function r ys :: xs)

variable {O : EntryId → Argument → Prop} {sc src : NameScope} {stack : List BindingKey} {m : BindingMemo}
  {r : DeclRef} {b : DeclView} {k : BindingKey} {d : Nat}
  {ws : List TyW} {xs ys : List Argument} {as bs : List XArg}

private theorem types_append (xs ys : List Argument) :
    typeParts (xs ++ ys) = typeParts xs ++ typeParts ys := by
  induction xs <;> simp [typeParts, *, List.append_assoc]

theorem Projects.append (a : Projects as xs) (b : Projects bs ys) :
    Projects (as ++ bs) (xs ++ ys) := by
  obtain ⟨ta, ca, ka⟩ := a
  obtain ⟨tb, cb, kb⟩ := b
  constructor
  · unfold XArg.types at *
    rw [List.filterMap_append, ta, tb, types_append]
  · unfold XArg.consts constants at *
    rw [List.filterMap_append, List.filterMap_append, ca, cb]
  · rw [List.map_append, List.map_append, ka, kb]

theorem Projects.cons {x : XArg} {a : Argument} (one : Projects [x] [a]) (h : Projects as xs) :
    Projects (x :: as) (a :: xs) := one.append h

theorem Done.toProjects (h : Done O as xs) : Projects as xs := by
  induction h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | @consTy t a as xs part _ ih =>
    refine Projects.cons ?_ ih
    cases a <;> simp [typePart] at part <;> subst t <;> exact ⟨rfl, rfl, rfl⟩
  | consConst _ ih | consFormal _ ih | consEntry _ _ _ _ ih => exact Projects.cons ⟨rfl, rfl, rfl⟩ ih

theorem Done.resolved (h : Done O as xs) : Resolved as := by
  induction h with
  | nil => exact fun _ h => nomatch h
  | consTy _ _ ih | consConst _ ih | consFormal _ ih | consEntry _ _ _ _ ih =>
    intro x mem q ws
    rcases List.mem_cons.mp mem with rfl | rest
    · intro eq; cases eq
    · exact ih x rest q ws

theorem Done.append (a : Done O as xs) (b : Done O bs ys) : Done O (as ++ bs) (xs ++ ys) := by
  induction a with
  | nil => exact b
  | consTy part _ ih => exact .consTy part ih
  | consConst _ ih => exact .consConst ih
  | consFormal _ ih => exact .consFormal ih
  | consEntry origin inner _ _ ih => exact .consEntry origin inner ih

/-- The result at a position stands for the argument at that position. -/
theorem Done.get {i : Nat} {a : Argument} (h : Done O as xs) (hit : xs[i]? = some a) :
    ∃ x, as[i]? = some x ∧ Done O [x] [a] := by
  induction h generalizing i with
  | nil => simp at hit
  | consTy part _ ih =>
    cases i with
    | zero => cases Option.some.inj hit; exact ⟨_, rfl, .consTy part .nil⟩
    | succ i => exact ih hit
  | consConst _ ih =>
    cases i with
    | zero => cases Option.some.inj hit; exact ⟨_, rfl, .consConst .nil⟩
    | succ i => exact ih hit
  | consFormal _ ih =>
    cases i with
    | zero => cases Option.some.inj hit; exact ⟨_, rfl, .consFormal .nil⟩
    | succ i => exact ih hit
  | consEntry origin inner _ _ ih =>
    cases i with
    | zero => cases Option.some.inj hit; exact ⟨_, rfl, .consEntry origin inner .nil⟩
    | succ i => exact ih hit

/-- Identifying the two lists a binding supplies does not need any
assumption about the surrounding inventory. -/
def Body (sc : NameScope) (k : BindingKey) (xs : List Argument) : Prop :=
  ∃ src target items args es, scopeOf sc k.ref k.decl = some src ∧
    k.decl.bindsTo = some (target, items) ∧
    Expands src none (k.decl.sitesAt 0 0 k.decl.site).argument items args ∧
    Expands src none k.decl.site (k.decl.entries.map entryItem) es ∧ xs = args ++ es

theorem Body.unique (h : Body sc k xs) (g : Body sc k ys) : xs = ys := by
  obtain ⟨src, q, items, args, es, loc, target, a, e, rfl⟩ := h
  obtain ⟨src', q', items', args', es', loc', target', a', e', rfl⟩ := g
  rw [loc] at loc'
  cases loc'
  rw [target] at target'
  cases target'
  rw [expands_functional a a', expands_functional e e']

/-- Depth counts declarations, independently of the nesting of raw
function arguments in their token lists. -/
structure Path (sc : NameScope) (stack : List BindingKey) (d : Nat) : Prop where
  unique : stack.Nodup
  covered : stack ⊆ FullArguments.bindingKeys sc.p
  bound : stack.length + d = FullArguments.bound sc.p + 1

theorem Path.start (sc : NameScope) : Path sc [] (FullArguments.bound sc.p + 1) :=
  ⟨by simp, by simp, by simp⟩

theorem Path.positive (h : Path sc stack d) : 0 < d := by
  have count := h.unique.length_le_of_subset h.covered
  rw [FullArguments.bindingKeys_length] at count
  have := h.bound
  omega

theorem Path.enter (h : Path sc stack (d + 1)) (loc : scopeOf sc r b = some src)
    (fresh : BindingKey.mk r b ∉ stack) : Path src (⟨r, b⟩ :: stack) d := by
  have eq : src.p = sc.p := by
    obtain ⟨⟨m, f⟩, _, rfl⟩ := Option.map_eq_some_iff.mp loc
    rfl
  refine ⟨List.nodup_cons.mpr ⟨fresh, h.unique⟩, ?_, ?_⟩
  · rw [eq]
    intro key mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact FullArguments.bindingKeys_mem loc
    · exact h.covered old
  · rw [eq, List.length_cons]
    have := h.bound
    omega

/-! ## Bindings entered on the path -/

/-- An expansion read with the bindings `S` already entered, as the memo
reads it: each binding it enters lies outside `S`, and its entries are read
with it added. A derivation that enters a binding inside the same binding's
entries also holds one that does not (`Avoids.extend`), so every expansion
has such a reading (`Expands.avoids`). -/
inductive Avoids : List BindingKey → NameScope → Point → Site → List TyW → List Argument → Prop where
  | nil (S sc pt site) : Avoids S sc pt site [] []
  | append (S sc pt site x xs ys zs) :
      Avoids S sc pt site [x] ys → Avoids S sc pt site xs zs →
      Avoids S sc pt site (x :: xs) (ys ++ zs)
  | const (S sc pt site c a) : elabConst sc pt site c = .ok a →
      Avoids S sc pt site [[.const c]] [.constant a]
  | atom (S sc pt site w t a) :
      (∀ q n rest, w = Modules.WTok.name q n :: rest → groupTarget sc pt site q = none) →
      shapeTy sc pt site w = .ok t →
      (∀ d ts cs fas, t ≠ .named d ts cs fas) → typePart a = some t →
      Avoids S sc pt site [w] [a]
  | nominal (S sc pt site q n) (rest : TyW) (items d ts cs fas args) :
      groupTarget sc pt site q = none →
      takeItems (rest.length + 1) n rest = some (items, []) →
      shapeTy sc pt site (.name q n :: rest) = .ok (.named d ts cs fas) →
      Expands sc pt site items args →
      Avoids S sc pt site [.name q n :: rest] [.nominal d args]
  | formal (S) (sc : NameScope) (pt site) (q : Modules.Path) (a : Nat) (rest : TyW) (qualifier) (j : Nat) :
      takeItems (rest.length + 1) a rest = some (qualifier, []) →
      fnArgTarget sc q pt site qualifier = .ok (.formal j) →
      Avoids S sc pt site [.fnArg q 0 a :: rest] [.fnParam j]
  | function (S) (sc : NameScope) (pt site) (q : Modules.Path) (n : Nat) (rest : TyW) (items target r args) :
      fnArgTarget sc q pt site = .ok target →
      target.ordinaryRef = some r →
      (target.takesArguments sc || n == 0) = true →
      takeItems (rest.length + 1) n rest = some (items, []) →
      Avoids S sc pt site items args →
      Avoids S sc pt site [.fnArg q n :: rest] [.function r args]
  | boundMember (S sc pt site q r b j src args selected) :
      fnArgTarget sc q pt site = .ok (.member r b j) →
      scopeOf sc r b = some src →
      Avoids S sc pt site [[.name { q with comps := q.comps.dropLast } 0]] args →
      bindingMemberArg b j args = some selected →
      selected.kind = .fn →
      Avoids S sc pt site [[.fnArg q 0]] [selected]
  | binding (S sc pt site q r b bsc target items dst args entries) :
      groupTarget sc pt site q = some (.binding r b) →
      BindingKey.mk r b ∉ S →
      scopeOf sc r b = some bsc → b.bindsTo = some (target, items) →
      BindingTarget bsc target dst →
      Expands bsc none (b.sitesAt 0 0 b.site).argument items args →
      args.map (some ·.kind) = interfacePositions dst.d →
      b.entries.map (·.member) = dst.d.members.map (·.name) →
      Avoids (⟨r, b⟩ :: S) bsc none b.site (b.entries.map entryItem) entries →
      Avoids S sc pt site [[.name q 0]] (args ++ entries)
  | group (S sc pt site q n) (rest : TyW) (items r d gi g) :
      groupTarget sc pt site q = some (.iface r d) →
      takeItems (rest.length + 1) n rest = some (items, []) →
      introductionOf sc r items = some (gi, g) →
      Avoids S sc pt site [.name q n :: rest] (forwards sc gi g)

variable {S T : List BindingKey} {pt : Point} {site : Site} {a : NameScope}

theorem Avoids.expands (h : Avoids T sc pt site ws xs) : Expands sc pt site ws xs := by
  induction h with
  | nil => exact .nil _ _ _
  | append => apply Expands.append <;> assumption
  | const => apply Expands.const <;> assumption
  | atom => apply Expands.atom <;> assumption
  | nominal => apply Expands.nominal <;> assumption
  | formal => apply Expands.formal <;> assumption
  | function => apply Expands.function <;> assumption
  | boundMember => apply Expands.boundMember <;> assumption
  | binding => apply Expands.binding <;> assumption
  | group => apply Expands.group <;> assumption

theorem Avoids.nil_out (h : Avoids T sc pt site [] xs) : xs = [] := by
  cases h
  rfl

private theorem cons_subset {a : BindingKey} {S : List BindingKey} (h : T ⊆ S) : a :: T ⊆ a :: S := by
  intro k mem
  rcases List.mem_cons.mp mem with rfl | old
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (h old)

/-- Fewer bindings on the path leave more to enter. -/
theorem Avoids.mono (h : Avoids S sc pt site ws xs) : ∀ {T}, T ⊆ S → Avoids T sc pt site ws xs := by
  induction h with
  | nil => intro T _; exact .nil _ _ _ _
  | append _ _ _ _ _ _ _ _ _ _ left right =>
    intro T sub
    exact .append _ _ _ _ _ _ _ _ (left sub) (right sub)
  | const => intro T _; apply Avoids.const <;> assumption
  | atom => intro T _; apply Avoids.atom <;> assumption
  | nominal => intro T _; apply Avoids.nominal <;> assumption
  | formal => intro T _; apply Avoids.formal <;> assumption
  | group => intro T _; apply Avoids.group <;> assumption
  | function _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    intro T sub
    have inner := ih sub
    apply Avoids.function <;> assumption
  | boundMember _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    intro T sub
    have inner := ih sub
    apply Avoids.boundMember <;> assumption
  | binding _ _ _ _ _ r b _ _ _ _ _ _ _ fresh _ _ _ _ _ _ _ ih =>
    intro T sub
    have inner := ih (cons_subset sub)
    have out : BindingKey.mk r b ∉ T := fun mem => fresh (sub mem)
    apply Avoids.binding <;> assumption

/-- Scopes that agree on the program read the same declaring scopes. -/
def Same (a b : NameScope) : Prop := a.pr = b.pr ∧ a.l3 = b.l3 ∧ a.p = b.p

theorem Same.scope {a c : NameScope} (h : Same a c) (r : DeclRef) (d : DeclView) :
    Kernel.scopeOf a r d = Kernel.scopeOf c r d := by
  obtain ⟨pr, l3, p⟩ := h
  simp only [Kernel.scopeOf, pr, l3, p]

theorem Same.declaring (h : Same a sc) (loc : scopeOf sc r b = some src) : Same a src := by
  obtain ⟨⟨u, f⟩, _, rfl⟩ := Option.map_eq_some_iff.mp loc
  exact h

/-- A binding's entries read with that binding added to `T`. -/
def Entered (sc : NameScope) (T : List BindingKey) (k : BindingKey) : Prop :=
  ∃ src target items dst args es, scopeOf sc k.ref k.decl = some src ∧
    k.decl.bindsTo = some (target, items) ∧ BindingTarget src target dst ∧
    Expands src none (k.decl.sitesAt 0 0 k.decl.site).argument items args ∧
    args.map (some ·.kind) = interfacePositions dst.d ∧
    k.decl.entries.map (·.member) = dst.d.members.map (·.name) ∧
    Avoids (k :: T) src none k.decl.site (k.decl.entries.map entryItem) es

private theorem swap_subset {a c : BindingKey} {S : List BindingKey} : a :: c :: S ⊆ c :: a :: S := by
  intro x mem
  simp only [List.mem_cons] at mem ⊢
  rcases mem with h | h | h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr h)

/-- Either a reading also avoids `k`, or it enters `k` and holds a
reading of `k`'s entries that avoids `k` again. -/
theorem Avoids.extend (h : Avoids S sc pt site ws xs) :
    ∀ {k : BindingKey} {a : NameScope}, k ∉ S → Same a sc →
      Avoids (k :: S) sc pt site ws xs ∨ Entered a S k := by
  induction h with
  | nil => intro k a _ _; exact .inl (.nil _ _ _ _)
  | append _ _ _ _ _ _ _ _ _ _ left right =>
    intro k a out same
    rcases left out same with l | e
    · rcases right out same with r | e
      · exact .inl (.append _ _ _ _ _ _ _ _ l r)
      · exact .inr e
    · exact .inr e
  | const => intro k a _ _; left; apply Avoids.const <;> assumption
  | atom => intro k a _ _; left; apply Avoids.atom <;> assumption
  | nominal => intro k a _ _; left; apply Avoids.nominal <;> assumption
  | formal => intro k a _ _; left; apply Avoids.formal <;> assumption
  | group => intro k a _ _; left; apply Avoids.group <;> assumption
  | function _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    intro k a out same
    rcases ih out same with inner | e
    · left; apply Avoids.function <;> assumption
    · exact .inr e
  | boundMember _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    intro k a out same
    rcases ih out same with inner | e
    · left; apply Avoids.boundMember <;> assumption
    · exact .inr e
  | binding S sc pt site q r b bsc target items dst args es group fresh loc written dest app kinds members
      ent ih =>
    intro k a out same
    by_cases eq : k = ⟨r, b⟩
    · subst eq
      exact .inr ⟨bsc, target, items, dst, args, es, (same.scope r b).trans loc, written, dest, app,
        kinds, members, ent⟩
    · have out' : k ∉ BindingKey.mk r b :: S := fun mem => (List.mem_cons.mp mem).elim eq out
      rcases ih out' (same.declaring loc) with inner | ⟨src, t, is, d, as, fs, l1, l2, l3, l4, l5, l6, l7⟩
      · have fresh' : BindingKey.mk r b ∉ k :: S :=
          fun mem => (List.mem_cons.mp mem).elim (fun e => eq e.symm) fresh
        exact .inl (.binding _ _ _ _ _ _ _ _ _ _ _ _ _ group fresh' loc written dest app kinds members
          (inner.mono swap_subset))
      · exact .inr ⟨src, t, is, d, as, fs, l1, l2, l3, l4, l5, l6,
          l7.mono (cons_subset (by intro x mem; exact List.mem_cons_of_mem _ mem))⟩

/-- A finite derivation never needs a binding inside its own entries. -/
theorem Expands.avoids (h : Expands sc pt site ws xs) : Avoids [] sc pt site ws xs := by
  induction h with
  | nil => exact .nil _ _ _ _
  | append => apply Avoids.append <;> assumption
  | const => apply Avoids.const <;> assumption
  | atom => apply Avoids.atom <;> assumption
  | nominal => apply Avoids.nominal <;> assumption
  | formal => apply Avoids.formal <;> assumption
  | function => apply Avoids.function <;> assumption
  | boundMember => apply Avoids.boundMember <;> assumption
  | group => apply Avoids.group <;> assumption
  | binding sc pt site q r b bsc target items dst args es group loc written dest app kinds members ent _ ih =>
    have same : Same sc bsc := by
      obtain ⟨⟨u, f⟩, _, rfl⟩ := Option.map_eq_some_iff.mp loc
      exact ⟨rfl, rfl, rfl⟩
    rcases ih.extend (k := ⟨r, b⟩) (by simp) same with inner | ⟨src, t, is, d, as, fs, l1, l2, l3, l4, l5, l6, l7⟩
    · exact .binding _ _ _ _ _ _ _ _ _ _ _ _ _ group (by simp) loc written dest app kinds members inner
    · change scopeOf sc r b = some src at l1
      rw [loc] at l1
      cases l1
      change b.bindsTo = some (t, is) at l2
      rw [written] at l2
      simp only [Option.some.injEq, Prod.mk.injEq] at l2
      obtain ⟨rfl, rfl⟩ := l2
      obtain rfl := expands_functional app l4
      obtain rfl := expands_functional ent l7.expands
      exact .binding _ _ _ _ _ _ _ _ _ _ _ _ _ group (by simp) loc written l3 app l5 l6 l7

/-! ## The newest record for each key -/

structure Good (O : EntryId → Argument → Prop) (sc : NameScope) (stack : List BindingKey) (m : BindingMemo) : Prop where
  busy : ∀ k, m.lookup k = some none ↔ k ∈ stack
  known : ∀ k as, m.lookup k = some (some as) → ∀ xs, Body sc k xs → Done O as xs

theorem Good.empty (sc : NameScope) : Good O sc [] [] := by
  constructor
  · intro k; simp
  · intro k as h; cases h

theorem Good.enter (h : Good O sc stack m) (loc : scopeOf sc r b = some src) :
    Good O src (⟨r, b⟩ :: stack) ((⟨r, b⟩, none) :: m) := by
  obtain ⟨⟨u, f⟩, _, rfl⟩ := Option.map_eq_some_iff.mp loc
  constructor
  · intro j
    by_cases eq : j = BindingKey.mk r b
    · subst j; simp
    · have miss : (j == BindingKey.mk r b) = false := by simp [eq]
      simp [List.lookup_cons, miss, eq, h.busy]
  · intro j as hit zs visit
    by_cases eq : j = BindingKey.mk r b
    · subst j; simp at hit
    · have miss : (j == BindingKey.mk r b) = false := by simp [eq]
      rw [List.lookup_cons, miss] at hit
      exact h.known _ _ hit _ visit

theorem Good.leave (h : Good O src (⟨r, b⟩ :: stack) m) (loc : scopeOf sc r b = some src)
    (fresh : BindingKey.mk r b ∉ stack) (body : Body sc ⟨r, b⟩ xs) (done : Done O as xs) :
    Good O sc stack ((⟨r, b⟩, some as) :: m) := by
  obtain ⟨⟨u, f⟩, _, rfl⟩ := Option.map_eq_some_iff.mp loc
  constructor
  · intro j
    by_cases eq : j = BindingKey.mk r b
    · subst j; simp [fresh]
    · have miss : (j == BindingKey.mk r b) = false := by simp [eq]
      simp [List.lookup_cons, miss, eq, h.busy]
  · intro j bs hit zs visit
    by_cases eq : j = BindingKey.mk r b
    · subst j
      simp at hit
      subst bs
      rw [← body.unique visit]
      exact done
    · have miss : (j == BindingKey.mk r b) = false := by simp [eq]
      rw [List.lookup_cons, miss] at hit
      exact h.known _ _ hit _ visit

/-! ## What the reader knows of the names it reads -/

/-- `H` holds of a scope and the items read in it, and passes to every list
an expansion reads: the rest of a list, a function's own arguments, the
binding before a member, and a binding's entries. Entering a binding
establishes `O` for each argument its entries supply. -/
structure Marks (O : EntryId → Argument → Prop) (H : NameScope → List TyW → Prop) : Prop where
  split : ∀ {sc w ws}, H sc (w :: ws) → H sc [w] ∧ H sc ws
  nested : ∀ {sc} {q : Modules.Path} {n : Nat} {rest : TyW} {items},
    takeItems (rest.length + 1) n rest = some (items, []) → H sc [.fnArg q n :: rest] → H sc items
  member : ∀ {sc} {q : Modules.Path}, 2 ≤ q.comps.length → H sc [[.fnArg q 0]] →
    H sc [[.name { q with comps := q.comps.dropLast } 0]]
  enter : ∀ {sc src pt s q r b es}, groupTarget sc pt s q = some (.binding r b) →
    scopeOf sc r b = some src → H sc [[.name q 0]] →
    Expands src none b.site (b.entries.map entryItem) es →
    H src (b.entries.map entryItem) ∧ ∀ (j : Nat) a, es[j]? = some a → O (r, j) a

/-- A reader that keeps nothing. -/
theorem Marks.none : Marks (fun _ _ => True) (fun _ _ => True) :=
  ⟨fun _ => ⟨trivial, trivial⟩, fun _ _ => trivial, fun _ _ => trivial,
    fun _ _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩⟩

end Kernel.L3.ExpansionMemo

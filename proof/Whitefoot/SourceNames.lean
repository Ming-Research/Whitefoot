module

public import Whitefoot.CopyNames
public import Whitefoot.StatementNodes

/-!
# The names a source's statements bind

A row of a source names its bindings from the tokens of its function's body
and from its parameters' names. Where none of those starts as the machine's
copies or the construct table's temporaries do, or is the name of an opened
state (`OpenName`, `FnNames`), neither does a
binding in scope at a point, one a statement binds, or one that holds an
operand of a statement that moves a part (`posInfo_plain`, `partMove_plain`).
The bindings an edge leaves can be temporaries, and are no copies
(`leaving_plain`).
-/

@[expose] public section


namespace Kernel

/-- Each token of a tree has a text of `Q`. -/
def Tree.Every (Q : String → Prop) (n : Tree) : Prop := ∀ t ∈ n.tokens, Q t.text

/-- No token of a tree is a name of the machine's copies, of a temporary or of an
opened state. -/
abbrev Tree.Clean (n : Tree) : Prop := n.Every OpenName

/-- The names of a function's parameters and the tokens of its body are of
`Q`. -/
structure FnNamesOf (Q : String → Prop) (f : SourceFn) : Prop where
  params : ∀ p ∈ f.params, Q p
  body : ∀ s ∈ f.body, s.Every Q

/-- The names of a function's parameters and the tokens of its body are no
names of the machine's copies, of temporaries or of opened states. -/
abbrev FnNames (f : SourceFn) : Prop := FnNamesOf OpenName f

/-- Each binding a scope gives has a name of `Q`. -/
def ScopeOf (Q : String → Prop) (scope : List (String × String)) : Prop := ∀ e ∈ scope, Q e.2

/-- Each binding a scope gives has an open name. -/
abbrev ScopePlain (scope : List (String × String)) : Prop := ScopeOf OpenName scope

def NamesOf (Q : String → Prop) (names : List String) : Prop := ∀ x ∈ names, Q x

abbrev NamesPlain (names : List String) : Prop := NamesOf PlainName names

/-- The binding a name of `Q` stands for at a position has a name of `Q`. -/
class BinderClosed (Q : String → Prop) : Prop where
  binder : ∀ {x : String}, Q x → ∀ pos : SPos, Q (binderName x pos)

instance : BinderClosed PlainName := ⟨binder_plain⟩

instance : BinderClosed OpenName := ⟨binder_open⟩

/-- Open names are no copies'. -/
theorem NamesOf.plain {names : List String} (h : NamesOf OpenName names) : NamesPlain names :=
  fun x hx => (h x hx).plain

namespace SourceNames

open StatementNodes

theorem lookup_mem {B : Type} {x : String} {r : B} :
    ∀ {l : List (String × B)}, List.lookup x l = some r → ∃ e ∈ l, e.2 = r
  | [], h => by simp [List.lookup] at h
  | (a, b) :: l, h => by
    simp only [List.lookup] at h
    split at h
    · cases h
      exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨e, he, eq⟩ := lookup_mem h
      exact ⟨e, List.mem_cons_of_mem _ he, eq⟩

/-! ## Trees -/

variable {Q : String → Prop}

private theorem mem_tokens {t : Tok} : ∀ {ns : List Tree}, t ∈ Tree.tokensList ns ↔ ∃ n ∈ ns, t ∈ n.tokens
  | [] => by simp [Tree.tokensList]
  | n :: ns => by
    rw [show Tree.tokensList (n :: ns) = n.tokens ++ Tree.tokensList ns from rfl, List.mem_append, mem_tokens]
    simp

theorem kid {n k : Tree} (h : n.Every Q) (hk : k ∈ n.kids) : k.Every Q := by
  cases n with
  | leaf t => cases hk
  | node p ks =>
    intro t ht
    refine h t ?_
    show t ∈ Tree.tokensList ks
    exact mem_tokens.mpr ⟨k, hk, ht⟩

theorem node {p : String} {ks : List Tree} (h : ∀ k ∈ ks, k.Every Q) : (Tree.node p ks).Every Q := by
  intro t ht
  have ht : t ∈ Tree.tokensList ks := ht
  obtain ⟨k, hk, hkt⟩ := mem_tokens.mp ht
  exact h k hk t hkt

theorem single {p : String} {k : Tree} (h : k.Every Q) : (Tree.node p [k]).Every Q :=
  node fun x hx => by
    obtain rfl := List.mem_singleton.mp hx
    exact h

theorem leaf {t : Tok} (h : (Tree.leaf t).Every Q) : Q t.text :=
  h t (by show t ∈ [t]; exact List.mem_singleton.mpr rfl)

theorem of_leaf {t : Tok} (h : Q t.text) : (Tree.leaf t).Every Q := by
  intro u hu
  have hu : u ∈ [t] := hu
  obtain rfl := List.mem_singleton.mp hu
  exact h

theorem found {n k : Tree} {q : Tree → Bool} (h : n.Every Q) (e : n.kids.find? q = some k) : k.Every Q :=
  kid h (List.mem_of_find?_eq_some e)

theorem first {n k : Tree} {r : List Tree} (h : n.Every Q) (e : n.kids = k :: r) : k.Every Q :=
  kid h (by rw [e]; exact List.mem_cons_self)

private theorem second {n k k' : Tree} {r : List Tree} (h : n.Every Q) (e : n.kids = k :: k' :: r) : k'.Every Q :=
  kid h (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self)

private theorem foundIn {ks : List Tree} {k : Tree} {q : Tree → Bool} (h : ∀ k ∈ ks, k.Every Q)
    (e : ks.find? q = some k) : k.Every Q := h k (List.mem_of_find?_eq_some e)

private theorem orElse {o : Option Tree} {k : Tree} (hk : k.Every Q) (ho : ∀ y, o = some y → y.Every Q) :
    (o.getD k).Every Q := by
  cases o with
  | none => exact hk
  | some y => exact ho y rfl

theorem filtered {n k : Tree} {q : Tree → Bool} {r : List Tree} (h : n.Every Q) (e : n.kids.filter q = k :: r) :
    k.Every Q :=
  kid h (List.mem_filter.mp (show k ∈ n.kids.filter q by rw [e]; exact List.mem_cons_self)).1

private theorem firstLeaf {ks : List Tree} {t : Tok} (e : firstLeaf? ks = some t) : Tree.leaf t ∈ ks := by
  unfold firstLeaf? at e
  split at e
  · cases e
    exact List.mem_cons_self
  · cases e

theorem down : Down (Tree.Every Q) := fun _ _ h mem => kid h mem

theorem stmt {n : Tree} (h : n.Every Q) : n.stmt.Every Q := down_stmt down h

theorem value {s v : Tree} (h : s.Every Q) (e : valueForm? s = some v) : v.Every Q := down_value down h e

theorem stmtAt {pos : SPos} {ss : List Tree} {s : Tree} (h : ∀ x ∈ ss, x.Every Q) (e : Kernel.stmtAt ss pos = some s) :
    s.Every Q := down_stmtAt down h e

/-! ## The names a statement binds -/

theorem bindsAfter {s : Tree} (h : s.Every Q) : NamesOf Q (Kernel.bindsAfter s) := by
  intro x hx
  unfold Kernel.bindsAfter at hx
  dsimp only at hx
  have c := stmt h
  split at hx
  · cases hx
  · split at hx
    · obtain ⟨k, hk, e⟩ := List.mem_filterMap.mp hx
      have kc := kid c (List.mem_of_mem_drop ((List.takeWhile_sublist _).subset hk))
      split at e
      · split at e
        · cases e
          exact leaf kc
        · cases e
      · cases e
    · split at hx
      · rename_i fl at_
        obtain ⟨fb, hfb, e⟩ := List.mem_filterMap.mp hx
        try dsimp only at e
        have fc := kid (found c at_) (List.mem_filter.mp hfb).1
        split at e
        · rename_i eq
          cases e
          exact leaf (kid fc (by rw [eq]; simp))
        · cases e
      · cases hx
    · split at hx
      · rename_i eq
        obtain rfl := List.mem_singleton.mp hx
        exact leaf (kid c (by rw [eq]; simp))
      · cases hx

theorem armBinders {arm : Tree} (h : arm.Every Q) : ∀ p ∈ Kernel.armBinders arm, Q p.2 := by
  intro p hp
  unfold Kernel.armBinders at hp
  split at hp
  · rename_i fl at_
    obtain ⟨fb, hfb, e⟩ := List.mem_filterMap.mp hp
    try dsimp only at e
    have fc := kid (found h at_) (List.mem_filter.mp hfb).1
    split at e
    · rename_i eq
      cases e
      exact leaf (kid fc (by rw [eq]; simp))
    · cases e
  · cases hp

theorem armsOf {s : Tree} (h : s.Every Q) : ∀ a ∈ Kernel.armsOf s, a.Every Q := by
  intro a ha
  unfold Kernel.armsOf at ha
  dsimp only at ha
  have ha := (List.mem_filter.mp ha).1
  cases e : valueForm? s.stmt with
  | none =>
    rw [e] at ha
    exact kid (stmt h) ha
  | some v =>
    rw [e] at ha
    exact kid (value (stmt h) e) ha

theorem atomicTargets {s : Tree} (h : s.Every Q) : ∀ p ∈ Kernel.atomicTargets s, Q p.1 := by
  intro p hp
  unfold Kernel.atomicTargets at hp
  dsimp only at hp
  obtain ⟨i, _, e⟩ := List.mem_filterMap.mp hp
  try dsimp only at e
  split at e
  · rename_i eq
    split at e
    · cases e
      exact leaf (kid (stmt h) (List.mem_of_mem_drop
        (show Tree.leaf _ ∈ s.stmt.kids.drop i by rw [eq]; exact List.mem_cons_self)))
    · cases e
  · cases e

theorem bindsIn {s : Tree} (h : s.Every Q) (k : Nat) : NamesOf Q (Kernel.bindsIn s k) := by
  intro x hx
  unfold Kernel.bindsIn at hx
  dsimp only at hx
  have c := stmt h
  split at hx
  · split at hx
    · rename_i b at_
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hx)
      exact leaf (kid (found c at_) (firstLeaf ht))
    · cases hx
  · split at hx
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact atomicTargets c p hp
    · cases e : (Kernel.armsOf s.stmt)[k]? with
      | none =>
        rw [e] at hx
        exact absurd hx (by simp)
      | some a =>
        rw [e] at hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact armBinders (armsOf c a (List.mem_of_getElem? e)) p hp

theorem binder {s : Tree} (h : s.Clean) (k : Nat) : OpenName ((Kernel.bindsIn s k).headD "") := by
  cases e : Kernel.bindsIn s k with
  | nil => exact openName_of (by decide +kernel)
  | cons x xs => exact bindsIn h k x (by rw [e]; exact List.mem_cons_self)

theorem boundIn [BinderClosed Q] {s : Tree} (h : s.Every Q) (k : Nat) (blk : SPos) : ScopeOf Q (Kernel.boundIn s k blk) := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  exact BinderClosed.binder (bindsIn h k x (List.mem_reverse.mp hx)) _

theorem scopeNames {scope : List (String × String)} (h : ScopeOf Q scope) : NamesOf Q (scope.map (·.2)) := by
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  exact h e he

theorem letName {s : Tree} (h : s.Clean) :
    OpenName (match s.kids with
      | _ :: .leaf t :: _ => t.text
      | _ => "") := by
  split
  · rename_i eq
    exact leaf (kid h (by rw [eq]; simp))
  · exact openName_of (by decide +kernel)

theorem spawned {s : Tree} {x : String} {ck : List Tree} (h : s.Clean) (e : spawnBinding? s = some (x, ck)) :
    OpenName x := by
  unfold spawnBinding? at e
  dsimp only at e
  split at e
  · cases e
  · split at e
    · rename_i kids
      split at e
      · obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp e
        cases eq
        exact leaf (kid (stmt h) (by rw [kids]; simp))
      · cases e
    · cases e

/-! ## Scopes -/

private theorem append {a b : List (String × String)} (ha : ScopeOf Q a) (hb : ScopeOf Q b) :
    ScopeOf Q (a ++ b) := fun e he => (List.mem_append.mp he).elim (ha e) (hb e)

private theorem appended {a b : List String} (ha : NamesOf Q a) (hb : NamesOf Q b) : NamesOf Q (a ++ b) :=
  fun e he => (List.mem_append.mp he).elim (ha e) (hb e)

private theorem lets [BinderClosed Q] : ∀ (ss : List Tree) (b : SPos) (j i : Nat) (env : List (String × String)),
    (∀ s ∈ ss, s.Every Q) → ScopeOf Q env → ScopeOf Q (letsBefore ss b j i env)
  | [], _, _, _, _, _, h => by
    simp only [letsBefore]
    exact h
  | s :: rest, b, j, i, env, clean, h => by
    simp only [letsBefore]
    split
    · refine lets rest b (j + 1) i _ (fun x hx => clean x (List.mem_cons_of_mem _ hx)) (append ?_ h)
      intro e he
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      exact BinderClosed.binder (bindsAfter (clean s List.mem_cons_self) x (List.mem_reverse.mp hx)) _
    · exact h

private theorem scopeIn [BinderClosed Q] {keeps : Tree → SPos → List (String × String)} (hk : ∀ s q, ScopeOf Q (keeps s q)) :
    ∀ (pos : SPos) (ss : List Tree) (b : SPos) (env : List (String × String)),
    (∀ s ∈ ss, s.Every Q) → ScopeOf Q env → ScopeOf Q (Kernel.scopeIn keeps ss b pos env)
  | [], _, _, _, _, h => by
    simp only [Kernel.scopeIn]
    exact h
  | [i], ss, b, env, clean, h => by
    simp only [Kernel.scopeIn]
    exact lets ss b 0 i env clean h
  | i :: k :: rest, ss, b, env, clean, h => by
    have before := lets ss b 0 i env clean h
    simp only [Kernel.scopeIn]
    split
    · rename_i s hs
      have c := clean s (List.mem_of_getElem? hs)
      split
      · rename_i inner hb
        exact scopeIn hk rest inner _ _ (down_blocks down c inner (List.mem_of_getElem? hb))
          (append (boundIn c k _) (append (hk _ _) before))
      · exact append (boundIn c k _) (append (hk _ _) before)
    · exact before

variable {f : SourceFn}

private theorem params (hf : FnNamesOf Q f) : ScopeOf Q (f.params.reverse.map fun p => (p, p)) := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  exact hf.params p (List.mem_reverse.mp hp)

theorem scopeAt [BinderClosed Q] (hf : FnNamesOf Q f) (pos : SPos) : ScopeOf Q (Kernel.scopeAt f pos) :=
  scopeIn (fun _ _ _ he => by cases he) pos f.body [] _ hf.body (params hf)

/-- The names a declaration's reading gives are texts of its tokens. -/
theorem readFn_names {d : Tree} (h : d.Every Q) : FnNamesOf Q (readFn d) := by
  refine ⟨fun x hx => ?_, fun s hs => ?_⟩
  · unfold readFn at hx
    dsimp only at hx
    obtain ⟨p, hp, e⟩ := List.mem_filterMap.mp hx
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp e
    split at hp
    · rename_i pl at_
      exact leaf (kid (kid (found h at_) (List.mem_filter.mp hp).1) (firstLeaf ht))
    · cases hp
  · unfold readFn at hs
    dsimp only at hs
    exact down_first down h (List.mem_filter.mp hs).1

/-- A binding the construct table makes for itself has a plain name. -/
theorem hidden (x : String) (pos : SPos) : PlainName (hiddenName x pos) :=
  binder_plain (plainName_append (w := "#") (by decide +kernel) (by decide +kernel) x) pos

/-- So has the binding that keeps the target a parameter was passed. -/
theorem entry (x : String) : PlainName (entryName x) := by
  show PlainName ("$in" ++ x)
  exact plainName_append (by decide +kernel) (by decide +kernel) x

private theorem captures (pos : SPos) : NamesOf OpenName (countedCaptures pos) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact binder_open (openName_of (by decide +kernel)) _
  · obtain rfl := List.mem_singleton.mp hx
    exact binder_open (openName_of (by decide +kernel)) _

private theorem roots (hf : FnNames f) (pos : SPos) : NamesOf OpenName (rootsBefore f pos) := by
  unfold rootsBefore
  refine scopeNames (scopeIn (fun s q e he => ?_) pos f.body [] _ hf.body (params hf))
  split at he
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact captures q x hx
  · cases he

private theorem ofPoint (hf : FnNames f) (pos : SPos) (phase : Nat) :
    NamesOf OpenName (scopeOfPoint f pos phase) := by
  unfold scopeOfPoint
  dsimp only
  refine appended ?_ (roots hf pos)
  split
  · rename_i s hs
    have c := stmtAt hf.body hs
    split
    · exact appended (scopeNames (boundIn c 0 _)) (captures pos)
    · split
      · exact scopeNames (boundIn c 0 _)
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact binder_open (bindsAfter c y (List.mem_reverse.mp hy)) _
  · intro x hx
    cases hx

private theorem site (hf : FnNames f) (pos : SPos) (x : String) : NamesOf OpenName (siteScope f pos x) := by
  unfold siteScope
  dsimp only
  split
  · intro y hy
    cases hy
  · split
    · exact roots hf _
    · exact ofPoint hf _ _

/-- What the rows at a position use names no copy. -/
structure InfoPlain (pi : PosInfo) : Prop where
  stmt : pi.stmt.Clean
  scope : ScopePlain pi.scope
  here : NamesOf OpenName pi.here
  header : NamesOf OpenName pi.header
  site : NamesOf OpenName pi.site

theorem posInfo_plain {f : SourceFn} {pos : SPos} {pi : PosInfo} (hf : FnNames f) (h : posInfo f pos = some pi) :
    InfoPlain pi := by
  unfold posInfo at h
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨SourceNames.stmt (stmtAt hf.body hs), scopeAt hf pos, ofPoint hf _ _, ofPoint hf _ _, ?_⟩
  dsimp only
  split
  · exact site hf _ _
  · intro x hx
    cases hx

theorem enclosingInit_plain {f : SourceFn} {pos q : SPos} {x : String} (hf : FnNames f)
    (h : enclosingInit f.body pos = some (q, x)) : OpenName x := by
  unfold enclosingInit at h
  obtain ⟨p, _, e⟩ := List.exists_of_findSome?_eq_some h
  try dsimp only at e
  split at e
  · rename_i s hs
    have c := SourceNames.stmt (stmtAt hf.body hs)
    split at e
    · rename_i kids
      cases e
      exact leaf (kid c (by rw [kids]; simp))
    · cases e
  · cases e

theorem pointScope_plain {f : SourceFn} (hf : FnNames f) (pos : SPos) (phase : Nat) :
    NamesOf OpenName (pointScopeBy posInfo f pos phase) := by
  unfold pointScopeBy
  dsimp only
  repeat' split
  all_goals first
    | exact appended (scopeNames (boundIn (posInfo_plain hf (by assumption)).stmt _ _))
        fun x hx => (posInfo_plain hf (by assumption)).here x (List.mem_of_mem_drop hx)
    | exact (posInfo_plain hf (by assumption)).here
    | exact (posInfo_plain hf (by assumption)).header
    | exact (posInfo_plain hf (by assumption)).site
    | exact ofPoint hf _ _

/-- Apart from names established by this edge, the leaving bindings
come from source scope, including the enclosing initializer of a give. -/
theorem leaving_source {f : SourceFn} (hf : FnNames f) {fromPos toPos : SPos} {fromPhase toPhase : Nat}
    {established : List String} :
    ∀ b ∈ leavingRootsBy posInfo f fromPos fromPhase toPos toPhase established,
      b ∈ established ∨ OpenName b := by
  intro b hb
  have here := pointScope_plain hf fromPos fromPhase
  unfold leavingRootsBy at hb
  dsimp only at hb
  have hb := (List.mem_filter.mp hb).1
  split at hb
  · exact .inl hb
  · rcases List.mem_append.mp hb with hb | hb
    · exact .inl hb
    · right
      repeat' split at hb
      all_goals first
        | exact here b hb
        | exact here b (List.mem_of_mem_drop hb)
        | (rcases List.mem_append.mp hb with hb | hb
           · exact here b ((List.takeWhile_sublist _).subset hb)
           · rcases List.mem_cons.mp hb with rfl | hb
             · exact binder_open (enclosingInit_plain hf (by assumption)) _
             · exact here b (List.mem_of_mem_drop hb))

/-- The bindings an edge leaves have plain names where those it establishes
do. -/
theorem leaving_plain {f : SourceFn} (hf : FnNames f) {fromPos toPos : SPos} {fromPhase toPhase : Nat}
    {established : List String} (est : NamesPlain established) :
    NamesPlain (leavingRootsBy posInfo f fromPos fromPhase toPos toPhase established) := by
  intro b hb
  exact (leaving_source hf b hb).elim (est b) OpenName.plain

/-! ## The arguments a call writes -/

variable {prm : RowParams} {src : Source}

/-- The functions of a source whose names are plain. -/
abbrev Fns (src : Source) : Prop := ∀ g ∈ src.fns, FnNames g

theorem fnOf (hs : Fns src) {name : String} {g : SourceFn} (h : src.fn? name = some g) : FnNames g :=
  hs g (List.mem_of_find?_eq_some h)

private theorem written {ck : List Tree} (h : ∀ k ∈ ck, k.Clean) :
    ∀ a ∈ callArgs ck, (∀ x, a.1 = some x → OpenName x) ∧ a.2.Clean := by
  intro a ha
  unfold callArgs at ha
  split at ha
  · have c := foundIn h (by assumption)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact ⟨fun _ e => (by simp at e), kid c (List.mem_filter.mp hx).1⟩
  · have c := foundIn h (by assumption)
    obtain ⟨x, hx, e⟩ := List.mem_filterMap.mp ha
    try dsimp only at e
    have xc := kid c (List.mem_filter.mp hx).1
    split at e
    · rename_i kids
      cases e
      refine ⟨fun y eq => ?_, kid xc (by rw [kids]; simp)⟩
      have eq := Option.some.inj eq
      subst eq
      exact leaf (kid xc (by rw [kids]; simp))
    · cases e
  · cases ha

private theorem named {ck : List Tree} (h : ∀ k ∈ ck, k.Clean) {g : SourceFn} (hg : FnNames g) :
    ∀ a ∈ ((callArgs ck).zip g.params).map (fun ((n, a), p) => ((n.getD p, a) : String × Tree)),
      OpenName a.1 := by
  intro a ha
  obtain ⟨⟨⟨n, t⟩, p⟩, mem, rfl⟩ := List.mem_map.mp ha
  obtain ⟨left, right⟩ := List.of_mem_zip mem
  cases n with
  | none => exact hg.params p right
  | some x => exact (written h _ left).1 x rfl

/-- The names a call gives its arguments are open. -/
theorem call_open (hs : Fns src) {e : Tree} {g : SourceFn} {as : List (String × Tree)}
    (eq : callOf prm src e = some (g, as)) (h : e.Clean) : ∀ a ∈ as, OpenName a.1 := by
  unfold callOf at eq
  split at eq
  · rename_i ck kids
    have c : ∀ k ∈ ck, k.Clean := fun k hk => kid (first h kids) hk
    split at eq
    · cases eq
    · split at eq
      · obtain ⟨g', hg, pair⟩ := Option.map_eq_some_iff.mp eq
        cases pair
        exact named c (fnOf hs hg)
      · cases eq
  · cases eq

theorem call (hs : Fns src) {e : Tree} {g : SourceFn} {as : List (String × Tree)}
    (eq : callOf prm src e = some (g, as)) (h : e.Clean) : ∀ a ∈ as, PlainName a.1 :=
  fun a ha => (call_open hs eq h a ha).plain

/-- So are those a starting call gives. -/
theorem spawn_open (hs : Fns src) {e : Tree} {g : SourceFn} {as : List (String × Tree)}
    (eq : spawnOf prm src e = some (g, as)) (h : e.Clean) : ∀ a ∈ as, OpenName a.1 := by
  unfold spawnOf at eq
  split at eq
  · rename_i ck called
    have c : ∀ k ∈ ck, k.Clean := by
      unfold spawnCall? at called
      split at called
      · rename_i kids
        split at called
        · cases called
          exact fun k hk => kid (first h kids) hk
        · cases called
      · cases called
    split at eq
    · obtain ⟨g', hg, pair⟩ := Option.map_eq_some_iff.mp eq
      cases pair
      exact named c (fnOf hs hg)
    · cases eq
  · cases eq

theorem spawn (hs : Fns src) {e : Tree} {g : SourceFn} {as : List (String × Tree)}
    (eq : spawnOf prm src e = some (g, as)) (h : e.Clean) : ∀ a ∈ as, PlainName a.1 :=
  fun a ha => (spawn_open hs eq h a ha).plain

/-- So are those of an in-place update. -/
theorem update_open (hs : Fns src) {s : Tree} (h : s.Clean) {u : UpdateCall} (eq : updateOf prm src s = some u) :
    OpenName u.param ∧ ∀ a ∈ u.rest, OpenName a.1 := by
  unfold updateOf at eq
  split at eq
  · rename_i g x a rest called
    obtain ⟨e, at_, called⟩ := Option.bind_eq_some_iff.mp called
    have names := call_open hs called (found h at_)
    have both : OpenName x ∧ ∀ a ∈ rest, OpenName a.1 :=
      ⟨names (x, a) List.mem_cons_self, fun a ha => names a (List.mem_cons_of_mem _ ha)⟩
    split at eq
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp eq
      exact both
    · cases eq
  · cases eq

theorem update (hs : Fns src) {s : Tree} (h : s.Clean) {u : UpdateCall} (eq : updateOf prm src s = some u) :
    PlainName u.param ∧ ∀ a ∈ u.rest, PlainName a.1 :=
  have both := update_open hs h eq
  ⟨both.1.plain, fun a ha => (both.2 a ha).plain⟩

/-! ## Moves of a part -/

/-- What each step of a fold keeps, the fold keeps. -/
theorem folded {A B : Type} {I : B → Prop} {f : B → A → B} :
    ∀ (l : List A) (b : B), I b → (∀ b, ∀ a ∈ l, I b → I (f b a)) → I (l.foldl f b)
  | [], _, h, _ => h
  | a :: l, b, h, step =>
    folded l (f b a) (step b a List.mem_cons_self h) fun b x hx => step b x (List.mem_cons_of_mem _ hx)

private theorem refilled {is : Tree → Bool} : ∀ (ks ns : List Tree), (∀ k ∈ ks, k.Clean) → (∀ n ∈ ns, n.Clean) →
    ∀ x ∈ refill is ks ns, x.Clean
  | [], ns, _, _, x, hx => by
    have hx : x ∈ ([] : List Tree) := hx
    cases hx
  | k :: ks, [], hk, _, x, hx => by
    exact hk x hx
  | k :: ks, n :: ns, hk, hn, x, hx => by
    simp only [refill] at hx
    split at hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hn _ List.mem_cons_self
      · exact refilled ks ns (fun y hy => hk y (List.mem_cons_of_mem _ hy))
          (fun y hy => hn y (List.mem_cons_of_mem _ hy)) x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hk _ List.mem_cons_self
      · exact refilled ks (n :: ns) (fun y hy => hk y (List.mem_cons_of_mem _ hy)) hn x hx

private theorem operands {e : Tree} (h : e.Clean) : ∀ a ∈ operandsOf e, a.Clean := by
  intro a ha
  unfold operandsOf at ha
  split at ha
  · rename_i kids
    rcases List.mem_cons.mp ha with rfl | ha
    · exact first h kids
    · obtain rfl := List.mem_singleton.mp ha
      exact kid (second h kids) (List.mem_cons_of_mem _ List.mem_cons_self)
  · rename_i kids
    obtain rfl := List.mem_singleton.mp ha
    exact first h kids
  · rename_i kids
    exact kid (first h kids) (List.mem_cons_of_mem _ (List.mem_filter.mp ha).1)
  · rename_i kids
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact (written (fun k hk => kid (first h kids) hk) p hp).2
  · cases ha

private theorem withOperands {e : Tree} {ops : List Tree} (h : e.Clean) (ho : ∀ a ∈ ops, a.Clean) :
    (Kernel.withOperands e ops).Clean := by
  unfold Kernel.withOperands
  refine node ?_
  split
  · rename_i kids
    have tail := second h kids
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ho _ List.mem_cons_self
    · obtain rfl := List.mem_singleton.mp hx
      refine node fun y hy => ?_
      rcases List.mem_cons.mp hy with rfl | hy
      · exact kid tail List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp hy
        exact ho _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact ho
  · rename_i kids
    have c := first h kids
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    refine node fun y hy => ?_
    rcases List.mem_cons.mp hy with rfl | hy
    · exact kid c List.mem_cons_self
    · exact refilled _ _ (fun k hk => kid c (List.mem_cons_of_mem _ hk)) ho y hy
  · rename_i kids
    have c := first h kids
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    refine node fun y hy => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
    have kc := kid c hk
    split
    · exact node (refilled _ _ (fun z hz => kid kc hz) ho)
    · split
      · refine node (refilled _ _ (fun z hz => kid kc hz) fun z hz => ?_)
        obtain ⟨⟨i, a⟩, mem, rfl⟩ := List.mem_map.mp hz
        obtain ⟨hi, ha⟩ := List.of_mem_zip mem
        have ic := kid kc (List.mem_filter.mp hi).1
        refine node fun w hw => ?_
        rcases List.mem_append.mp hw with hw | hw
        · exact kid ic ((List.dropLast_sublist _).subset hw)
        · obtain rfl := List.mem_singleton.mp hw
          exact ho _ ha
      · exact kc
  · intro k hk
    exact kid h (by first | exact hk | simp_all)

private theorem word {w : String} (h : OpenName w) : (wordLeaf w).Clean := of_leaf h

private theorem moveWord : OpenName "move" := openName_of (by decide +kernel)

theorem rowExprs_clean {s : Tree} (h : s.Clean) : ∀ e ∈ rowExprs s, e.Clean := by
  intro e he
  unfold rowExprs at he
  split at he
  all_goals first
    | (cases he; done)
    | exact kid h (List.mem_filter.mp he).1
    | exact found h (Option.mem_toList.mp he)
    | (obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp he)
       exact single (kid h (List.mem_of_mem_head? (Option.mem_def.mpr hc))))
    | (obtain ⟨k, hk, e⟩ := List.exists_of_findSome?_eq_some (Option.mem_toList.mp he)
       have kc := kid h hk
       try dsimp only at e
       repeat' split at e
       all_goals first
         | (cases e; done)
         | (cases e
            exact single kc)
         | exact found kc e
         | (cases e
            refine single (node fun x hx => ?_)
            rcases List.mem_cons.mp hx with rfl | hx
            · exact word moveWord
            · obtain rfl := List.mem_singleton.mp hx
              exact kc))

private theorem flattened {es : List Tree} (h : ∀ e ∈ es, e.Clean) : ∀ x ∈ es.flatMap Tree.kids, x.Clean := by
  intro x hx
  obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
  exact kid (h e he) hx

private theorem withRowExprs {s : Tree} {es : List Tree} (h : s.Clean) (hes : ∀ e ∈ es, e.Clean) :
    (Kernel.withRowExprs s es).Clean := by
  unfold Kernel.withRowExprs
  refine node ?_
  split
  · exact refilled _ _ (fun k hk => kid h hk) (flattened hes)
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    have kc := kid h hk
    split
    · exact orElse kc fun y e => flattened hes y (List.mem_of_find?_eq_some e)
    · split
      · exact node (refilled _ _ (fun z hz => kid kc hz) hes)
      · split
        · exact orElse kc fun y e => flattened (flattened hes) y (List.mem_of_find?_eq_some e)
        · exact kc
  · exact refilled _ _ (fun k hk => kid h hk) hes

/-- The bindings that hold operands have open names. -/
def Holds (held : List (String × Tree)) : Prop := ∀ e ∈ held, OpenName e.1

private theorem heldName (n : Nat) : OpenName s!"#held{n}" := by
  show OpenName ("#held" ++ toString n)
  have free : '@' ∉ ("#held" ++ toString n).toList := by
    rw [String.toList_append]
    intro mem
    rcases List.mem_append.mp mem with start | digit
    · exact absurd start (by decide +kernel)
    · have digit : '@' ∈ n.repr.toList := digit
      rw [Nat.toList_repr] at digit
      exact absurd (Nat.isDigit_of_mem_toDigits (by decide) (by decide) digit) (by decide)
  refine openName_append (openName_of (by decide +kernel)) (by decide +kernel) _ ?_
  exact Bool.and_eq_false_iff.mpr (.inl (Bool.eq_false_iff.mpr fun has => free (List.contains_iff_mem.mp has)))

private theorem moveOf {x : String} (h : OpenName x) : (Kernel.moveOf x).Clean := by
  refine node fun y hy => ?_
  rcases List.mem_cons.mp hy with rfl | hy
  · exact word moveWord
  · obtain rfl := List.mem_singleton.mp hy
    exact single (single (word h))

/-- An operand as the second row reads it, with the bindings that hold
operands so far. -/
abbrev Read (r : Tree × List (String × Tree)) : Prop := r.1.Clean ∧ Holds r.2

private theorem readOf {x : String} (h : OpenName x) : (Kernel.readOf x).Clean := single (single (single (word h)))

private theorem holdAs {as : String → Tree} (clean : ∀ x, OpenName x → (as x).Clean) {scope : List (String × String)}
    {ended : List String} {held : List (String × Tree)} {a : Tree} (hh : Holds held) (ha : a.Clean) :
    Read (Kernel.holdAs as scope ended held a) := by
  unfold Kernel.holdAs
  split
  · exact ⟨ha, hh⟩
  · refine ⟨clean _ (heldName _), fun e he => ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact hh e he
    · obtain rfl := List.mem_singleton.mp he
      exact heldName _

/-- What a fold over a statement's trees keeps: the trees it gave so far are
clean and the bindings that hold operands have open names. -/
def Kept (st : List Tree × List (String × Tree)) : Prop := (∀ x ∈ st.1, x.Clean) ∧ Holds st.2

private theorem snoc {done : List Tree} {held held' : List (String × Tree)} {x : Tree} (h : Kept (done, held))
    (hx : x.Clean) (hh : Holds held') : Kept (done ++ [x], held') := by
  refine ⟨fun y hy => ?_, hh⟩
  rcases List.mem_append.mp hy with hy | hy
  · exact h.1 y hy
  · obtain rfl := List.mem_singleton.mp hy
    exact hx

private theorem holdStep {scope : List (String × String)} {ended : List String}
    {st : List Tree × List (String × Tree)} {step : Tree} (h : Kept st) (hs : step.Clean) :
    Kept (match st, step with
      | (done, held), step =>
        match step.kids with
        | bracket :: .node "atom" ks :: rest =>
          let (offset, held) := Kernel.holdAs Kernel.readOf scope ended held (.node "atom" ks)
          match rest with
          | .node "range_tail" [dots, hi] :: close =>
            let (upper, held) := Kernel.holdAs Kernel.readOf scope ended held hi
            (done ++ [.node step.prod (bracket :: offset :: .node "range_tail" [dots, upper] :: close)], held)
          | _ => (done ++ [.node step.prod (bracket :: offset :: rest)], held)
        | _ => (done ++ [step], held)) := by
  obtain ⟨done, held⟩ := st
  dsimp only
  split
  · rename_i bracket ks rest kids
    have all : ∀ x ∈ bracket :: .node "atom" ks :: rest, x.Clean := fun x hx => kid hs (by rw [kids]; exact hx)
    have offset := holdAs (as := Kernel.readOf) (fun _ => readOf) (scope := scope) (ended := ended) h.2
      (all _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have others : ∀ x ∈ rest, x.Clean := fun x hx => all x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    revert offset
    generalize Kernel.holdAs Kernel.readOf scope ended held (.node "atom" ks) = one
    obtain ⟨offset', held₁⟩ := one
    intro offset
    dsimp only at offset ⊢
    split
    · rename_i dots hi close
      have range := others _ List.mem_cons_self
      have upper := holdAs (as := Kernel.readOf) (fun _ => readOf) (scope := scope) (ended := ended) offset.2
        (kid range (show hi ∈ [dots, hi] by simp))
      revert upper
      generalize Kernel.holdAs Kernel.readOf scope ended held₁ hi = two
      obtain ⟨upper', held₂⟩ := two
      intro upper
      dsimp only at upper ⊢
      refine snoc h (node fun x hx => ?_) upper.2
      rcases List.mem_cons.mp hx with rfl | hx
      · exact all _ List.mem_cons_self
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact offset.1
        · rcases List.mem_cons.mp hx with rfl | hx
          · refine node fun y hy => ?_
            rcases List.mem_cons.mp hy with rfl | hy
            · exact kid range List.mem_cons_self
            · obtain rfl := List.mem_singleton.mp hy
              exact upper.1
          · exact others x (List.mem_cons_of_mem _ hx)
    · refine snoc h (node fun x hx => ?_) offset.2
      rcases List.mem_cons.mp hx with rfl | hx
      · exact all _ List.mem_cons_self
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact offset.1
        · exact others x hx
  · exact snoc h hs h.2

private theorem holdOperand {scope : List (String × String)} {ended : List String} {held : List (String × Tree)}
    {a : Tree} (hh : Holds held) (ha : a.Clean) :
    Read (Kernel.holdOperand scope ended held a) := by
  unfold Kernel.holdOperand
  split
  · rename_i amp base steps kids
    have borrow := first ha kids
    have place := kid borrow (show Tree.node "place" (base :: steps) ∈ [amp, .node "place" (base :: steps)] by simp)
    have start : Kept ([], held) := ⟨fun _ h => (by cases h), hh⟩
    have kept := folded (I := Kept) steps ([], held) start fun st step hs h =>
      holdStep (scope := scope) (ended := ended) h (kid place (List.mem_cons_of_mem _ hs))
    refine ⟨single (node fun x hx => ?_), kept.2⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact kid borrow List.mem_cons_self
    · obtain rfl := List.mem_singleton.mp hx
      refine node fun y hy => ?_
      rcases List.mem_cons.mp hy with rfl | hy
      · exact kid place List.mem_cons_self
      · exact kept.1 y hy
  · exact holdAs (fun _ => moveOf) hh ha

/-- A statement that moves a part, as its second row reads it, and the
bindings that hold its operands name no copy and no temporary. -/
theorem partMove_plain {scope : List (String × String)} {s : Tree} {m : PartMove} (hs : ScopePlain scope)
    (h : s.Clean) (e : partMove? scope s = some m) :
    m.stmt.Clean ∧ (∀ a ∈ m.held, OpenName a.1) ∧ NamesPlain m.ended := by
  have names : NamesPlain (endedOwners scope s) := by
    intro x hx
    unfold endedOwners at hx
    obtain ⟨y, _, at_⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hx)
    obtain ⟨p, hp, rfl⟩ := lookup_mem at_
    exact (hs p hp).plain
  unfold partMove? at e
  generalize endedOwners scope s = ended at e names
  cases ended with
  | nil => cases e
  | cons owner owners =>
    have e := Option.some.inj e
    subst e
    have kept := folded (I := Kept) (rowExprs s) ([], [])
      (f := fun (done, held) e =>
        let ops := operandsOf e
        let (ops', held) := (ops.drop (updateOperands s)).foldl (init := (ops.take (updateOperands s), held))
          fun (done, held) a =>
            let (a', held) := Kernel.holdOperand scope (owner :: owners) held a
            (done ++ [a'], held)
        (done ++ [Kernel.withOperands e ops'], held))
      ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩ fun st e he h' => by
        obtain ⟨done, held⟩ := st
        have ec := rowExprs_clean h e he
        have inner := folded (I := Kept) ((operandsOf e).drop (updateOperands s))
          ((operandsOf e).take (updateOperands s), held)
          (f := fun (done, held) a =>
            let (a', held) := Kernel.holdOperand scope (owner :: owners) held a
            (done ++ [a'], held))
          ⟨fun x hx => operands ec x (List.mem_of_mem_take hx), h'.2⟩ fun st a ha h'' => by
            obtain ⟨done, held⟩ := st
            have one := holdOperand (scope := scope) (ended := owner :: owners) h''.2
              (operands ec a (List.mem_of_mem_drop ha))
            exact snoc h'' one.1 one.2
        exact snoc h' (withOperands ec inner.1) inner.2
    refine ⟨?_, kept.2, names⟩
    exact node fun k hk => kid (withRowExprs h kept.1) hk

theorem listedSaving (item : ListedItem) {m : PartMove} (h : ∀ a ∈ m.held, OpenName a.1) :
    ∀ a ∈ (item.saving m).held, OpenName a.1 := by
  intro e he
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
  exact binder_open (h a ha) [item.index]

theorem listedNames (item : ListedItem) {m : PartMove} (h : ∀ a ∈ m.held, OpenName a.1) (pos : SPos) :
    ScopePlain (item.names pos m) := by
  intro e he
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
  exact binder_open (binder_open (h a ha) [item.index]) pos

theorem heldNames {m : PartMove} (h : ∀ a ∈ m.held, OpenName a.1) (pos : SPos) :
    ScopePlain (m.names pos) := by
  intro e he
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
  exact binder_open (h a ha) pos

end SourceNames

theorem ScopePlain.append {a b : List (String × String)} (ha : ScopePlain a) (hb : ScopePlain b) :
    ScopePlain (a ++ b) := fun e he => (List.mem_append.mp he).elim (ha e) (hb e)

theorem ScopeOf.lookup {Q : String → Prop} {scope : List (String × String)} (h : ScopeOf Q scope) {x r : String}
    (e : List.lookup x scope = some r) : Q r := by
  obtain ⟨p, hp, rfl⟩ := SourceNames.lookup_mem e
  exact h p hp

end Kernel

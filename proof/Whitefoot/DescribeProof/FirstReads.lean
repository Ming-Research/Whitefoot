module

public import Whitefoot.SourceNames
public import Whitefoot.SourceArguments
public import Whitefoot.SourceStarts
public import Whitefoot.ReadTreesProof
public import Whitefoot.DescribeProof.Others

/-!
# The first access of a call's row (part L8)

`hiddenSlots` lists the slot of a call's result where a row begins by taking
it. The row of a member run in order is its statement's, which evaluates the
arguments of a call: it begins at a binding in scope, or at none, and no
binding in scope is a hidden one, since `#` begins no token [FORM-3]. So such
a row lists no slot, as a site's own row does (`member_begins`).

- `Tree.Every`, of the names that do not begin with `#`, holds of the
  declarations of a source read truly (`reads_unhashed`).
- `Begins` says of a row's first access that its root satisfies a condition,
  which the rows that evaluate operands keep (`begins_call`).
- The row of a point control comes to from another statement, or of a call
  statement's edge, takes no result either (`Fresh`, `fresh_begins`): only a
  later row of the statement that made a call takes it.

Nothing here formalizes a sentence of the specification: it is proof
machinery over the source's rows.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace FirstReads

/-! ## Names that begin with no `#` -/

/-- A name that does not begin with `#`. -/
def Unhashed (x : String) : Prop := x.toList.head? ≠ some '#'

instance : BinderClosed Unhashed where
  binder := by
    intro x h pos first
    have parts : (binderName x pos).toList = x.toList ++ ('@' :: (toString pos).toList) := by
      rw [binderName, String.toList_append, String.toList_append, show "@".toList = ['@'] by decide +kernel,
        List.append_assoc]
      rfl
    rw [parts] at first
    cases chars : x.toList with
    | nil =>
      rw [chars] at first
      exact absurd (Option.some.inj first) (by decide)
    | cons c cs =>
      rw [chars] at first
      exact h (by rw [chars]; exact first)

theorem hidden_hashed (x : String) (pos : SPos) : ¬ Unhashed (hiddenName x pos) := by
  intro h
  refine h ?_
  rw [hiddenName, binderName, String.toList_append, String.toList_append, String.toList_append,
    show "#".toList = ['#'] by decide +kernel]
  rfl

private theorem hash_defect (bs : Bytes) :
    formAt 0 (35 :: bs) = .defect "FORM-1" 0 1 s!"the byte {35} begins no form" := by
  have no : compoundPunct.contains (asciiText ((35 :: bs).take 2)) = false := by
    have all : compoundPunct.all (fun t => t.toList.head? != some '#') = true := by decide
    have first : (asciiText ((35 :: bs).take 2)).toList.head? = some '#' := by
      cases bs <;> simp only [List.take_succ_cons, List.take_zero, List.take_nil,
        asciiText, List.foldl_cons, List.foldl_nil, String.toList_push] <;> rfl
    cases h : compoundPunct.contains (asciiText ((35 :: bs).take 2)) with
    | false => rfl
    | true =>
      have bad := List.all_eq_true.mp all _ (List.contains_iff_mem.mp h)
      rw [first] at bad
      contradiction
  simp only [formAt, no]
  rfl

/-- No token's text begins with `#` [FORM-3]. -/
theorem shaped_unhashed {t : Tok} (h : t.shaped = true) : Unhashed t.text := by
  intro first
  have bytes : ∃ bs, bytesOf t.text = 35 :: bs := by
    cases chars : t.text.toList with
    | nil =>
      rw [chars] at first
      cases first
    | cons c cs =>
      rw [chars] at first
      obtain rfl : c = '#' := Option.some.inj first
      exact ⟨cs.map Char.toNat, by unfold bytesOf; rw [chars]; rfl⟩
  obtain ⟨bs, bytes⟩ := bytes
  have none_ : ∃ e, formSegment 0 (35 :: bs) = .error e := by
    unfold formSegment
    rw [List.length_cons, formTokens, hash_defect] <;> first | exact ⟨_, rfl⟩ | simp
  obtain ⟨e, none_⟩ := none_
  unfold Tok.shaped at h
  rw [bytes, none_] at h
  cases h

/-- The declarations of a source read truly have no token that begins with
`#`, so its functions have no such name. -/
theorem reads_unhashed {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} (reads : StateReading src prm sp bound) {f : SourceFn} (hf : f ∈ src.fns) :
    FnNamesOf Unhashed f := by
  obtain ⟨d, hd, _, rfl⟩ := reads.functions f hf
  refine SourceNames.readFn_names fun x hx => ?_
  rcases Bool.or_eq_true_iff.1 ((reads.derived d hd).tokens x hx) with h | h
  · exact shaped_unhashed h
  · show x.text.toList.head? ≠ some '#'
    rw [ReadTrees.given_head h]
    decide

/-! ## The first access of a row -/

variable {P : Type} {N : Root → Prop}

/-- The first access of a row is at a root of `N`, where it makes one. A row
that begins with a write, or evaluates nothing, satisfies it. -/
def Begins (N : Root → Prop) : Row P → Prop
  | .read p _ => N p.root
  | .consume p _ _ => N p.root
  | _ => True

/-- Each place a held value names is at a root of `N`. -/
def At (N : Root → Prop) (h : Held) : Prop := ∀ p ∈ h.places, N p.root

private theorem owned_at (v : Owned) : At N (.owned v) := by
  intro p hp
  rw [FrameReach.owned_places] at hp
  cases hp

private theorem ref_at {q : Place} (h : N q.root) : At N (.ref q) := by
  intro p hp
  rcases ref_places.mp hp with rfl | hp
  · exact h
  · cases hp

private theorem at_ref {q : Place} {ks : List Place} (h : At N (.ref q ks)) : N q.root :=
  h q (ref_places.mpr (.inl rfl))

private theorem cut_at {b : RunBase} {es ks : List Place} (h : At N (.range b es ks)) (i j : Nat) :
    At N (.range (b.advance i) ((es.drop i).take j) ks) := by
  intro p hp
  rcases range_places.mp hp with hp | hp
  · exact h p (range_places.mpr (.inl (List.mem_of_mem_drop (List.mem_of_mem_take hp))))
  · exact h p (range_places.mpr (.inr hp))

private theorem keys_at {h : Held} (at_ : At N h) : ∀ p ∈ h.selectors, N p.root := by
  intro p hp
  cases h with
  | owned v => cases hp
  | ref q ks => exact at_ p (ref_places.mpr (.inr hp))
  | range b es ks => exact at_ p (range_places.mpr (.inr (.inr hp)))

private theorem keyed_at {q : Place} {ks : List Place} (h : N q.root) (hks : ∀ p ∈ ks, N p.root) :
    At N (KeyedPlace.borrowed ⟨q, ks⟩) := by
  intro p hp
  rcases ref_places.mp hp with rfl | hp
  · exact h
  · exact hks p hp

private theorem slots_at {q : Place} {ks : List Place} (at_ : At N (.ref q ks)) (sub : Subscript) (hd cap : Nat)
    (offs : List Nat) (lo : Nat) : At N (.range (q.run.advance lo) (slotPlaces sub q hd cap offs) ks) := by
  have h := at_ref at_
  intro p hp
  rcases range_places.mp hp with hp | rfl | hp
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    exact h
  · exact h
  · exact keys_at at_ p hp

private theorem deref_at {h : Held} {sel : DerefSel} {q : Place} (e : derefStep h sel = some (.inl q))
    (at_ : At N h) : N q.root := by
  unfold derefStep at e
  split at e
  · cases e
    exact at_ref at_
  · obtain ⟨p, found, eq⟩ := Option.map_eq_some_iff.mp e
    cases eq
    exact at_ _ (range_places.mpr (.inl (List.mem_of_getElem? found)))
  · cases e
  · cases e

private theorem begins_outside (why : String) : Begins (P := P) N (.outside why) := True.intro

private theorem begins_descriptor {d : DescriptorBorrow} {q : KeyedPlace} {i : Held} {k : Held → Row P}
    (hp : At N q.borrowed) : Begins N (withDescriptor d q i k) := by
  unfold withDescriptor
  split
  · exact begins_outside _
  · exact show N q.place.root from at_ref hp

private theorem begins_base {held : Bool} {p : KeyedPlace} {k : Held → Row P} (hp : At N p.borrowed)
    (hk : ∀ h : Held, At N h → Begins N (k h)) : Begins N (withRunBase held p k) := by
  cases held with
  | true => exact at_ref hp
  | false => exact hk _ hp

private theorem begins_run {sub? : Option Subscript} {base lo hi : Held} {k : Held → Row P} (hb : At N base)
    (hk : ∀ h : Held, At N h → Begins N (k h)) : Begins N (withRun sub? base lo hi k) := by
  cases base with
  | owned v =>
    simp only [withRun]
    repeat' first
      | exact begins_outside _
      | split
  | range b es ks =>
    simp only [withRun]
    repeat' first
      | exact begins_outside _
      | exact hk _ (cut_at hb _ _)
      | split
  | ref q ks =>
    have hq := at_ref hb
    simp only [withRun]
    repeat' first
      | exact begins_outside _
      | exact hk _ (slots_at hb _ _ _ _ _)
      | exact hq
      | split

private theorem begins_count {k : Held → Row P} (hk : ∀ h : Held, At N h → Begins N (k h)) (h : Held) :
    Begins N (withCount k h) := by
  simp only [withCount]
  split
  · exact hk _ (owned_at _)
  · exact begins_outside _

private theorem begins_keyBytes {ps : List Place} {k : Prelude.MapKey → Row P} (hp : ∀ p ∈ ps, N p.root)
    (hk : ∀ key, Begins N (k key)) : Begins N (Row.readKeyBytes ps k) := by
  cases ps with
  | nil => exact hk []
  | cons p ps => exact hp p List.mem_cons_self

/-- The scope's bindings at `act` and the program's constant roots belong to `N`. -/
def ScopeAt (N : Root → Prop) (act : ActId) (scope : List (String × String)) : Prop :=
  (∀ x r, List.lookup x scope = some r → N (.binding act r)) ∧ ∀ x, N (.constant x)

private theorem begins_operands (prm : RowParams) (src : Source) (act : ActId) {scope : List (String × String)}
    (hs : ScopeAt N act scope) (fuel : Nat) :
    (∀ n (k : Held → Row P), (∀ h : Held, At N h → Begins N (k h)) →
      Begins N (withAtom prm src act scope fuel n k)) ∧
    (∀ n (k : KeyedPlace → Row P), (∀ q : KeyedPlace, At N q.borrowed → Begins N (k q)) →
      Begins N (withPlace prm src act scope fuel n k)) ∧
    (∀ (p : KeyedPlace) ss (k : KeyedPlace → Row P), At N p.borrowed →
      (∀ q : KeyedPlace, At N q.borrowed → Begins N (k q)) →
      Begins N (withSteps prm src act scope fuel p ss k)) ∧
    (∀ r (k : Held → Row P), (∀ h : Held, At N h → Begins N (k h)) →
      Begins N (withRunOf prm src act scope fuel r k)) ∧
    (∀ (h : Held) s ss (k : KeyedPlace → Row P), At N h → (∀ q : KeyedPlace, At N q.borrowed → Begins N (k q)) →
      Begins N (withRangeStep prm src act scope fuel h s ss k)) ∧
    (∀ (h : Held) ss (k : KeyedPlace → Row P), At N h → (∀ q : KeyedPlace, At N q.borrowed → Begins N (k q)) →
      Begins N (withElement prm src act scope fuel h ss k)) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp only [withAtom, withPlace, withSteps, withRunOf, withRangeStep, withElement] <;> exact begins_outside _
  | succ fuel ih =>
    obtain ⟨atom, place, steps, runOf, range, element⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n k hk
      rw [withAtom]
      split
      · split
        · exact hk _ (owned_at _)
        · exact begins_outside _
      · split
        · split
          · next look => exact hs.1 _ _ look
          · exact begins_outside _
        · exact place _ _ fun q hq => at_ref hq
      · rename_i p _
        cases runBorrow? p with
        | none =>
          dsimp only
          cases entriesBorrow? (prm.key src) p with
          | some ends => exact place _ _ fun q _ => place _ _ fun s hs => show N s.place.root from at_ref hs
          | none =>
            dsimp only
            split
            · split
              · exact place _ _ fun q hq => at_ref hq
              · exact begins_outside _
            · split
              · refine place _ _ fun q hq => ?_
                split
                · exact atom _ _ fun _ _ => begins_descriptor hq
                · exact begins_descriptor hq
              · exact place _ _ fun q hq => hk _ hq
        | some r => exact runOf _ _ hk
      · repeat' first
          | exact begins_outside _
          | exact place _ _ fun q hq => hk _ (owned_at _)
          | exact place _ _ fun q hq => show N q.place.root from at_ref hq
          | exact runOf _ _ fun h _ => begins_count hk h
          | split
      · exact begins_outside _
    · intro n k hk
      rw [withPlace]
      split
      · split
        · exact steps _ _ _ (ref_at (hs.1 _ _ (by assumption))) hk
        · split
          · exact steps _ _ _ (ref_at (hs.2 _)) hk
          · exact begins_outside _
      · exact begins_outside _
    · intro p ss k hp hk
      cases ss with
      | nil =>
        rw [withSteps]
        exact hk p hp
      | cons s rest =>
        simp only [withSteps, withField, withSlot]
        have base : N p.place.root := at_ref hp
        have keys : ∀ r ∈ p.keys, N r.root := keys_at hp
        repeat' first
          | exact begins_outside _
          | exact base
          | exact steps _ _ _ (keyed_at base keys) hk
          | exact range _ _ _ _ hp hk
          | (refine begins_keyBytes (fun q hq => (by assumption : At N _) q (range_places.mpr (.inl hq))) ?_; intro _)
          | (apply atom; intro _ _)
          | split
    · intro r k hk
      rw [withRunOf]
      exact place _ _ fun q hq => begins_base hq fun base hb =>
        atom _ _ fun lo _ => atom _ _ fun hi _ => begins_run hb hk
    · intro h s ss k hh hk
      rw [withRangeStep]
      split
      · exact atom _ _ fun lo _ => atom _ _ fun hi _ => begins_run hh fun run hr => element _ _ _ hr hk
      · exact begins_outside _
    · intro h ss k hh hk
      cases ss with
      | nil =>
        rw [withElement]
        exact begins_outside _
      | cons s rest =>
        rw [withElement]
        repeat' first
          | exact begins_outside _
          | exact steps _ _ _ (keyed_at (deref_at (by assumption) hh) (keys_at hh)) hk
          | (apply atom; intro _ _)
          | split

private theorem begins_atoms_at {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)}
    (hs : ScopeAt N act scope) {fuel : Nat} : ∀ {ns : List Tree} {k : List Held → Row P},
    (∀ vs, (∀ h ∈ vs, At N h) → Begins N (k vs)) → Begins N (withAtoms prm src act scope fuel ns k)
  | [], k, hk => by
    rw [withAtoms]
    exact hk [] fun _ h => by cases h
  | n :: ns, k, hk => by
    rw [withAtoms]
    refine (begins_operands prm src act hs fuel).1 n _ fun v hv => begins_atoms_at hs fun vs hvs => hk (v :: vs) ?_
    intro h mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact hv
    · exact hvs h mem

private theorem begins_atoms {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)}
    (hs : ScopeAt N act scope) {fuel : Nat} {ns : List Tree} {k : List Held → Row P} (hk : ∀ vs, Begins N (k vs)) :
    Begins N (withAtoms prm src act scope fuel ns k) := begins_atoms_at hs fun vs _ => hk vs

/-- The row of a call begins at a binding in scope, or makes no access. -/
theorem begins_call {mk : SourcePt → List Passed → P} {prm : RowParams} {src : Source} {act : ActId}
    {scope : List (String × String)} (hs : ScopeAt N act scope) {fuel : Nat} {g : SourceFn}
    {as : List (String × Tree)} {dests : List Place} {resume : Option P} :
    Begins N (callRow mk prm src act scope fuel g as dests resume) := by
  unfold callRow withArgs
  refine begins_atoms hs fun vs => ?_
  dsimp only
  cases resume <;> exact True.intro

/-! ## The slots of a member's row -/

/-- The row of a member's entry begins at no hidden binding of the activation
that reached the site. -/
theorem member_begins {c : SiteCode} (names : ∀ f ∈ c.base.source.fns, FnNamesOf Unhashed f) {pt : SourcePt}
    {caller : ActId} (member : pt.caller = some (.call caller)) (entry : pt.phase = 0) (act : ActId) (x : String)
    (pos : SPos) : Begins (fun r => r ≠ .binding caller (hiddenName x pos)) (Code.rowAt c pt act : Row SourcePt) := by
  have plain : pt.returnsMember = false := by
    simp [SourcePt.returnsMember, entry, memberReturnPhase, discardPhase]
  have site : c.siteAt pt = none := by
    obtain ⟨fn, pos, phase, who⟩ := pt
    have role : who = some (.call caller) := member
    subst role
    exact c.no_launch fn pos phase caller
  show Begins _ (c.rowAt pt act)
  simp only [SiteCode.rowAt, site, member]
  split
  rotate_left
  · unfold sourceRowOf sourceRowWith
    rw [member]
    exact begins_outside _
  · have zero : (pt.phase == 0) = true := beq_iff_eq.mpr entry
    rw [ite_eq_right (show ¬ pt.returnsMember = true by rw [plain]; exact Bool.false_ne_true), ite_eq_left zero]
    unfold memberCallRow
    split
    · exact begins_outside _
    · rename_i pi found
      obtain ⟨f, hf, info⟩ := Option.bind_eq_some_iff.mp found
      have scope : ScopeAt (fun r => r ≠ .binding caller (hiddenName x pos)) caller pi.scope := by
        refine ⟨?_, fun _ h => nomatch h⟩
        intro y r found_ same
        cases same
        unfold posInfo at info
        obtain ⟨s, _, rfl⟩ := Option.map_eq_some_iff.mp info
        exact hidden_hashed x pos ((SourceNames.scopeAt (names f (List.mem_of_find?_eq_some hf)) pt.pos).lookup found_)
      split
      · split
        · exact begins_outside _
        · split
          · exact begins_call scope
          · exact begins_outside _
      · exact begins_outside _

/-! ## The row of a site's launch -/

theorem usedRefs_unhashed {f : SourceFn} (own : FnNamesOf Unhashed f) {ps : List SPos} :
    ∀ n ∈ usedRefs f ps, Unhashed n := by
  intro n mem
  cases ps with
  | nil => cases mem
  | cons p ps =>
    obtain ⟨e, he, rfl⟩ := usedRefs_in_scope mem
    exact SourceNames.scopeAt own p e he

/-- The row that launches a site begins at a reference variable its members are
given, or makes no access. -/
theorem launch_begins {prm : RowParams} {source : Source} (names : ∀ f ∈ source.fns, FnNamesOf Unhashed f)
    {s : SourceSite} {pt : SourcePt} (act : ActId) (x : String) (pos : SPos) :
    Begins (fun r => r ≠ .binding act (hiddenName x pos)) (siteRow prm source s pt act) := by
  unfold siteRow
  split
  · exact begins_outside _
  · rename_i f fn
    split
    · split
      · split
        · exact begins_outside _
        · split
          · exact begins_outside _
          · exact True.intro
      · cases listed : usedRefs f s.positions with
        | nil => exact True.intro
        | cons n ns =>
          show Root.binding ((pt.inside.map fun w => w.home act n).getD act) n ≠ .binding act (hiddenName x pos)
          intro same
          injection same with _ same
          have clean : Unhashed n :=
            usedRefs_unhashed (names f (List.mem_of_find?_eq_some fn)) n (by rw [listed]; exact List.mem_cons_self)
          rw [same] at clean
          exact hidden_hashed x pos clean
    · split
      · exact True.intro
      · exact begins_outside _

/-! ## The row at a point control comes to -/

section Parts

variable {mk : SourcePt → List Passed → P} {prm : RowParams} {src : Source} {act : ActId}
  {scope : List (String × String)} {fuel : Nat}

private theorem begins_finish (c : Control P) : Begins N (.finish c) := True.intro

private theorem begins_write (p : Place) (v : Held) (next : Row P) : Begins N (.write p v next) := True.intro

private theorem begins_read {p : Place} {k : Held → Row P} (h : N p.root) : Begins N (.read p k) := h

private theorem begins_consume {p : Place} {k : Held → Row P} {mark : Bool} (h : N p.root) :
    Begins N (.consume p k mark) := h

private theorem begins_ite {c : Prop} [Decidable c] {a b : Row P} (yes : Begins N a) (no : Begins N b) :
    Begins N (if c then a else b) := by
  split
  · exact yes
  · exact no

private theorem begins_atom (hs : ScopeAt N act scope) {n : Tree} {k : Held → Row P}
    (hk : ∀ h : Held, At N h → Begins N (k h)) : Begins N (withAtom prm src act scope fuel n k) :=
  (begins_operands prm src act hs fuel).1 n k hk

private theorem begins_place (hs : ScopeAt N act scope) {n : Tree} {k : KeyedPlace → Row P}
    (hk : ∀ q : KeyedPlace, N q.place.root → Begins N (k q)) : Begins N (withPlace prm src act scope fuel n k) :=
  (begins_operands prm src act hs fuel).2.1 n k fun q hq => hk q (at_ref hq)

private theorem begins_handles (hs : ScopeAt N act scope) {ps : List Tree} {k : List ObjId → Row P}
    (hk : ∀ os, Begins N (k os)) : Begins N (withHandles prm src act scope fuel ps k) := by
  cases ps with
  | nil =>
    rw [withHandles]
    exact hk []
  | cons p ps =>
    rw [withHandles]
    exact begins_place hs fun _ hq => begins_read hq

private theorem begins_args (hs : ScopeAt N act scope) {as : List (String × Tree)}
    {k : List (String × Held) → Row P} (hk : ∀ args, Begins N (k args)) :
    Begins N (withArgs prm src act scope fuel as k) := begins_atoms hs fun _ => hk _

private theorem begins_result {r : Except String Owned} {k : Held → Row P} (hk : ∀ h, Begins N (k h)) :
    Begins N (fromResult r k) := by
  cases r with
  | ok v => exact hk (.owned v)
  | error why => exact begins_outside why

private theorem begins_exchange {a b : Place} {next : Row P} (h : N a.root) : Begins N (Row.exchange a b next) := h

private theorem begins_expr (hs : ScopeAt N act scope) {e : Tree} {k : Held → Row P} (hk : ∀ h, Begins N (k h)) :
    Begins N (withExpr prm src act scope fuel e k) := by
  simp only [withExpr]
  repeat' first
    | exact begins_outside _
    | exact hk _
    | exact begins_atom hs fun h _ => hk h
    | exact begins_result hk
    | (with_reducible refine begins_exchange ?_
       exact at_ref (values _ List.mem_cons_self))
    | (refine begins_atoms_at hs ?_; intro _ values)
    | split

private theorem begins_exprs (hs : ScopeAt N act scope) {es : List Tree} {k : List Held → Row P}
    (hk : ∀ vs, Begins N (k vs)) : Begins N (withExprs prm src act scope fuel es k) := by
  induction es generalizing k with
  | nil =>
    rw [withExprs]
    exact hk []
  | cons e es ih =>
    rw [withExprs]
    exact begins_expr hs fun h => ih fun vs => hk (h :: vs)

private theorem begins_writes {ps : List (Place × Held)} {next : Row P} (h : Begins N next) :
    Begins N (writeAll ps next) := by
  cases ps with
  | nil => exact h
  | cons p ps => exact True.intro

private theorem begins_passed {ps : List (String × PassMode)} {hs : List Held} {k : List (String × Held) → Row P}
    (hk : ∀ args, Begins N (k args)) : Begins N (withPassed ps hs k) := by
  unfold withPassed
  split
  · exact hk _
  · exact begins_outside _

private theorem begins_enter {t : CallTarget} {hs : List Held} {dest : Place} {resume : Option P} :
    Begins N (enterTarget mk t hs dest resume) := by
  unfold enterTarget
  refine begins_passed fun args => ?_
  repeat' first
    | exact begins_outside _
    | exact begins_finish _
    | dsimp only
    | split

private theorem begins_target (hs : ScopeAt N act scope) {t : CallTarget} {as : List Tree} {dest : Place}
    {resume : Option P} : Begins N (targetRow mk prm src act scope fuel t as dest resume) :=
  begins_atoms hs fun _ => begins_enter

private theorem begins_startTarget (hs : ScopeAt N act scope) {t : CallTarget} {as : List Tree} {dest : Option Place}
    {resume : Option P} : Begins N (startTargetRow mk prm src act scope fuel t as dest resume) := by
  unfold startTargetRow
  refine begins_atoms hs fun _ => begins_passed fun _ => ?_
  repeat' first
    | exact begins_outside _
    | exact begins_finish _
    | split

private theorem begins_updated (hs : ScopeAt N act scope) {place : Tree} {moves : Bool}
    {enter : Place → Held → Row P} : Begins N (takeUpdated prm src act scope fuel place moves enter) := by
  unfold takeUpdated
  refine begins_place hs fun q hq => ?_
  split
  · exact begins_consume hq
  · exact begins_read hq

private theorem begins_update (hs : ScopeAt N act scope) {u : UpdateCall} {resume : Option P} :
    Begins N (updateRow mk prm src act scope fuel u resume) := begins_updated hs

private theorem begins_targetUpdate (hs : ScopeAt N act scope) {u : TargetUpdate} {resume : Option P} :
    Begins N (targetUpdateRow mk prm src act scope fuel u resume) := begins_updated hs

private theorem begins_tail (hs : ScopeAt N act scope) {info : PosLookup} {pt : SourcePt} {f : SourceFn}
    {as : List Tree} : Begins N (tailRow mk prm src info pt act scope fuel f as) :=
  begins_atoms hs fun _ => begins_passed fun _ => begins_finish _

/-- The row of a self-tail transfer begins at a binding its names give. -/
theorem transfer_begins (hs : ScopeAt N act scope) {info : PosLookup} {pt : SourcePt} {f : SourceFn}
    {as : List Tree} : Begins N (tailRow mk prm src info pt act scope fuel f as) := begins_tail hs

private theorem begins_apply {op : ObjectOp} {h : Held} (at_ : At N h) {dest : Place} {next : P} :
    Begins N (op.apply h dest next) := by
  unfold ObjectOp.apply
  split
  · exact begins_finish _
  · exact begins_outside _
  · exact begins_read (at_ref at_)
  · exact begins_outside _

private theorem begins_edge {info : PosLookup} {f : SourceFn} {pos : SPos} {ph : Nat} {established : List String}
    {target : Option Arrival} {first : List (Place × (Owned → List ObjId))} {own : List String} :
    Begins N (edge mk prm info f act pos ph established target first own) := by
  unfold edge
  repeat' first
    | exact begins_outside _
    | exact begins_finish _
    | dsimp only
    | split

private theorem begins_propagate {outcome : Owned → Except String (Bool × Owned)} {onOk : Owned → Row P}
    {onErr : Held → Row P} (ok : ∀ x, Begins N (onOk x)) (err : ∀ h, Begins N (onErr h)) (h : Held) :
    Begins N (propagateCont outcome onOk onErr h) := by
  cases h with
  | owned v =>
    simp only [propagateCont]
    split
    · exact ok _
    · exact err _
    · exact begins_outside _
  | ref _ => exact begins_outside _
  | range _ _ => exact begins_outside _

private theorem begins_holdAll (hs : ScopeAt N act scope) {pos : SPos} {held : List (String × Tree)} {next : Row P}
    (h : Begins N next) : Begins N (holdAll prm src act scope fuel pos held next) := by
  cases held with
  | nil => exact h
  | cons e held =>
    obtain ⟨x, a⟩ := e
    simp only [holdAll]
    exact begins_atom hs fun _ _ => begins_write _ _ _

private theorem begins_hold {pi : PosInfo} (hs : ScopeAt N act pi.scope) {pt : SourcePt} {m : PartMove} {second : Nat} :
    Begins N (holdRow mk prm src pt act pi m second) := by
  unfold holdRow
  split
  · exact begins_outside _
  · exact begins_holdAll hs (begins_finish _)

/-- At a second row an operand may also read one of the held parts. -/
theorem begins_list {pi : PosInfo} (hs : ScopeAt N act pi.scope) {pt : SourcePt} {es : List Tree} {i : Nat}
    {second : Bool} (held : second = true → ∀ e, es[i]? = some e → ∀ m,
      partMove? pi.scope (.node "return_stmt" [e]) = some m → ScopeAt N act (m.names pt.pos ++ pi.scope)) :
    Begins N (listRow mk prm src pt act pi es i second) := by
  cases item : es[i]? with
  | none => simp only [listRow, item]; exact begins_outside _
  | some e =>
    cases moved : partMove? pi.scope (.node "return_stmt" [e])
    case' none => simp only [listRow, item, moved]
    case' some m =>
      cases second
      case false =>
        simp only [listRow, item, moved, Bool.false_eq_true, ↓reduceIte]
        exact begins_hold hs
      have extended := held rfl e item m moved
      simp only [listRow, item, moved, ↓reduceIte]
    all_goals repeat' first
      | exact begins_outside _
      | with_reducible exact begins_call (by assumption)
      | with_reducible exact begins_target (by assumption)
      | (with_reducible refine begins_atom (by assumption) ?_; intro _ at_; exact begins_apply at_)
      | (with_reducible refine begins_expr (by assumption) ?_; intro _; exact begins_write _ _ _)
      | split

private theorem begins_listSlots {is : List Nat} {copy : Nat → Option Bool} {k : List Held → Row P}
    (slots : ∀ j, N (listSlot act j).root) (empty : Begins N (k [])) :
    Begins N (takeHeld (is.map fun i => (listSlot act i, copy i)) k) := by
  cases is with
  | nil => exact empty
  | cons i is =>
    simp only [List.map_cons, takeHeld, takeOne]
    split
    · exact begins_read (slots i)
    · exact begins_consume (slots i)
    · exact begins_outside _

/-- At the final return the row takes its results from the list slots. -/
theorem begins_listReturn {pt : SourcePt} {f : SourceFn} {pi : PosInfo} (ret : pi.stmt.prod = "return_stmt")
    (phase : pt.phase = 17) (slots : ∀ j, N (listSlot act j).root) :
    Begins N (stmtRow mk prm src posInfo pt act f pi) := by
  have early : (leavePhase 0 ≤ 17) = False := eq_false (by decide)
  simp only [stmtRow, routeReturn, early, phase, ret, show (17 == 0 || 17 == 16) = false by decide,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  refine begins_listSlots slots ?_
  simp only [List.zip_nil_right, writeAll]
  repeat' first
    | with_reducible exact begins_outside _
    | with_reducible exact begins_finish _
    | with_reducible exact begins_edge
    | split

end Parts

/-- A row that takes a held result stands at no point a proof excludes. -/
private theorem begins_never {p : Place} {copy : Option Bool} {k : Held → Row P} (no : False) :
    Begins N (takeOne p copy k) := no.elim

private theorem begins_neverHeld {ps : List (Place × Option Bool)} {k : List Held → Row P} (no : False) :
    Begins N (takeHeld ps k) := no.elim

/-- The phase of a statement at which control comes to it from another, or, of
a call statement that moves no part, at which its edge is taken: its first, the
join of a call it started, the end of an atomic statement's block, an empty
loop body's own point, and a counted loop's header and update. -/
def Fresh (phase : Nat) (pi : PosInfo) : Prop :=
  phase = 0 ∨ phase = 5 ∨ phase = 7 ∨ (phase = 1 ∧ pi.stmt.prod = "loop_stmt") ∨
    (phase = 1 ∧ pi.stmt.prod = "expr_stmt" ∧ partMove? pi.scope pi.stmt = none) ∨
      ((phase = 2 ∨ phase = 3) ∧ pi.stmt.prod = "for_stmt")

/-- The phases `Fresh` admits whose row evaluates in the statement's scope. -/
def Evaluates (phase : Nat) (pi : PosInfo) : Prop :=
  phase = 0 ∨ (phase = 1 ∧ (pi.stmt.prod = "loop_stmt" ∨ pi.stmt.prod = "expr_stmt")) ∨
    ((phase = 2 ∨ phase = 3) ∧ pi.stmt.prod = "for_stmt")

/-- Close a branch of `stmtRow` whose phase is none of `Evaluates`. -/
local macro "elsewhere " h:term : tactic => `(tactic|
  (exfalso
   have here := $h
   rcases here with fine | ⟨fine, fine' | fine'⟩ | ⟨fine, fine'⟩ <;> first | omega | (simp_all; done)))

section Statement

variable {mk : SourcePt → List Passed → P} {prm : RowParams} {src : Source} {act : ActId}

set_option maxHeartbeats 8000000 in
private theorem stmt_begins {pt : SourcePt} {f : SourceFn} {pi : PosInfo} (fine : Evaluates pt.phase pi)
    (hs : ScopeAt N act pi.scope)
    (counter : N (Place.binding act (binderName ((bindsIn pi.stmt 0).headD "") (pt.pos ++ [0]))).root) :
    Begins N (stmtRow mk prm src posInfo pt act f pi) := by
  simp only [stmtRow, routeReturn]
  refine begins_ite begins_edge ?_
  repeat' first
    | with_reducible exact begins_outside _
    | with_reducible exact begins_finish _
    | with_reducible exact begins_write _ _ _
    | with_reducible exact begins_edge
    | with_reducible exact begins_call hs
    | with_reducible exact begins_target hs
    | with_reducible exact begins_startTarget hs
    | with_reducible exact begins_update hs
    | with_reducible exact begins_targetUpdate hs
    | with_reducible exact begins_tail hs
    | with_reducible exact begins_apply (by assumption)
    | (with_reducible refine begins_never ?_
       elsewhere fine)
    | (with_reducible refine begins_neverHeld ?_
       elsewhere fine)
    | (with_reducible refine begins_read ?_
       first
         | assumption
         | elsewhere fine)
    | (with_reducible refine begins_consume ?_
       assumption)
    | with_reducible refine begins_writes ?_
    | (with_reducible refine begins_propagate ?_ ?_ _ <;> intro _)
    | (with_reducible refine begins_args hs ?_; intro _)
    | (with_reducible refine begins_place hs ?_; intro _ _)
    | (with_reducible refine begins_atom hs ?_; intro _ _)
    | (with_reducible refine begins_expr hs ?_; intro _)
    | (with_reducible refine begins_exprs hs ?_; intro _)
    | (with_reducible refine begins_handles hs ?_; intro _)
    | dsimp only
    | split

/-- A join, its final jump and the phases ending an atomic statement evaluate nothing. -/
private theorem joins_begins {pt : SourcePt} {f : SourceFn} {pi : PosInfo}
    (fine : pt.phase = 5 ∨ pt.phase = 6 ∨ pt.phase = 7 ∨ pt.phase = 12) :
    Begins N (stmtRow mk prm src posInfo pt act f pi) := by
  simp only [stmtRow]
  refine begins_ite begins_edge ?_
  split
  all_goals first
    | with_reducible exact begins_finish _
    | (exfalso
       rcases fine with fine | fine | fine | fine <;> first | omega | (simp_all; done))
    | (split
       · first | exact begins_finish _ | exact begins_edge
       · exact begins_outside _)

end Statement

private theorem stage_first {prm : RowParams} {src : Source} {caller : String} {s : Tree} {es : List Tree} {i : Nat}
    {second : Bool} (h : listStage? prm src caller s 0 = some (es, i, second)) : second = false := by
  unfold listStage? at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; rfl)

private theorem stage_none {prm : RowParams} {src : Source} {caller : String} {s : Tree} {phase : Nat}
    (some_ : phase ≠ 0) (early : phase < 20) : listStage? prm src caller s phase = none := by
  unfold listStage?
  dsimp only
  repeat' split
  all_goals first
    | rfl
    | omega

/-- None of these rows reads an operand, even at a statement with
a part move in its arguments. -/
theorem phase_begins {prm : RowParams} {src : Source} {pt : SourcePt} (plain : pt.caller = none)
    (phase : pt.phase = 5 ∨ pt.phase = 6 ∨ pt.phase = 7) (act : ActId) :
    Begins N (sourceRowOf prm src posInfo pt act) := by
  unfold sourceRowOf
  cases hf : src.fn? pt.fn with
  | none =>
    simp only [sourceRowWith, plain, hf]
    exact begins_outside _
  | some f =>
    cases hi : posInfo f pt.pos with
    | none =>
      simp only [sourceRowWith, plain, hf, hi]
      exact begins_outside _
    | some pi =>
      have stage : listStage? prm src pt.fn pi.stmt pt.phase = none := stage_none (by omega) (by omega)
      have fine : pt.phase = 5 ∨ pt.phase = 6 ∨ pt.phase = 7 ∨ pt.phase = 12 := by omega
      cases moves : partMove? pi.scope pi.stmt with
      | none =>
        simp only [sourceRowWith, plain, hf, hi, stage, moves]
        exact joins_begins fine
      | some m =>
        have zero : pt.phase ≠ 0 := by omega
        have other : pt.phase ≠ afterPartMove := by
          have : afterPartMove = 11 := rfl
          omega
        simp only [sourceRowWith, plain, hf, hi, stage, moves, ite_eq_right zero, ite_eq_right other]
        exact joins_begins fine

/-- The counted loop's binder is a source binding, distinct from the hidden
result slot both at an ordinary header and at the header of a site. -/
theorem counter_apart {f : SourceFn} (own : FnNamesOf Unhashed f) {pt : SourcePt} {pi : PosInfo}
    (hi : posInfo f pt.pos = some pi) (act : ActId) :
    (Place.binding act (loopBinder pi.stmt pt.pos)).root ≠ .binding act (hiddenName "result" pt.pos) := by
  obtain ⟨s0, at_, eq⟩ := Option.map_eq_some_iff.mp hi
  intro same
  have same : Root.binding act (binderName ((bindsIn pi.stmt 0).headD "") (pt.pos ++ [0])) =
    .binding act (hiddenName "result" pt.pos) := same
  injection same with _ same
  have clean : pi.stmt.Every Unhashed := by
    rw [← eq]
    exact SourceNames.stmt (SourceNames.stmtAt own.body at_)
  refine hidden_hashed "result" pt.pos ?_
  rw [← same]
  refine BinderClosed.binder ?_ _
  cases binds : bindsIn pi.stmt 0 with
  | nil => exact (by decide +kernel : "".toList.head? ≠ some '#')
  | cons x xs => exact SourceNames.bindsIn clean 0 x (by rw [binds]; exact List.mem_cons_self)

/-- The row at a point control comes to (`Fresh`) begins at no hidden binding
of its activation. -/
theorem fresh_begins {prm : RowParams} {src : Source} (names : ∀ f ∈ src.fns, FnNamesOf Unhashed f) {pt : SourcePt}
    (plain : pt.caller = none)
    (fresh : ∀ f pi, src.fn? pt.fn = some f → posInfo f pt.pos = some pi → Fresh pt.phase pi) (act : ActId) :
    Begins (fun r => r ≠ .binding act (hiddenName "result" pt.pos)) (sourceRowOf prm src posInfo pt act) := by
  unfold sourceRowOf
  cases hf : src.fn? pt.fn with
  | none =>
    simp only [sourceRowWith, plain, hf]
    exact begins_outside _
  | some f =>
    cases hi : posInfo f pt.pos with
    | none =>
      simp only [sourceRowWith, plain, hf, hi]
      exact begins_outside _
    | some pi =>
      have fine := fresh f pi hf hi
      have own := names f (List.mem_of_find?_eq_some hf)
      have counter := counter_apart (pt := pt) own hi act
      obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp hi
      have scope : ScopeAt (fun r => r ≠ .binding act (hiddenName "result" pt.pos)) act pi.scope := by
        refine ⟨?_, fun _ h => nomatch h⟩
        intro y r found_ same
        cases same
        rw [← eq] at found_
        exact hidden_hashed "result" pt.pos ((SourceNames.scopeAt own pt.pos).lookup found_)
      by_cases zero : pt.phase = 0
      · cases stage : listStage? prm src pt.fn pi.stmt pt.phase with
        | some found =>
          obtain ⟨es, i, second⟩ := found
          simp only [sourceRowWith, plain, hf, hi, stage]
          rw [zero] at stage
          rw [stage_first stage]
          exact begins_list scope (by intro eq; cases eq)
        | none =>
          cases moves : partMove? pi.scope pi.stmt with
          | none =>
            simp only [sourceRowWith, plain, hf, hi, stage, moves]
            exact stmt_begins (.inl zero) scope counter
          | some m =>
            simp only [sourceRowWith, plain, hf, hi, stage, moves, ite_eq_left zero]
            exact begins_hold scope
      · have stage : listStage? prm src pt.fn pi.stmt pt.phase = none := by
          refine stage_none zero ?_
          rcases fine with h | h | h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        have two : (pt.phase = 5 ∨ pt.phase = 7) ∨ (Evaluates pt.phase pi ∧ partMove? pi.scope pi.stmt = none) := by
          have bare : ∀ p, pi.stmt.prod = p → (p = "loop_stmt" ∨ p = "for_stmt") →
              partMove? pi.scope pi.stmt = none := by
            intro p is kind
            cases moves : partMove? pi.scope pi.stmt with
            | none => rfl
            | some m =>
              refine absurd ?_ (SourceStarts.moved_rows moves)
              rcases kind with rfl | rfl <;> simp [rowExprs, is]
          rcases fine with h | h | h | ⟨h, is⟩ | ⟨h, is, whole⟩ | ⟨h, is⟩
          · exact absurd h zero
          · exact .inl (.inl h)
          · exact .inl (.inr h)
          · exact .inr ⟨.inr (.inl ⟨h, .inl is⟩), bare _ is (.inl rfl)⟩
          · exact .inr ⟨.inr (.inl ⟨h, .inr is⟩), whole⟩
          · exact .inr ⟨.inr (.inr ⟨h, is⟩), bare _ is (.inr rfl)⟩
        rcases two with ends | ⟨evaluates, moves⟩
        · exact phase_begins (prm := prm) (src := src) plain (by omega) act
        · simp only [sourceRowWith, plain, hf, hi, stage, moves]
          exact stmt_begins evaluates scope counter

/-- Neither does the row at a point of its own that a statement goes to on its
way out: the phase that takes an edge of a test, or the completion of an atomic
statement it leaves. A result list has rows of its own there, which `stage`
excludes. -/
theorem later_begins {prm : RowParams} {src : Source} {pt : SourcePt} (plain : pt.caller = none)
    (late : leavePhase 0 ≤ pt.phase ∨ pt.phase = 12)
    (stage : ∀ f pi, src.fn? pt.fn = some f → posInfo f pt.pos = some pi →
      listStage? prm src pt.fn pi.stmt pt.phase = none) (act : ActId) :
    Begins (fun r => r ≠ .binding act (hiddenName "result" pt.pos)) (sourceRowOf prm src posInfo pt act) := by
  have stmt : ∀ p : SourcePt, p.phase = pt.phase → ∀ (f : SourceFn) (pi : PosInfo),
      Begins (fun r => r ≠ .binding act (hiddenName "result" pt.pos))
        (stmtRow (fun q _ => q) prm src posInfo p act f pi) := by
    intro p same f pi
    rw [← same] at late
    rcases late with late | twelve
    · simp only [stmtRow]
      rw [ite_eq_left late]
      exact begins_edge
    · exact joins_begins (.inr (.inr (.inr twelve)))
  unfold sourceRowOf
  cases hf : src.fn? pt.fn with
  | none =>
    simp only [sourceRowWith, plain, hf]
    exact begins_outside _
  | some f =>
    cases hi : posInfo f pt.pos with
    | none =>
      simp only [sourceRowWith, plain, hf, hi]
      exact begins_outside _
    | some pi =>
      have none_ := stage f pi hf hi
      have zero : pt.phase ≠ 0 := by
        have : leavePhase 0 = 20 := rfl
        omega
      have other : pt.phase ≠ afterPartMove := by
        have : leavePhase 0 = 20 := rfl
        have : afterPartMove = 11 := rfl
        omega
      cases moves : partMove? pi.scope pi.stmt with
      | none =>
        simp only [sourceRowWith, plain, hf, hi, none_, moves]
        exact stmt pt rfl _ _
      | some m =>
        simp only [sourceRowWith, plain, hf, hi, none_, moves, ite_eq_right zero, ite_eq_right other]
        exact stmt { fn := pt.fn, pos := pt.pos, phase := pt.phase } rfl _ _

/-- Neither does the row a statement goes to after its own first row: the
second row of a part move, or the row of a call statement whose results the
row before has released. What an earlier row holds has an open name. -/
theorem second_begins {prm : RowParams} {src : Source} (names : SourceNames.Fns src) {pt : SourcePt}
    (plain : pt.caller = none)
    (next : ∀ f pi, src.fn? pt.fn = some f → posInfo f pt.pos = some pi →
      (pt.phase = afterPartMove ∧ ∃ m, partMove? pi.scope pi.stmt = some m) ∨
        (pt.phase = 1 ∧ pi.stmt.prod = "expr_stmt" ∧
          ∀ m, partMove? pi.scope pi.stmt = some m → m.stmt.prod = "expr_stmt")) (act : ActId) :
    Begins (fun r => r ≠ .binding act (hiddenName "result" pt.pos)) (sourceRowOf prm src posInfo pt act) := by
  unfold sourceRowOf
  cases hf : src.fn? pt.fn with
  | none =>
    simp only [sourceRowWith, plain, hf]
    exact begins_outside _
  | some f =>
    cases hi : posInfo f pt.pos with
    | none =>
      simp only [sourceRowWith, plain, hf, hi]
      exact begins_outside _
    | some pi =>
      have fine := next f pi hf hi
      have own : FnNames f := names f (List.mem_of_find?_eq_some hf)
      have hidden : ¬ OpenName (hiddenName "result" pt.pos) :=
        hidden_reserved (w := "#result") (by decide +kernel) (by decide +kernel) pt.pos
      obtain ⟨_, at_, eq⟩ := Option.map_eq_some_iff.mp hi
      have clean : pi.stmt.Clean := by
        rw [← eq]
        exact SourceNames.stmt (SourceNames.stmtAt own.body at_)
      have scopes : ScopePlain pi.scope := by
        rw [← eq]
        exact ScopeOf.plain (SourceNames.scopeAt own pt.pos)
      have apart : ∀ {scope : List (String × String)}, ScopePlain scope →
          ScopeAt (fun r => r ≠ .binding act (hiddenName "result" pt.pos)) act scope := by
        intro scope open_
        refine ⟨?_, fun _ h => nomatch h⟩
        intro y r found_ same
        cases same
        exact (open_.found found_).apart hidden (fun pre => absurd (show '#' :: 'a' :: 't' :: [] <+: _ from pre) (by
          unfold hiddenName
          rw [RootTypes.binder_chars, String.toList_append, show "#".toList = ['#'] by decide,
            show "result".toList = ['r', 'e', 's', 'u', 'l', 't'] by decide]
          simp)) rfl
      have counter : ∀ {s : Tree}, s.Clean →
          (Place.binding act (binderName ((bindsIn s 0).headD "") (pt.pos ++ [0]))).root ≠
            .binding act (hiddenName "result" pt.pos) := by
        intro s cleaned same
        have same : Root.binding act (binderName ((bindsIn s 0).headD "") (pt.pos ++ [0])) =
          .binding act (hiddenName "result" pt.pos) := same
        injection same with _ same
        refine hidden ?_
        rw [← same]
        exact binder_open (SourceNames.binder cleaned 0) _
      have phases : pt.phase = 11 ∨ pt.phase = 1 := fine.imp (·.1) (·.1)
      have zero : pt.phase ≠ 0 := by omega
      have stage : listStage? prm src pt.fn pi.stmt pt.phase = none := stage_none zero (by omega)
      cases moves : partMove? pi.scope pi.stmt with
      | none =>
        rcases fine with ⟨_, m, some_⟩ | ⟨one, kind, _⟩
        · rw [moves] at some_
          cases some_
        · simp only [sourceRowWith, plain, hf, hi, stage, moves]
          exact stmt_begins (.inr (.inl ⟨one, .inr kind⟩)) (apart scopes) (counter clean)
      | some m =>
        obtain ⟨cleaned, held, _, _⟩ := SourceNames.partMove_plain scopes clean moves
        simp only [sourceRowWith, plain, hf, hi, stage, moves, ite_eq_right zero]
        have evaluates : Evaluates (if pt.phase = afterPartMove then 0 else pt.phase)
            { pi with stmt := m.stmt, scope := m.names pt.pos ++ pi.scope } := by
          rcases fine with ⟨second, _⟩ | ⟨one, _, kind⟩
          · exact .inl (ite_eq_left second)
          · refine .inr (.inl ⟨(ite_eq_right ?_).trans one, .inr (kind m moves)⟩)
            rw [one]
            decide
        exact stmt_begins evaluates (apart ((SourceNames.heldNames held pt.pos).append scopes)) (counter cleaned)

private theorem list_taken {act : ActId} {pos : SPos} {is : List Nat} {copy : Nat → Option Bool}
    {k : List Held → Row P} (empty : Begins (fun r => r ≠ .binding act (hiddenName "result" pos)) (k [])) :
    Begins (fun r => r ≠ .binding act (hiddenName "result" pos))
      (takeHeld (is.map fun i => (listSlot act i, copy i)) k) := by
  cases is with
  | nil => exact empty
  | cons i is =>
    have apart : (listSlot act i).root ≠ .binding act (hiddenName "result" pos) := by
      intro eq
      have names : "#list" ++ toString i = hiddenName "result" pos := (Root.binding.inj eq).2
      have chars := congrArg String.toList names
      rw [hiddenName, binderName, String.toList_append, String.toList_append, String.toList_append] at chars
      exact absurd (congrArg (fun l => l[1]?) chars) (by change ¬ some 'l' = some 'r'; decide)
    simp only [List.map_cons, takeHeld, takeOne]
    split
    · exact apart
    · exact apart
    · exact True.intro

set_option maxHeartbeats 2000000 in
private theorem list_end {prm : RowParams} {src : Source} {pt : SourcePt} {act : ActId} {f : SourceFn}
    {pi : PosInfo} (kind : pi.stmt.prod = "return_stmt") (phase : pt.phase = 17) :
    Begins (fun r => r ≠ .binding act (hiddenName "result" pt.pos))
      (stmtRow (fun q _ => q) prm src posInfo pt act f pi) := by
  simp only [stmtRow, routeReturn, phase, kind]
  refine begins_ite begins_edge ?_
  refine list_taken (copy := prm.copyResult f) (is := List.range (pi.stmt.kids.filter (·.prod == "expr")).length) ?_
  repeat' first
    | with_reducible exact begins_outside _
    | with_reducible exact begins_finish _
    | with_reducible exact begins_edge
    | with_reducible refine begins_writes ?_
    | dsimp only
    | split

/-- After writing a list slot the row starts another expression in
the source scope, or takes the list slots themselves. -/
theorem listed_begins {prm : RowParams} {src : Source} {pt : SourcePt} {f : SourceFn} {pi : PosInfo}
    (names : FnNamesOf Unhashed f) (plain : pt.caller = none) (found : src.fn? pt.fn = some f)
    (info : posInfo f pt.pos = some pi) (kind : pi.stmt.prod = "return_stmt")
    (phase : pt.phase = 17 ∨ ∃ xs i, listStage? prm src pt.fn pi.stmt pt.phase = some (xs, i, false)) (act : ActId) :
    Begins (fun r => r ≠ .binding act (hiddenName "result" pt.pos)) (sourceRowOf prm src posInfo pt act) := by
  unfold sourceRowOf
  rcases phase with final | ⟨xs, i, stage⟩
  · have stage : listStage? prm src pt.fn pi.stmt pt.phase = none := stage_none (by omega) (by omega)
    cases moves : partMove? pi.scope pi.stmt with
    | none =>
      simp only [sourceRowWith, plain, found, info, stage, moves]
      exact list_end kind final
    | some m =>
      have carried : SourceStarts.Carries pi.scope pi.stmt m.stmt := .inr ⟨m, moves, rfl⟩
      simp only [sourceRowWith, plain, found, info, stage, moves, ite_eq_right (show pt.phase ≠ 0 by omega),
        ite_eq_right (show pt.phase ≠ afterPartMove by unfold afterPartMove; omega)]
      exact list_end (carried.prod.trans kind) final
  · simp only [sourceRowWith, plain, found, info, stage]
    refine begins_list ?_ (fun bad => nomatch bad)
    obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp info
    refine ⟨?_, fun _ h => nomatch h⟩
    intro y r lookup same
    cases same
    rw [← eq] at lookup
    exact hidden_hashed "result" pt.pos ((SourceNames.scopeAt names pt.pos).lookup lookup)

end FirstReads
end DescribeProof
end Kernel

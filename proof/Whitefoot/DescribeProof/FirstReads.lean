import Whitefoot.SourceNames
import Whitefoot.SourceArguments
import Whitefoot.SyntaxProof.Compose
import Whitefoot.DescribeProof.Others

/-!
# The first access of a call's row (part L8)

`hiddenSlots` lists the slot of a call's result where a row begins by taking
it. The row of a member run in order is its statement's, which evaluates the
arguments of a call: it begins at a binding in scope, or at none, and no
binding in scope is a hidden one, since `#` begins no token [FORM-3]. So such
a row lists no slot, as a site's own row does (`member_begins`).

- `Tree.Every`, of the names that do not begin with `#`, holds of the
  declarations a record derives (`reads_unhashed`).
- `Begins` says of a row's first access that its root satisfies a condition,
  which the rows that evaluate operands keep (`begins_call`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over the source's rows.
-/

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
  obtain ⟨kind, bs, tree, toks, derived, item, hitem, hmem⟩ := reads.derived d hd
  have whole : tree.Every Unhashed := by
    obtain ⟨hall, hflat, hder⟩ := RenderInv.judgeRecord_derived derived
    obtain ⟨_, htt⟩ := (recognitionExact _ toks).1 (RenderInv.start_isSome kind) tree hder
    intro x hx
    refine shaped_unhashed (RenderInv.judged_tokens lexShaped hall x ?_).1
    rw [hflat, ← htt]
    exact hx
  exact SourceNames.readFn_names (SourceNames.kid (SourceNames.kid whole hitem) hmem)

/-! ## The first access of a row -/

variable {P : Type} {N : Root → Prop}

/-- The first access of a row is at a root of `N`, where it makes one. A row
that begins with a write, or evaluates nothing, satisfies it. -/
def Begins (N : Root → Prop) : Row P → Prop
  | .read p _ => N p.root
  | .consume p _ _ => N p.root
  | _ => True

/-- Each place a held value names is at a root of `N`. -/
private def At (N : Root → Prop) (h : Held) : Prop := ∀ p ∈ h.places, N p.root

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
    At N (.range b ((es.drop i).take j) ks) := by
  intro p hp
  rcases range_places.mp hp with hp | hp
  · exact h p (range_places.mpr (.inl (List.mem_of_mem_drop (List.mem_of_mem_take hp))))
  · exact h p (range_places.mpr (.inr hp))

private theorem slots_at {q : Place} (h : N q.root) (sub : Subscript) (hd cap : Nat) (offs : List Nat) :
    At N (.range q.run (slotPlaces sub q hd cap offs)) := by
  intro p hp
  rcases range_places.mp hp with hp | rfl | hp
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    exact h
  · exact h
  · cases hp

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

private theorem begins_base {held : Bool} {p : Place} {k : Held → Row P} (hp : N p.root)
    (hk : ∀ h : Held, At N h → Begins N (k h)) : Begins N (withRunBase held p k) := by
  cases held with
  | true => exact hp
  | false => exact hk _ (ref_at hp)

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
      | exact hk _ (slots_at hq _ _ _ _)
      | exact hq
      | split

private theorem begins_count {k : Held → Row P} (hk : ∀ h : Held, At N h → Begins N (k h)) (h : Held) :
    Begins N (withCount k h) := by
  simp only [withCount]
  split
  · exact hk _ (owned_at _)
  · exact begins_outside _

/-- Each binding a scope gives is, of the activation `act`, at a root of `N`. -/
def ScopeAt (N : Root → Prop) (act : ActId) (scope : List (String × String)) : Prop :=
  ∀ x r, List.lookup x scope = some r → N (.binding act r)

private theorem begins_operands (prm : RowParams) (src : Source) (act : ActId) {scope : List (String × String)}
    (hs : ScopeAt N act scope) (fuel : Nat) :
    (∀ n (k : Held → Row P), (∀ h : Held, At N h → Begins N (k h)) →
      Begins N (withAtom prm src act scope fuel n k)) ∧
    (∀ n (k : Place → Row P), (∀ q : Place, N q.root → Begins N (k q)) →
      Begins N (withPlace prm src act scope fuel n k)) ∧
    (∀ (p : Place) ss (k : Place → Row P), N p.root → (∀ q : Place, N q.root → Begins N (k q)) →
      Begins N (withSteps prm src act scope fuel p ss k)) ∧
    (∀ r (k : Held → Row P), (∀ h : Held, At N h → Begins N (k h)) →
      Begins N (withRunOf prm src act scope fuel r k)) ∧
    (∀ (h : Held) s ss (k : Place → Row P), At N h → (∀ q : Place, N q.root → Begins N (k q)) →
      Begins N (withRangeStep prm src act scope fuel h s ss k)) ∧
    (∀ (h : Held) ss (k : Place → Row P), At N h → (∀ q : Place, N q.root → Begins N (k q)) →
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
      · exact place _ _ fun q hq => hq
      · rename_i p _
        cases runBorrow? p with
        | none =>
          dsimp only
          repeat' first
            | exact begins_outside _
            | exact place _ _ fun q hq => hk _ (ref_at hq)
            | exact place _ _ fun q hq => hq
            | split
        | some r => exact runOf _ _ hk
      · repeat' first
          | exact begins_outside _
          | exact place _ _ fun q hq => hk _ (owned_at _)
          | exact place _ _ fun q hq => hq
          | exact runOf _ _ fun h _ => begins_count hk h
          | split
      · exact begins_outside _
    · intro n k hk
      rw [withPlace]
      split
      · split
        · exact steps _ _ _ (hs _ _ (by assumption)) hk
        · exact begins_outside _
      · exact begins_outside _
    · intro p ss k hp hk
      cases ss with
      | nil =>
        rw [withSteps]
        exact hk p hp
      | cons s rest =>
        simp only [withSteps, withSlot]
        repeat' first
          | exact begins_outside _
          | exact hp
          | exact steps _ _ _ hp hk
          | exact range _ _ _ _ (ref_at hp) hk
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
          | exact steps _ _ _ (deref_at (by assumption) hh) hk
          | (apply atom; intro _ _)
          | split

private theorem begins_atoms {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)}
    (hs : ScopeAt N act scope) {fuel : Nat} : ∀ {ns : List Tree} {k : List Held → Row P},
    (∀ vs, Begins N (k vs)) → Begins N (withAtoms prm src act scope fuel ns k)
  | [], k, hk => by
    rw [withAtoms]
    exact hk []
  | n :: ns, k, hk => by
    rw [withAtoms]
    exact (begins_operands prm src act hs fuel).1 n _ fun v _ => begins_atoms hs fun vs => hk (v :: vs)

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
    {caller : ActId} (member : pt.caller = some caller) (entry : pt.phase = 0) (act : ActId) (x : String)
    (pos : SPos) : Begins (fun r => r ≠ .binding caller (hiddenName x pos)) (Code.rowAt c pt act : Row SourcePt) := by
  have plain : pt.returnsMember = false := by
    simp [SourcePt.returnsMember, entry, memberReturnPhase, discardPhase]
  show Begins _ (c.rowAt pt act)
  unfold SiteCode.rowAt
  split
  · unfold sourceRowOf sourceRowWith
    rw [member]
    exact begins_outside _
  · rw [member]
    simp only [plain, Bool.false_eq_true, ↓reduceIte]
    unfold memberCallRow
    split
    · exact begins_outside _
    · rename_i pi found
      obtain ⟨f, hf, info⟩ := Option.bind_eq_some_iff.mp found
      have scope : ScopeAt (fun r => r ≠ .binding caller (hiddenName x pos)) caller pi.scope := by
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

end FirstReads
end DescribeProof
end Kernel

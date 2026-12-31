module

public import Whitefoot.DescribeProof.Expressions.LengthWalks
public import Whitefoot.DescribeProof.Expressions.PlacePremises
public import Whitefoot.DescribeProof.Expressions.EdgeTypes
public import Whitefoot.DescribeProof.Expressions.MeasureActs
public import Whitefoot.DescribeProof.Forms.ReferencesHome
public import Whitefoot.DescribeProof.WaysKept.CallActs
public import Whitefoot.DescribeProof.Expressions.RunParts
public import Whitefoot.DescribeProof.PassedLive
public import Whitefoot.DescribeProof.HeldReferences.Read

/-!
# The two producers of a length operand (#2272)

A length of a whole binding reads its version, including when the read
reuses a value node. A temporary has its own extent at formation.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.Extend StateProof.ValueActs

variable {σ : StateSetting} {st : State σ} {a b : ArrivalAt σ}
  {prior out : SValuation → Prop} {name ref root : String} {w : SValuation}

/-- A whole binding's read has the count of its source version.
This applies to aliases too, without assuming a subsequent use. -/
theorem read_counted (laws : StateLaws σ) (well : st.WellFormed = true)
    (own : st.formal? root = none) (counts : StoreCounts a.store)
    (formed : (Act.read ref root [] : Act σ).formedIn st = true)
    (taken : ActsTaken σ st [.read ref root []] a b prior out) (holds : out w)
    {h : Held} (value : contentIn (evalAll σ w (st.perform (.read ref root [])))
      ((st.perform (.read ref root [])).canon ref) = some h) : h.counted := by
  obtain ⟨v, batch, _, cover, fresh, _, output⟩ := from_one taken w holds
  obtain ⟨ver, _, atRoot, _⟩ := PassedLive.read_version formed
  have wf := wellFormed_iff.1 well
  obtain ⟨quiet, next⟩ := perform_quiet laws wf _ formed rfl
  have held := PassedLive.read_heldBy laws wf formed own atRoot
  have content := held.content next.wellFormed value
  have has := has_of_isVer (root_isVer wf atRoot)
  rw [HeldReferences.content_kept well next.wellFormed quiet.adds.nodes output.1 has,
    evalAll_supply v st batch fresh] at content
  have mem : (root, ver) ∈ st.roots := StateProof.mem_of_lookup st.roots atRoot
  obtain ⟨p, place, _⟩ := cover.2.2.2.1 _ mem
  exact counts p _ ((HeldReferences.ordinary_held cover mem own place).1.trans content)

/-- Counts survive evaluation even if a binding disappears. -/
theorem StoreCounts.operands {acts : List (Act σ)} (counts : StoreCounts a.store)
    (taken : ActsTaken σ st acts a b prior out) (operands : Formed.OperandActs acts)
    (admitted : ∃ u, out u ∧ CoversUnder σ (st.applyAll acts) b u) : StoreCounts b.store := by
  intro p h got
  cases h with
  | owned | ref => trivial
  | range => exact counts p _ (eaten_references taken operands admitted p _ got rfl)

theorem StoreCounts.of_roots {s : Store}
    (roots : ∀ r h, s.root? r = some h → h.counted) : StoreCounts s := by
  rintro ⟨q, path⟩ g got
  cases path with
  | nil => exact roots q g got
  | cons i rest =>
    cases val : s.root? q with
    | none => simp [Store.get?, val] at got
    | some x =>
      cases x with
      | ref | range => simp [Store.get?, val] at got
      | owned =>
        simp only [Store.get?, val] at got
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 got
        trivial

/-- A partial write rebuilds an owned root. Only a whole-root write
can add a range to the store. -/
theorem StoreCounts.setRoot {s : Store} (counts : StoreCounts s) {r : Root} {h : Option Held}
    (new : ∀ g, h = some g → g.counted) : StoreCounts (s.setRoot r h) := by
  apply StoreCounts.of_roots
  intro q g got
  by_cases eq : q = r
  · subst q
    rw [Store.root?_setRoot_self] at got
    exact new g got
  · rw [Store.root?_setRoot_other _ _ eq] at got
    exact counts ⟨q, []⟩ g got

theorem StoreCounts.put {s t : Store} (counts : StoreCounts s) {p : Place} {h : Option Held}
    (put : s.put p h = some t) (new : ∀ g, h = some g → g.counted) : StoreCounts t := by
  obtain ⟨r, path⟩ := p
  cases path with
  | nil =>
    change some (s.setRoot r h) = some t at put
    cases put
    exact counts.setRoot new
  | cons i rest =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := StateProof.put_part put
    apply counts.setRoot
    intro _ eq
    cases eq
    trivial

/-- The canonical operand at the write is evaluated before supplying
the fresh names of this act. In particular a copied range keeps its count. -/
theorem StoreCounts.bind (counts : StoreCounts a.store) {act : Act σ} {x : String}
    (kind : (∃ y r ver, act = .declare y r x ver) ∨
      (∃ r path ver, act = .write r path (.value x) ver) ∨
      (∃ ref path ver, act = .through ref path (.value x) ver))
    (source : ∀ v, prior v → CoversUnder σ st a v → ∀ h,
      contentIn (evalAll σ v st) (st.canon x) = some h → h.counted)
    (taken : ActsTaken σ st [act] a b prior out) (holds : out w) : StoreCounts b.store := by
  obtain ⟨v, batch, given, cover, fresh, step, _⟩ := from_one taken w holds
  have new : ∀ h, contentIn (evalAll σ (v.supply batch) st) (st.canon x) = some h → h.counted := by
    intro h eq
    rw [evalAll_supply v st batch fresh] at eq
    exact source v given cover h eq
  rcases kind with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · obtain ⟨_, _, put, _⟩ := step
    exact counts.put put new
  · obtain ⟨_, _, _, _, gives, put, _⟩ := step
    exact counts.put put fun h eq => new h (gives.1.symm.trans eq)
  · obtain ⟨_, _, _, _, _, _, _, _, gives, put, _⟩ := step
    exact counts.put put fun h eq => new h (gives.1.symm.trans eq)

/-- A segment of generated code preserves counts whenever its output
has an actual covered valuation. This condition does not require a
future act to execute. -/
def KeepsCounts (st : State σ) (acts : List (Act σ)) : Prop :=
  ∀ ⦃a b : ArrivalAt σ⦄ ⦃prior out : SValuation → Prop⦄,
    ActsTaken σ st acts a b prior out → (∃ v, out v ∧ CoversUnder σ (st.applyAll acts) b v) →
    StoreCounts a.store → StoreCounts b.store

theorem KeepsCounts.operands {acts : List (Act σ)} (ops : Formed.OperandActs acts) :
    KeepsCounts st acts := by
  intro _ _ _ _ taken admitted counts
  exact counts.operands taken ops admitted

theorem KeepsCounts.append {xs ys : List (Act σ)} (first : KeepsCounts st xs)
    (second : KeepsCounts (st.applyAll xs) ys) : KeepsCounts st (xs ++ ys) := by
  intro _ _ _ _ taken admitted counts
  obtain ⟨_, _, left, right⟩ := taken_split xs taken
  rw [State.applyAll_append] at admitted
  exact second right admitted (first left (acts_back right admitted).1 counts)

/-- Only the operand placed in a new binding needs a count. A reference
used inside its evaluation need not remain valid at the declaration. -/
def OperandCount (st : State σ) (acts : List (Act σ)) (x : String) : Prop :=
  ∀ ⦃a b : ArrivalAt σ⦄ ⦃prior out : SValuation → Prop⦄, StoreCounts a.store →
    ActsTaken σ st acts a b prior out → ∀ w, out w → CoversUnder σ (st.applyAll acts) b w →
    ∀ h, contentIn (evalAll σ w (st.applyAll acts)) ((st.applyAll acts).canon x) = some h → h.counted

theorem OperandCount.bind {acts : List (Act σ)} {x : String} (source : OperandCount st acts x)
    (ops : Formed.OperandActs acts) (y r ver : String) :
    KeepsCounts st (acts ++ [.declare y r x ver]) := by
  intro a b prior out taken admitted counts
  obtain ⟨mid, vals, read, bind⟩ := taken_split acts taken
  rw [State.applyAll_append] at admitted
  have before := counts.operands read ops (acts_back bind admitted).1
  obtain ⟨w, holds, _⟩ := admitted
  exact before.bind (x := x) (.inl ⟨y, r, ver, rfl⟩) (source counts read) bind holds

theorem OperandCount.after {xs ys : List (Act σ)} {x : String}
    (last : OperandCount (st.applyAll xs) ys x) (first : KeepsCounts st xs) :
    OperandCount st (xs ++ ys) x := by
  intro a b prior out counts taken w holds cover h value
  obtain ⟨_, _, left, right⟩ := taken_split xs taken
  rw [State.applyAll_append] at cover value
  exact last (first left (acts_back right ⟨w, holds, cover⟩).1 counts) right w holds cover h value

theorem OperandCount.run (laws : StateLaws σ) (well : st.WellFormed = true)
    {rd : ActReads σ} {fuel : Nat} {e : Tree} {acts : List (Act σ)} {run : RunBorrow} {made : RunSource}
    (found : runActs rd name fuel run e = some (acts, made)) (formed : st.actsFormed acts = true) :
    OperandCount st acts name := by
  intro a b prior out _ taken w holds _ h value
  exact runActs_counted (rest := []) (a := a) (b := b) (held := prior) (out := out) (w := w)
    laws found well (by simpa using formed) (by simpa using taken) holds (by simpa using value)

theorem OperandCount.entries (laws : StateLaws σ) (well : st.WellFormed = true)
    {len map set : String} {ty : σ.Ty} {e : Term}
    (formed : (Act.entries name len map set ty e).formedIn st = true) :
    OperandCount st [.entries name len map set ty e] name := by
  intro a b prior out _ taken w holds _ h value
  have after := ((transfersExtend σ (fun _ _ => false) laws).2.1 st _ well formed).2
  obtain ⟨val, g, content, counted⟩ := counted_output taken
    (fun _ step => counted_entries laws formed step after) holds
  change contentIn (evalAll σ w (st.perform (.entries name len map set ty e)))
    ((st.perform (.entries name len map set ty e)).canon name) = some h at value
  rw [canon_of_has after (has_of_isVal val), content] at value
  cases value
  exact counted

/-- Any capture of a range formed from a root is counted by its own
extent, whether endpoints or a descriptor gave it. -/
theorem OperandCount.ranged (laws : StateLaws σ) (well : st.WellFormed = true)
    {len root : String} {path : SPath} {sel : Capture} {ty : σ.Ty} {e : Term}
    (formed : (Act.formRange name len root path ty sel e).formedIn st = true) :
    OperandCount st [.formRange name len root path ty sel e] name := by
  intro a b prior out _ taken w holds _ h value
  have after := ((transfersExtend σ (fun _ _ => false) laws).2.1 st _ well formed).2
  obtain ⟨val, g, content, counted⟩ := counted_output taken
    (fun _ step => counted_formRange laws formed step after) holds
  change contentIn (evalAll σ w (st.perform (.formRange name len root path ty sel e)))
    ((st.perform (.formRange name len root path ty sel e)).canon name) = some h at value
  rw [canon_of_has after (has_of_isVal val), content] at value
  cases value
  exact counted

/-- A staged copy can become the source of a later length read in
the same transfer. Recover its count at the read, before declaration. -/
theorem OperandCount.copy (laws : StateLaws σ) (well : st.WellFormed = true)
    (own : st.formal? root = none) (formed : (Act.read ref root [] : Act σ).formedIn st = true) :
    OperandCount st [.read ref root []] ref := by
  intro _ _ _ _ counts taken _ holds _ _ value
  exact read_counted laws well own counts formed taken holds value

/-- A through read supplies the actual store lookup, even if the act
reuses a canonical node. Use the declaration's value check at this cut. -/
theorem OperandCount.through {path : SPath}
    (reads : (st.perform (.readThrough name ref path)).readsVal name = true) :
    OperandCount st [.readThrough name ref path] name := by
  intro a b prior out counts taken w holds _ h value
  obtain ⟨_, _, _, _, _, step, output⟩ := from_one taken w holds
  obtain ⟨_, _, _, _, p, g, _, _, stored, named, _⟩ := step
  have same := named.symm.trans ((output.2 _ reads).trans value)
  cases same
  exact counts p _ stored

section Prefix

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {past : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {start : State (R.setting src)} {entry : ArrivalAt (R.setting src)}
  {inputs : SValuation → Prop}

/-- A continuation changes history, while the arguments preceding the call
can already have consumed bindings. Recover the actual argument valuation. -/
theorem edge_counts (reads : R.Reads src) (counts : StoreCounts m.store)
    (origin : EdgeFrom R src m past s f start entry inputs) (admitted : ∃ u, inputs u) :
    StoreCounts entry.store := by
  cases origin with
  | point => exact counts
  | called _ _ _ _ _ _ _ _ _ _ _ into _ _ taken _ _ _ =>
    obtain ⟨_, fromCall⟩ := admitted
    obtain ⟨v, held, covers, _⟩ := fromCall.1
    have kept := StoreCounts.operands counts taken (WaysKept.call_operands reads into).operands ⟨v, held, covers⟩
    exact kept

end Prefix

end DescribeProof
end Kernel

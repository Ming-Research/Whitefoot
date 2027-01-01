module

public import Whitefoot.Sharing
public import Whitefoot.Statements
public import Whitefoot.Rearrange

/-!
# The statements of part L12

The sentences of chapter 12 that state a consequence, each a closed `Prop`
of part L12, and the definitions they are stated
over. The judgments of `Permission.lean` and `Sharing.lean` reach the machine
through three parameters that other parts give once they exist: the view of
each overlap site (part L2's construct table), which concrete places a view's
place stands for (`Denotes`, parts L4 and L6), and the one derivation
(`Judges`, part L9).

A premise another part gives is stated of the execution at hand: of its
trace, or of a machine it passes through and the step it takes there
(`PassesThrough`, `StepTaken`), never of every store or of every machine the
code may reach. Part L4 gives its facts of a step only where the trace before
it has no race, so part L14 composes the parts by one induction on the
execution: no race in the first n steps gives the facts of step n + 1, these
give this part's premises of the first n + 1 steps, and those give no race in
them (`racesExcluded`, `SafetyProof.lean`). The statements that a taken
execution gives the in-order result compare two choices, so they take the
members' premises at every execution of the same choice and of a smaller one
(`ChoiceFaithful`); that induction uses none of them. `CellsAccumulate` is
the one fact of the code: it runs a member alone, apart from any execution. `ObligationsSound` also runs a member alone, but
only from a site the execution at hand passed, so it too is a premise of the
first n steps. `research/investigations/spec-redesign/LEAN-L12.md`
names the part that gives each premise, and `LEAN-L12-PROOF.md` the instance
that showed each one needed.
-/

@[expose] public section


namespace Kernel

/-- Every handle delivered at execution end, once per occurrence in result order. -/
def returnedHandles (ending : Option (List Held)) : List ObjId :=
  (ending.getD []).flatMap Held.handleList

@[simp] theorem returnedHandles_none : returnedHandles none = [] := rfl

theorem returnedHandles_owned (vs : List Owned) :
    returnedHandles (some (vs.map Held.owned)) = vs.flatMap Owned.handles := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [returnedHandles, Option.getD_some, List.map_cons, List.flatMap_cons,
      Held.handleList] at ih ⊢
    rw [ih]

/-- The environment that overlaps nothing, with everything else of `env`. -/
def Env.inOrder (env : Env) : Env :=
  { env with overlap := fun _ _ => false }

/-- No step of any strand meets exhaustion: the resources an implementation
spends on overlapping are outside the source execution [SCOPE-3]. -/
def NoExhaustion (env : Env) : Prop :=
  ∀ s n, env.exhaust s n = false

/-- Origin `x` executes for member `k` of a site: the member's origin is `x`
or a prefix of it. -/
def MemberOf {P : Type} (m : Machine P) (x : StrandId) (k : MemberKey) : Prop :=
  ∃ y, y <+: x ∧ (y, k) ∈ m.members

/-- Origins `x` and `y` execute for different members of one site whose
permission was taken. -/
def Apart {P : Type} (m : Machine P) (x y : StrandId) : Prop :=
  ∃ k k', MemberOf m x k ∧ MemberOf m y k' ∧ k.taken = true ∧ k'.taken = true ∧
    k.origin = k'.origin ∧ k.site = k'.site ∧ k.index ≠ k'.index

/-- Every member of a site whose permission was taken has completed: each is
a strand of the machine, which has completed. -/
def MembersComplete {P : Type} (m : Machine P) : Prop :=
  ∀ (y : StrandId) (k : MemberKey), (y, k) ∈ m.members → k.taken = true →
    ∃ st, m.strand? y = some st ∧ st.completed = true

/-- The host has terminated the execution: its trace holds the termination's
event [HOST-2]. The termination takes the place in the order of host effects
that follows a count of them (`Inputs.termination`), while a taken site's
members take their steps in any interleaving, so it may fall after a host
effect of a member that an earlier member, which it cuts short, comes before
in order. No execution that overlaps nothing, under an environment that
reorders only members' places and keeps the termination, then ends with the
same history. It may also fall after every member completed and before the
starter's join, where the stores differ as they do when another strand ends
the execution there (`Machine.Settled`). The statements that start from an execution of the
permitted choice (`PermissionKeepsInOrder` (b), `HostEffectsFollowSharedState`,
`NonCompletingIteration`, and the pieces of their simulation) speak of one the host has not terminated;
`Fixtures/ConcurrencyCounterexamples.lean` shows both cases. What overlap
permission promises of an execution the host terminates is
`TerminatedFollowsInOrder`'s. -/
def HostTerminated {P : Type} (m : Machine P) : Prop :=
  ∃ e ∈ m.trace.toList, ∃ status, e.kind = .hostTermination status

/-- Every member an execution that overlaps nothing reached has returned: no
frame of any strand executes for one. -/
def MembersReturned {P : Type} (m : Machine P) : Prop :=
  ∀ st ∈ m.strands, ∀ f ∈ st.frames, ∀ (y : StrandId) (k : MemberKey),
    (y, k) ∈ m.members → ¬ y <+: f.origin

/-- The view of each overlap site, by the origin that reaches it and how many
sites that origin reached before; part L2 gives it from the construct-table
rows of the program. -/
abbrev Views (Q : Type) := StrandId → Nat → SiteView Q

/-- What the places of a view stand for: `place k q x` holds of the places `x`
that place `q` of member `k`'s view stands for, and `words k q w` of the
descriptor words `w` that say which places those are, such as the `head` and
`cap` of the ring that holds `r[i]` (`StepR.positionWords`). An access at a
place reads its words first and no row names them [EFF-2]. The two are apart
because separate places may be found through one word: `r[0]` and `r[1]`
through the one `head`. A member may read the words of one place at several
values of its offsets, and `found k q x w` says that one such reading found
place `x` through word `w`. As a function it is `place`. -/
structure PlaceReading (Q : Type) where
  place : Nat → Q → Place → Prop
  words : Nat → Q → Place → Prop
  found : Nat → Q → Place → Place → Prop

instance {Q : Type} : CoeFun (PlaceReading Q) fun _ => Nat → Q → Place → Prop := ⟨PlaceReading.place⟩

/-- Which concrete places a view's place stands for, at a site and for one
of its members by its place among them. `den o n k p x` holds of the places
`x` that member `k` may reach at the view place `p` when it runs alone from
its launch [PAR-1]. For a member that is a call, `p` is a path of the call's
row, read in the launch's store with a last `next` or `last` as every slot
the call's steps may reach there (`launchDenotes`), since those steps move
what `p` names; read in the store before each access instead, what the
judgment separates may be one slot (`Fixtures/LaunchPlaces.lean`).
`(den o n).words k p` are the position words, read in the same store. -/
abbrev Denotes (Q : Type) := StrandId → Nat → PlaceReading Q

/-- Machine `m₀` is one that an execution under `env` reaching `m` passes
through: the execution reaches `m₀` from the start and `m` from `m₀`. -/
def PassesThrough {C P : Type} [Code C P] (c : C) (env : Env) (m m₀ : Machine P) : Prop :=
  Reaches c env (Machine.start c) m₀ ∧ Reaches c env m₀ m

/-- Strand `s` takes a step at machine `m₀` of an execution under `env`
reaching `m`: the execution passes through `m₀`, then takes that step, then
reaches `m`. -/
def StepTaken {C P : Type} [Code C P] (c : C) (env : Env) (m m₀ : Machine P) (s : StrandId) : Prop :=
  Reaches c env (Machine.start c) m₀ ∧ ∃ m₁, stepBy c env m₀ s = some m₁ ∧ Reaches c env m₁ m

-- spec LEAD.overlap-permission 067873b7dc8e1da2
-- spec PAR-1 900d25299ffe4cf7
/-- The implementation's choice is permitted: it takes only sites whose
members the judgment permits to overlap. Whether, where and how far it
overlaps is otherwise free; the choice that overlaps nothing is permitted
whatever the judgment says. -/
def PermittedChoice {Q : Type} (J : Judges Q) (V : Views Q) (env : Env) : Prop :=
  ∀ o n, env.overlap o n = true → (V o n).permits J = true

-- spec PAR-1 740f48ce4e640be2
/-- The one derivation is sound: an obligation it proves holds of the places
its places stand for, at any two distinct members of a site; one it proves
with the relations of a certificate's steps holds where the first place is
the lower iteration's, since the certificate's first name stands for that
iteration [PAR-3]. Those are the
places each of the two may reach when run alone from the launch (`Denotes`),
all the places of a call member read in the launch's store. Where one member executed
overlapped lies inside another, both sites are taken: the inner one is
launched where the members before the enclosing one may not have run, and the
enclosing one's accesses include those its inner members make where the
members before them may not have run. The places of both are reached so, so
what is proved at either rests on no fact of a member before one the access
lies in [PAR-1]; `ObligationsSound` covers an inner member's accesses by
each enclosing view. Proved with the
relations of a certificate's steps, it is taken only at the site of a loop
that carries the certificate, and only for the relations that loop's own
step judgment gives its steps [PRF-1]. A filling whose step judgment is part
L10's `StepJudge.at` the loop's state after its endpoints are evaluated
gives only relations that hold there (`StepsHoldInEnteringState`), so a
derivation sound with premises that hold meets it. Two places held apart may
meet in the value of one frozen object, which both members only read
(`Place.clashes`) [SHARE-1]. -/
def SeparationSound {Q : Type} (J : Judges Q) (V : Views Q) (den : Denotes Q) : Prop :=
  ∀ o n k k' p q x y, k ≠ k' → den o n k p x → den o n k' q y →
    (J.separate p q = .proved ∨
      k < k' ∧ ∃ l b rels, V o n = .certified l ∧ judgeProofSteps (J.steps l) b l.steps = .ok rels ∧
        J.separateWith rels p q = .proved) →
    x.clashes y = false

/-- Compare a positioning word against a different member's listed write
in either certificate order, and against what the same walk found. The latter
comparison supports two uses of one accumulating cell [PAR-4]. -/
def PositionReadsRespect (clear : Place → Place → Prop) {Q : Type} (J : Judges Q) (V : Views Q) (den : Denotes Q) : Prop :=
  (∀ o n k k' p q w y, k ≠ k' → (den o n).words k p w → den o n k' q y →
    (∃ v ∈ ((V o n).member k').accesses, v.own = false ∧ v.place = some q ∧ v.use.writes = true) →
    (J.separate p q = .proved ∨
      ∃ l b rels, V o n = .certified l ∧ judgeProofSteps (J.steps l) b l.steps = .ok rels ∧
        J.separateWith rels p q = .proved ∧ J.separateWith rels q p = .proved) →
    clear w y) ∧
  ∀ o n k p x w, (den o n).found k p x w → clear x w

/-- These comparisons allow overlap only inside frozen storage. At a
physical write the writer has an ordinary root. A scalar accumulation
cell is a binding, and element cells supply strict separation directly. -/
def PositionReadsApart {Q : Type} (J : Judges Q) (V : Views Q) (den : Denotes Q) : Prop :=
  PositionReadsRespect (fun x y => x.clashes y = false) J V den

theorem PositionReadsApart.of_strict {Q : Type} {J : Judges Q} {V : Views Q} {den : Denotes Q}
    (strict : PositionReadsRespect (fun x y => x.overlaps y = false) J V den) :
    PositionReadsApart J V den := by
  constructor
  · intro o n i j p q w y ne words stands writes sep
    change (w.overlaps y && !w.root.isFrozen) = false
    have h : w.overlaps y = false := strict.1 o n i j p q w y ne words stands writes sep
    rw [h, Bool.false_and]
  · intro o n i p x w found
    change (x.overlaps w && !x.root.isFrozen) = false
    have h : x.overlaps w = false := strict.2 o n i p x w found
    rw [h, Bool.false_and]

/-- Storage member `y` owns: a binding of an activation that an origin under
`y` began, or the root of an object that such an origin created. A member's
copy of a cell is a binding new to that member [WAIT-2], and storage that an
iteration creates is its own [PAR-2]. -/
def ownRootB (y : StrandId) : Root → Bool
  | .binding (o, _) _ | .state (o, _) | .frozen (o, _) | .word (o, _) => y.isPrefixOf o
  | .constant _ => false

def OwnRoot (y : StrandId) (r : Root) : Prop := ownRootB y r = true

/-- Roots at which every admitted program access is a read [EXEC-2].
Object creation and the machine's final release are separate events. -/
def Root.immutableB : Root → Bool
  | .constant _ | .frozen _ => true
  | .binding _ _ | .state _ | .word _ => false

theorem Root.immutableB_iff (r : Root) :
    r.immutableB = true ↔ ∀ (a : Access) (holding : List ObjId),
      a.place.root = r → a.admitted holding = true → a.writes = false := by
  constructor
  · intro immutable a holding root admitted
    unfold Access.admitted at admitted
    rw [root] at admitted
    have read : a.kind = .read := by
      cases r <;> simp [Root.immutableB] at immutable <;> exact eq_of_beq admitted
    simp [Access.writes, read]
  · intro reads
    cases r with
    | constant | frozen => rfl
    | binding act name =>
      have bad : true = false := reads { kind := .write, place := ⟨.binding act name, []⟩ } [] rfl rfl
      contradiction
    | state o =>
      have bad : true = false := reads { kind := .write, place := ⟨.state o, []⟩ } [o] rfl
        (by simp [Access.admitted])
      contradiction
    | word o =>
      have bad : true = false := reads { kind := .write, place := ⟨.word o, []⟩, claim := true } [] rfl rfl
      contradiction

/-- Whether access `u` of member `k`'s view covers access `a` of the machine,
the view's places read by `R`: `u` is not of the member's own storage, it
writes where `a` consumes or writes, and its place is unresolved, or stands
for a place that covers `a`'s, or `a` only reads and is of a word that says
where that place is [EXEC-5]. A row that names `r[i]` says nothing of the
ring's `head`, which finding the element reads [EFF-2]; a write of `head`,
and a read of `len`, are no such reads. A use of an accumulated cell counts a
word only where a reading found a place of the cell through it. -/
def FootAccess.Covers {Q : Type} (u : FootAccess Q) (R : PlaceReading Q) (k : Nat) (a : Access) : Prop :=
  u.own = false ∧ (a.writes = true → u.use.writes = true) ∧
    (u.place = none ∨ (∃ q x, u.place = some q ∧ R k q x ∧ x.covers a.place = true) ∨
      a.writes = false ∧ ∃ q w, u.place = some q ∧ R.words k q w ∧ w.covers a.place = true ∧
        (u.use.cell? = none ∨ ∃ x, R k q x ∧ R.found k q x w))

/-- Private storage belongs to the accessing member. No member of the site
owns an external root, even for an unresolved path [PAR-1]. At an immutable
external root only reads are covered, with no view entry needed [EFF-2].
Elsewhere a non-private access of the view must cover the access. -/
def AccessCovered {P Q : Type} (V : Views Q) (den : Denotes Q) (m : Machine P) (y : StrandId)
    (k : MemberKey) (a : Access) : Prop :=
  OwnRoot y a.place.root ∨
    (∀ (y' : StrandId) (k' : MemberKey), (y', k') ∈ m.members → k'.origin = k.origin →
      k'.site = k.site → ¬ OwnRoot y' a.place.root) ∧
    if a.place.root.immutableB then a.writes = false else
      ∃ u ∈ ((V k.origin k.site).member k.index).accesses, u.Covers (den k.origin k.site) k.index a

/-- A covered write outside the member cannot be at an immutable root,
even when a write of the view has an unresolved place. -/
theorem AccessCovered.notImmutable {P Q : Type} {V : Views Q} {den : Denotes Q} {m : Machine P} {y : StrandId}
    {k : MemberKey} {a : Access} (h : AccessCovered V den m y k a) (outside : ¬ OwnRoot y a.place.root)
    (writes : a.writes = true) : a.place.root.immutableB = false := by
  have cover := (h.resolve_left outside).2
  cases imm : a.place.root.immutableB with
  | false => rfl
  | true => simp [imm, writes] at cover

/-- Recover the view entry for an external access once a write at the
same root has ruled out the immutable case. -/
theorem AccessCovered.listed {P Q : Type} {V : Views Q} {den : Denotes Q} {m : Machine P} {y : StrandId}
    {k : MemberKey} {a : Access} (h : AccessCovered V den m y k a) (outside : ¬ OwnRoot y a.place.root)
    (writable : a.place.root.immutableB = false) :
    ∃ u ∈ ((V k.origin k.site).member k.index).accesses, u.Covers (den k.origin k.site) k.index a := by
  simpa only [writable, Bool.false_eq_true, ↓reduceIte] using (h.resolve_left outside).2

/-- A write outside the member requires a listed write, never a read of a
position word. -/
theorem AccessCovered.ofWrite {P Q : Type} {V : Views Q} {den : Denotes Q} {m : Machine P} {y : StrandId}
    {k : MemberKey} {a : Access} (h : AccessCovered V den m y k a) (writes : a.writes = true) :
    OwnRoot y a.place.root ∨
      (∀ (y' : StrandId) (k' : MemberKey), (y', k') ∈ m.members → k'.origin = k.origin →
        k'.site = k.site → ¬ OwnRoot y' a.place.root) ∧
      ∃ u ∈ ((V k.origin k.site).member k.index).accesses,
        u.own = false ∧ (a.writes = true → u.use.writes = true) ∧
        (u.place = none ∨ ∃ q x, u.place = some q ∧ den k.origin k.site k.index q x ∧
          x.covers a.place = true) := by
  by_cases own : OwnRoot y a.place.root
  · exact .inl own
  have others := (h.resolve_left own).1
  obtain ⟨u, mem, notOwn, wr, unknown | placed | ⟨reads, _⟩⟩ :=
    h.listed own (h.notImmutable own writes)
  · exact .inr ⟨others, u, mem, notOwn, wr, .inl unknown⟩
  · exact .inr ⟨others, u, mem, notOwn, wr, .inr placed⟩
  · rw [writes] at reads
    cases reads

/-- Only the whole root of an object whose life has ended can be owed
as object cleanup [EXEC-2, EXEC-6]. A binding holding its handle is a
program place. -/
def Machine.cleanupObject? {P : Type} (m : Machine P) (p : Place) : Option ObjId :=
  match p.root with
  | .state o | .frozen o | .word o =>
    if (m.obj? o).any (fun ob => !ob.live && ob.handles == 0 && p == ⟨ob.kind.root o, []⟩)
    then some o else none
  | _ => none

/-- A non-receiving end of life queues the release at the head of this
strand's pending steps. Its next event consumes the object's root. Other
strands may run between the two events [EXEC-2, EXEC-4, STOR-8]. -/
def Machine.objectReleaseAt {P : Type} (m : Machine P) (i : Nat) : Bool :=
  match m.trace[i]? with
  | some ⟨s, .access ⟨.consume, p, false, false, []⟩, origin, false⟩ =>
    (m.cleanupObject? p).any fun o =>
      ((m.trace.toList.take i).reverse.find? (·.strand == s)) ==
        some ⟨s, .endOfLife o false, origin, false⟩
  | _ => false

/-- The effect cover (parts L4 and L6) of each taken member applies to its
program accesses, including releases of bindings. The machine's own release
after an end of life stays in the trace for [EXEC-4]. A member that is not
taken has no copies of its own: inside a taken member it accumulates in that
member's copy, which its own view does not name
(`Fixtures/ConcurrencyLemmas.lean`), and [PAR-1] separates only taken
members. -/
def CoveredIn {P Q : Type} (V : Views Q) (den : Denotes Q) (m : Machine P) : Prop :=
  ∀ (i : Nat) (e : Event) (a : Access) (y : StrandId) (k : MemberKey),
    m.trace[i]? = some e → e.kind = .access a → m.objectReleaseAt i = false →
    (y, k) ∈ m.members → k.taken = true → y <+: e.origin → AccessCovered V den m y k a

-- spec WAIT-1 360530962e9b0764
/-- Whether a control is a waiting step: a waiting host call, the beginning
of an atomic statement, a close, `shared_close` being a waiting call, a
starting call, itself a waiting call, a join, which waits for the strands an
activation started, and the end of the execution, a waiting host call
[WAIT-1, WAIT-2, WAIT-3, SHARE-2, HOST-2]. -/
def Control.waits {P : Type} : Control P → Bool
  | .host _ _ waits _ _ _ => waits
  | .endExecution _ _ _ _ => true
  | .atomicBegin _ _ _ => true
  | .close _ _ _ => true
  | .start _ _ _ _ _ => true
  | .join _ => true
  | .joinOne _ _ => true
  | _ => false

/-- Strand `s` is an overlapped member whose next step would be a waiting one:
it runs, owes nothing first, and its running row ends, in the machine's store,
in a waiting step (`Control.waits`). An execution stops such a member at a
waiting host call (`whyMemberHost`). -/
def MemberWaits {C P : Type} [Code C P] (c : C) (m : Machine P) (s : StrandId) : Prop :=
  m.ended = none ∧
    ∃ (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
      (ctl : Control P),
      m.strand? s = some st ∧ st.member = true ∧ st.completed = false ∧ st.mode = .run ∧ st.pending = [] ∧
        st.frames = f :: callers ∧
        execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl ∧ ctl.waits = true

/-- Whether a control is a self-tail transfer, a `return` statement's
transfer to the function's entry [FN-10]. -/
def Control.isTail {P : Type} : Control P → Bool
  | .tail _ _ _ => true
  | _ => false

/-- The entries and views use the same indices in statement order. Each
taken statement needs another index against which it was judged [PAR-1].
The loop judgment already compares the iteration with itself [PAR-2]. -/
def SiteView.fitsLaunch {Q : Type} (taken : Bool) (count : Nat) : SiteView Q → Bool
  | .run ms => ms.length == count && (!taken || count != 1)
  | .loop _ | .certified _ => true

/-- The actual member at index `i` passed the bar, including its obligations.
For a run, use the comparison with index zero or one. -/
theorem SiteView.unbarred {Q : Type} (v : SiteView Q) (J : Judges Q) {n i : Nat}
    (fits : v.fitsLaunch true n = true) (ok : v.permits J = true) (hi : i < n) :
    (v.member i).barred J = false := by
  cases v with
  | loop it =>
    simp [permits, Judges.loopPermits, Judges.pairPermits] at ok
    exact ok.1
  | certified l =>
    simp [permits, Judges.certifiedPermits] at ok
    exact ok.2
  | run ms =>
    simp [fitsLaunch] at fits
    have h : i < ms.length := by omega
    let j := if i = 0 then 1 else 0
    have hj : j < ms.length := by unfold j; split <;> omega
    have ne : i ≠ j := by unfold j; split <;> omega
    simp only [permits, Judges.runPermits, List.all_eq_true, List.mem_range] at ok
    have pair := ok i h j hj
    simp [ne, List.getElem?_eq_getElem h, List.getElem?_eq_getElem hj,
      Judges.pairPermits] at pair
    simpa [member, List.getD, h] using pair.1.1

theorem Held.received_handleList (h : Held) : h.received.handleList = h.handleList := by
  cases h with
  | owned v => simp [Held.received, Held.handleList, Owned.handles, Parts.handles]
  | ref | range => rfl

/-- Follow handles back to the objects containing them. Each nonempty
round adds at least one new object root, even when states form a cycle. -/
def Store.handleContainers (s : Store) (o : ObjId) : List ObjId :=
  let rec grow (seen : List ObjId) : Nat → List ObjId
    | 0 => seen
    | n + 1 =>
      let more := s.roots.filterMap fun (r, h) =>
        match r with
        | .state t | .frozen t | .word t =>
          if !seen.contains t && h.handleList.any seen.contains then some t else none
        | _ => none
      if more.isEmpty then seen else grow (more ++ seen) n
  grow [o] s.roots.length

/-- Every handle to a member of this set is local to `y` or stored in
another object in the set [EXEC-2, OWN-1, WAIT-3]. Check closure itself
so that a proof using this fact need not reason about the traversal.
An atomic statement counts from its beginning, including the guard. The
status of an execution the host terminated is the host's [HOST-2] and holds
no handle of the program, as `handlesHeld` counts it. -/
def Machine.handlesConfined {P : Type} (m : Machine P) (y : StrandId) (os : List ObjId) : Bool :=
  os.all fun o =>
    y.isPrefixOf o.1 &&
    (m.store.roots.all fun (r, h) => !h.handleList.contains o ||
      match r with
      | .binding .. => ownRootB y r
      | .state t | .frozen t | .word t => os.contains t
      | .constant _ => false) &&
    (m.strands.all fun st => y.isPrefixOf st.id ||
      !(st.reach.holding.contains o || st.mode.begun o || st.result.any fun h => h.handleList.contains o)) &&
    (m.endedByHost || !(m.ended.any fun hs => (hs.flatMap Held.handleList).contains o))

/-- A callee can decide a fresh cell without a cell in its signature.
The creating origin alone does not confine a handle in shared state:
another strand could hold that state [SHARE-2]. -/
def Machine.privateWord {P : Type} (m : Machine P) (y : StrandId) : Root → Bool
  | .word o =>
    let os := m.store.handleContainers o
    (m.obj? o).any (·.kind == .word) && os.contains o && m.handlesConfined y os
  | _ => false

/-- For each enclosing member, a word read or claim [SHARE-3] uses
either a private cell or a declared boundary reaching the cell type
[PAR-1, TYPE-12]. Check confinement from creation at every prefix,
including those between accesses and after the last access. -/
def wordCallsIn {P Q : Type} (J : Judges Q) (V : Views Q) (m : Machine P) : Bool :=
  m.trace.toList.all fun e =>
    let visible := fun r => m.members.all fun (y, k) =>
      !y.isPrefixOf e.origin || m.privateWord y r ||
        J.reachesWord ((V k.origin k.site).member k.index).calls
    match e.kind with
    | .create o => !(m.obj? o).any (·.kind == .word) || visible (.word o)
    | .access a => !a.shared || visible a.place.root
    | _ => true

/-- What a use of a cell in a member's view says of place `q`, which it names
[PAR-4]: `q` stands only for places the cell takes, and no word that a reading
of it found one through lies in a place the cell takes. Two members'
uses of one cell are not separated, so nothing else keeps a word that one of
them reads apart from what the other writes. For a cell that is one binding the
second part follows from `PositionReadsApart` (`Cell.namedBy_one`). -/
structure Cell.NamedBy {Q : Type} (cl : Cell) (R : PlaceReading Q) (k : Nat) (q : Q) : Prop where
  parts : ∀ x, R k q x → ∃ sub, cl.places.Part x sub
  words : ∀ t w, R k q t → R.found k q t w → ∀ x sub, cl.places.Part x sub → x.overlaps w = false

theorem Cell.NamedBy.single {Q : Type} {cl : Cell} {R : PlaceReading Q} {k : Nat} {q : Q}
    (h : cl.NamedBy R k q) (one : cl.places.elements = none) (x : Place) (hx : R k q x) : x = cl.cell := by
  obtain ⟨_, part⟩ := h.parts x hx
  unfold CellPlaces.Part at part
  rw [one] at part
  exact part.1

theorem Cell.namedBy_one_of_strict {Q : Type} {R : PlaceReading Q} {cl : Cell}
    (one : cl.places.elements = none) {k : Nat} {q : Q}
    (strict : ∀ t w, R k q t → R.found k q t w → t.overlaps w = false) :
    cl.NamedBy R k q ↔ ∀ x, R k q x → x = cl.cell := by
  refine ⟨fun h => h.single one, fun h => ⟨fun x hx => ⟨[], ?_⟩, fun t w ht hw x sub part => ?_⟩⟩
  · unfold CellPlaces.Part
    rw [one]
    exact ⟨h x hx, rfl⟩
  · unfold CellPlaces.Part at part
    rw [one] at part
    rw [show x = cl.cell from part.1, ← h t ht]
    exact strict t w ht hw

/-- A single binding restores strict separation from the word used to find it. -/
theorem Cell.namedBy_one {Q : Type} {J : Judges Q} {V : Views Q} {den : Denotes Q}
    (positions : PositionReadsApart J V den) {cl : Cell} (one : cl.places.elements = none)
    (ordinary : cl.cell.root.isFrozen = false) {o : StrandId} {n k : Nat} {q : Q} :
    cl.NamedBy (den o n) k q ↔ ∀ x, den o n k q x → x = cl.cell := by
  refine ⟨fun h => h.single one, fun same => (Cell.namedBy_one_of_strict one ?_).mpr same⟩
  intro t w ht hw
  have h : t.clashes w = false := positions.2 o n k q t w hw
  have nf : t.root.isFrozen = false := by rw [same t ht, ordinary]
  simpa only [Place.clashes, nf, Bool.not_false, Bool.and_true] using h

/-- What part L2 gives of each launch, from the construct table that gives the
site's view, at every site that the execution reaching `m` passes, whatever
the choice there, at origin `o` after `n` sites of `o`. The view fits the
launch and the code lists exactly the cells its view accumulates
(`SiteView.acc`), each of the view's uses of cell `i` naming places of cell `i`
of the list (`Cell.NamedBy`), with an operation's family where the view
accumulates the cell by an operation and a mark's where by a mark [PAR-4,
WAIT-2]. A site inside a later member of a taken site whose earlier member
never returns is reached only when taken (`sitesGap`). -/
def LaunchesFitIn {C P Q : Type} [Code C P] (c : C) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (env : Env) (m : Machine P) : Prop :=
  ∀ (m₀ : Machine P) (st : Strand P) (f : Frame P) (callers : List (Frame P)) (s' : Store)
      (accs : List RowEvent) (members : List (P × List (String × Held))) (cells : List Cell) (next : P),
    PassesThrough c env m m₀ → st ∈ m₀.strands → st.mode = .run → st.pending = [] →
    st.frames = f :: callers →
    execRow st.reach (Code.rowAt c f.point f.act) m₀.store [] = .ok s' accs (.overlap members cells next) →
    (V f.origin (m₀.counts f.origin).sites).fitsLaunch
      (env.overlap f.origin (m₀.counts f.origin).sites) members.length = true ∧
    (∀ i, ((V f.origin (m₀.counts f.origin).sites).acc J i).isSome = decide (i < cells.length)) ∧
    ∀ (i : Nat) (cl : Cell), cells[i]? = some cl →
      (match (V f.origin (m₀.counts f.origin).sites).acc J i, cl.family with
       | some (.op _), .op _ _ => True
       | some (.mark _), .mark _ => True
       | _, _ => False) ∧
      ∀ (k : Nat) (u : FootAccess Q), u ∈ ((V f.origin (m₀.counts f.origin).sites).member k).accesses →
        u.use.cell? = some i →
        ∃ q, u.place = some q ∧ cl.NamedBy (den f.origin (m₀.counts f.origin).sites) k q

/-- A waiting row below a member is marked at that member's index,
including a member run in order [PAR-1, WAIT-1]. -/
def WaitingRowsIn {C P Q : Type} [Code C P] (c : C) (V : Views Q) (env : Env) (m : Machine P) : Prop :=
  ∀ (m₀ : Machine P) (st : Strand P) (f : Frame P) (callers : List (Frame P)) (s' : Store)
      (accs : List RowEvent) (ctl : Control P) (y : StrandId) (k : MemberKey),
    PassesThrough c env m m₀ → st ∈ m₀.strands → st.mode = .run → st.pending = [] →
    st.frames = f :: callers →
    execRow st.reach (Code.rowAt c f.point f.act) m₀.store [] = .ok s' accs ctl → ctl.waits = true →
    (y, k) ∈ m₀.members → y <+: f.origin → ((V k.origin k.site).member k.index).mayWait = true

/-- What the rows and the calls below a member give of its waits, at every
machine that the execution reaching `m` passes. A waiting step requires a view
that contains one [PAR-1, WAIT-1], and each external word read or claim requires a
call boundary reaching a one-word cell. -/
def WaitsInViewIn {C P Q : Type} [Code C P] (c : C) (J : Judges Q) (V : Views Q) (env : Env)
    (m : Machine P) : Prop :=
  WaitingRowsIn c V env m ∧
  ∀ n, PassesThrough c env m n → wordCallsIn J V n = true

/-- What chapter 12's statements take of the sites besides the effect cover
(`CoveredIn`). These are facts of the code's rows. -/
def SitesFaithfulIn {C P Q : Type} [Code C P] (c : C) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (env : Env) (m : Machine P) : Prop :=
  LaunchesFitIn c J V den env m ∧ WaitsInViewIn c J V env m

/-- An unbarred member's read or claim, including one made by a nested
member, can only be of a cell private to that enclosing member. -/
theorem SitesFaithfulIn.wordPrivate {C P Q : Type} [Code C P] {c : C} {J : Judges Q}
    {V : Views Q} {den : Denotes Q} {env : Env} {m n : Machine P}
    (faithful : SitesFaithfulIn c J V den env m) (passed : PassesThrough c env m n)
    {e : Event} {a : Access} {y : StrandId} {k : MemberKey}
    (recorded : e ∈ n.trace.toList) (kind : e.kind = .access a) (shared : a.shared = true)
    (pre : y <+: e.origin) (mem : (y, k) ∈ n.members)
    (unbarred : ((V k.origin k.site).member k.index).barred J = false) :
    n.privateWord y a.place.root = true := by
  have calls := faithful.2.2 n passed
  unfold wordCallsIn at calls
  have atEvent := List.all_eq_true.mp calls e recorded
  simp only [kind, shared, Bool.not_true, Bool.false_or] at atEvent
  have pref : y.isPrefixOf e.origin = true := List.isPrefixOf_iff_prefix.mpr pre
  have noBoundary : J.reachesWord ((V k.origin k.site).member k.index).calls = false := by
    cases h : J.reachesWord ((V k.origin k.site).member k.index).calls with
    | false => rfl
    | true => simp [Member.barred, h] at unbarred
  simpa [pref, noBoundary] using List.all_eq_true.mp atEvent (y, k) mem

/-- The places a row's records name: each access's, and the places a
reference written to a whole root selects, including bases and selector dependencies. -/
def RowEvent.places (es : List RowEvent) : List Place :=
  es.flatMap fun
    | .access a _ => [a.place]
    | .refBind _ ts b => ts ++ b.places

/-- The places a control names, as its row names them. -/
def Control.places {P : Type} : Control P → List Place
  | .goto _ => []
  | .call _ _ dests _ => dests
  | .ret _ => []
  | .tail _ _ rel => rel.map (·.1)
  | .start _ _ dest _ _ => dest.toList
  | .join _ => []
  | .joinOne dest _ => [dest]
  | .overlap _ cells _ => cells.map (·.cell)
  | .create _ _ _ dest _ => [dest]
  | .share _ dest _ => [dest]
  | .close handle dest _ => [handle, dest]
  | .scopeExit _ rel _ => rel.map (·.1)
  | .atomicBegin _ _ _ => []
  | .atomicEnd _ => []
  | .host _ _ _ dest writes _ => dest :: writes
  | .input dest _ => [dest]
  | .endExecution _ _ _ _ => []

/-- The values a control passes on: the arguments of a call, a tail
transfer, a start and a site's members, and a return's results. A host call's
arguments are values, which select no place. -/
def Control.passes {P : Type} : Control P → List Held
  | .call _ args _ _ => args.map (·.2)
  | .ret results => results.map Held.owned
  | .tail _ args _ => args.map (·.2)
  | .start _ args _ _ _ => args.map (·.2)
  | .overlap members _ _ => members.flatMap fun x => x.2.map (·.2)
  | _ => []

/-- The places a reference names include its targets, the range base and
the selecting key sets. An owned value names no place. -/
def Held.places (h : Held) : List Place :=
  h.targets.getD [] ++ h.support.places

/-- Place `p` is one a frame of activation `act` may name: a place whose root
is no binding; a binding of `act`; a place under a member's copy of a cell,
which `redirect` gives; or a place under one that a reference held by a
binding of `act` selects, in one of `stores`. -/
def LocalTo (stores : List Store) (act : ActId) (redirect : List (CellPlaces × Place)) (p : Place) : Prop :=
  ∀ (a : ActId) (n : String), p.root = .binding a n →
    a = act ∨ (∃ x ∈ redirect, x.2.covers p = true) ∨
      ∃ s ∈ stores, ∃ (name : String) (h : Held), s.root? (.binding act name) = some h ∧
        ∃ t ∈ h.places, t.covers p = true

/-- Whether place `p` is one a frame of activation `act` may name, its
references read in `stores` (`LocalTo`): a binding's place of the
activation, one under a member's copy, or one under a place that what a
binding of the activation holds selects. -/
def localB (stores : List Store) (act : ActId) (redirect : List (CellPlaces × Place)) (p : Place) : Bool :=
  match p.root with
  | .binding a _ =>
    a == act || redirect.any (fun x => x.2.covers p) ||
      stores.any fun s => s.roots.any fun (r, _) =>
        match r with
        | .binding a' _ => a' == act && (s.root? r).any fun h => h.places.any (·.covers p)
        | _ => false
  | _ => true

/-- A host supplies values, both as its outcome and through its arguments
[HOST-3, REF-3]. Only the entries paired with actual destinations reach the
store, as in `applyControl` and `produceStep`. -/
def Inputs.hostValues (inputs : Inputs) (o : StrandId) (k : Nat) (writes : List Place) : Bool :=
  (inputs.hostOutcome o k).targets.isNone &&
    (writes.zip (inputs.hostWrites o k)).all (fun w => w.2.targets.isNone)

/-- An input or immediate host delivery supplies values [EXEC-7, REF-3].
A waiting call receives its delivery in a separate host step. The initial
verdict of a one-word cell carries no handles [SHARE-3]. -/
def Control.receivesValue {P : Type} (env : Env) (m : Machine P) (o : StrandId) : Control P → Bool
  | .input _ _ => (env.inputs.inputValue o (m.counts o).inputs).targets.isNone
  | .host _ _ false _ writes _ => env.inputs.hostValues o (m.counts o).hostCalls writes
  | .create .word _ v _ _ => v.handles.isEmpty
  | _ => true

/-- A row puts a reference in a binding of its activation, or, as a member of
an overlap site does with a reference variable of the statement around it, in
one of another activation `a`, where every place the reference names is one
`a` could name in the store `s` before the row: so it names nothing that ends
before `a` does [REF-3, PAR-1]. A claim can leave the word alone or update its
verdict. It cannot publish a reference or handle for a later claim to recover
[SHARE-3]. -/
def RowEvent.validOrigin (s : Store) (act : ActId) : RowEvent → Bool
  | .refBind (.binding a _) ts b => a == act || (ts ++ b.places).all (localB [s] a [])
  | .refBind _ _ _ => false
  | .access a value => !a.claim || match a.place.root, value with
    | .word _, none => true
    | .word _, some (.owned v) => v.handles.isEmpty
    | _, _ => false

namespace Ordinary

/-- No context of the machine has one of the two identifiers below it and not
the other. -/
def Same {P : Type} (m : Machine P) (y z : StrandId) : Prop :=
  ∀ x, IsContext m x → (x <+: y ↔ x <+: z)

/-- A binding place is one of an activation in the same context as `y`. -/
def Local {P : Type} (m : Machine P) (y : StrandId) (p : Place) : Prop :=
  ∀ act name, p.root = .binding act name → Same m y act.1

end Ordinary

/-- Whether object `o` exists and its life has not ended. -/
def Machine.liveAt {P : Type} (m : Machine P) (o : ObjId) : Bool :=
  (m.obj? o).any (·.live)

namespace FrozenBorrow

/-- A handle occurrence, including the identity reached at this crossing. -/
structure Link where
  place : Place
  obj : ObjId
  deriving DecidableEq

def Link.atStore (l : Link) (s : Store) : Prop :=
  s.get? l.place = some (.owned (.handle l.obj))

/-- Innermost first. Every intermediate occurrence has its own path. -/
inductive Chain : List Link → ObjId → Prop where
  | first (l : Link) (base : (∃ a n, l.place.root = .binding a n) ∨
      ∃ o, l.place.root = .state o) : Chain [l] l.obj
  | inner {ls i} (l : Link) : Chain ls i → l.place.root = .frozen i → Chain (l :: ls) l.obj

theorem Chain.last {ls : List Link} {o : ObjId} (h : Chain ls o) : ∃ l ∈ ls, l.obj = o := by
  cases h <;> exact ⟨_, List.mem_cons_self, rfl⟩

/-- Every handle of the route is at its place and names a live object, from
the binding or state outside down to `o`. -/
structure Anchored {P : Type} (m : Machine P) (ls : List Link) (o : ObjId) : Prop where
  chain : Chain ls o
  links : ∀ l ∈ ls, l.atStore m.store ∧ m.liveAt l.obj = true

/-- The binding that holds the first handle is one of an activation in the
actor's context that began at the actor's origin or above it. So the
activation does not end while the actor is at work. -/
structure BindingOrigin {P : Type} (m : Machine P) (actor : StrandId) (p : Place) : Prop where
  localRoot : Ordinary.Local m actor p
  near : ∀ a name, p.root = .binding a name → a.1 <+: m.originOf actor

namespace Order

/-- One route by which strand `actor` keeps `o` alive at `m` without reading a
handle: its actual handles, the states the actor holds, and the ancestry of
the bindings [SHARE-1, SHARE-2]. None of these speaks of a later event. -/
structure Retaining {P : Type} (m : Machine P) (actor : StrandId) (ls : List Link) (o : ObjId) : Prop where
  path : Anchored m ls o
  holding : ∀ l ∈ ls, ∀ u, l.place.root = .state u →
    ∃ x, m.strand? actor = some x ∧ x.completed = false ∧ u ∈ x.reach.holding
  origin : ∀ l ∈ ls, BindingOrigin m actor l.place

/-- Some route keeps `o` alive for the strand. -/
def Keeps {P : Type} (m : Machine P) (actor : StrandId) (o : ObjId) : Prop :=
  ∃ ls, Retaining m actor ls o

end Order

end FrozenBorrow

/-- A handle's sources in the frame [REF-1, SHARE-1]. For a use in a row,
the last link must be a concrete read, including the handle reached through
a parameter. A frozen value that holds the handle is reached by reads too, or
is one that `kept` says the frame keeps alive by a borrow: a caller can retain
the handle and lend the value [EXEC-4]. -/
inductive SelectsHandle {P : Type} (kept : ObjId → Prop) (s : Store) (st : Strand P) (f : Frame P)
    (source : Place → Prop) : ObjId → Prop where
  | selected {p h o} : source p → LocalTo [s] f.act st.reach.redirect p → s.get? p = some h →
      o ∈ h.handleList → ((∃ a n, p.root = .binding a n) ∨
        ∃ t, p.root = .state t ∧ t ∈ st.reach.holding) → SelectsHandle kept s st f source o
  | frozen {t p h o} : SelectsHandle kept s st f source t → source p → p.root = .frozen t →
      s.get? p = some h → o ∈ h.handleList → SelectsHandle kept s st f source o
  | field {t p h o} : kept t → source p → p.root = .frozen t →
      s.get? p = some h → o ∈ h.handleList → SelectsHandle kept s st f source o

/-- More reads and more kept values select no less. -/
theorem SelectsHandle.mono {P : Type} {kept kept' : ObjId → Prop} {s : Store} {st : Strand P} {f : Frame P}
    {src src' : Place → Prop} (hk : ∀ o, kept o → kept' o) (hs : ∀ p, src p → src' p) {o : ObjId}
    (h : SelectsHandle kept s st f src o) : SelectsHandle kept' s st f src' o := by
  induction h with
  | selected from_ loc get has root => exact .selected (hs _ from_) loc get has root
  | frozen _ from_ root get has ih => exact .frozen ih (hs _ from_) root get has
  | field here from_ root get has => exact .field (hk _ here) (hs _ from_) root get has

/-- The last link of a selection is a read of a place that holds the handle. -/
theorem SelectsHandle.read {P : Type} {kept : ObjId → Prop} {s : Store} {st : Strand P} {f : Frame P}
    {source : Place → Prop} {o : ObjId} (h : SelectsHandle kept s st f source o) :
    ∃ p v, source p ∧ s.get? p = some v ∧ o ∈ v.handleList := by
  cases h with
  | selected from_ _ get has _ => exact ⟨_, _, from_, get, has⟩
  | frozen _ from_ _ get has | field _ from_ _ get has => exact ⟨_, _, from_, get, has⟩

/-- A concrete read of a source place, subject to the same cover as the
rest of the row, also in the successful isolated extension. -/
def ReadIn (accesses : List Access) (p : Place) : Prop :=
  { kind := .read, place := p : Access } ∈ accesses

def Machine.liveRoot {P : Type} (m : Machine P) (o : ObjId) (r : Root) : Bool :=
  (m.obj? o).any fun ob => ob.kind.root o == r && ob.live && decide (0 < ob.handles)

/-- A frozen value or word can remain in the store while its release is
pending. A program reaches it through a live handle [EXEC-2, SHARE-1,
SHARE-3], even outside an overlap site. A frozen value can also be reached
through a reference while `kept` holds of its object. A word has no such case:
its handle is read. -/
def HandleSource {P : Type} (kept : ObjId → Prop) (m : Machine P) (st : Strand P) (f : Frame P)
    (prior : List Access) (p : Place) : Prop :=
  match p.root with
  | .frozen o =>
    (SelectsHandle kept m.store st f (ReadIn prior) o ∨ kept o) ∧ m.liveRoot o p.root = true
  | .word o => SelectsHandle kept m.store st f (ReadIn prior) o ∧ m.liveRoot o p.root = true
  | _ => True

theorem HandleSource.mono {P : Type} {kept kept' : ObjId → Prop} {m : Machine P} {st : Strand P} {f : Frame P}
    {prior : List Access} {p : Place} (hk : ∀ o, kept o → kept' o) (h : HandleSource kept m st f prior p) :
    HandleSource kept' m st f prior p := by
  unfold HandleSource at h ⊢
  cases root : p.root with
  | frozen o =>
    simp only [root] at h ⊢
    exact ⟨h.1.imp (.mono hk fun _ => id) (hk o), h.2⟩
  | word o =>
    simp only [root] at h ⊢
    exact ⟨h.1.mono hk fun _ => id, h.2⟩
  | _ => trivial

/-- A place reached through a handle is one of a live object. -/
theorem HandleSource.live {P : Type} {kept : ObjId → Prop} {m : Machine P} {st : Strand P} {f : Frame P}
    {prior : List Access} {p : Place} {o : ObjId} (h : HandleSource kept m st f prior p)
    (root : p.root = .frozen o ∨ p.root = .word o) : m.liveRoot o p.root = true := by
  unfold HandleSource at h
  rcases root with root | root <;> (simp only [root] at h ⊢; exact h.2)

/-- The header selects the guard's words before the machine reads them
in separate steps. The guard's test has its own list of accesses. -/
def Control.guardWords {P : Type} : Control P → List Place
  | .atomicBegin _ h _ => h.words
  | _ => []

def HandleSources {P : Type} (kept : ObjId → Prop) (m : Machine P) (st : Strand P) (f : Frame P)
    (accesses : List Access) (words : List Place := []) : Prop :=
  (∀ (prior : List Access) (a : Access) rest, accesses = prior ++ a :: rest →
    HandleSource kept m st f prior a.place) ∧
  ∀ p ∈ words, HandleSource kept m st f accesses p

theorem HandleSources.mono {P : Type} {kept kept' : ObjId → Prop} {m : Machine P} {st : Strand P} {f : Frame P}
    {accesses : List Access} {words : List Place} (hk : ∀ o, kept o → kept' o)
    (h : HandleSources kept m st f accesses words) : HandleSources kept' m st f accesses words :=
  ⟨fun prior a rest eq => (h.1 prior a rest eq).mono hk, fun p mem => (h.2 p mem).mono hk⟩

/-- The header's word identity is used again on each guard attempt.
Before the atomic point the frame can still select a handle in a
binding or through a reference to one [REF-1, SHARE-2, SHARE-3].
For a range only its selected elements supply handles. -/
def Machine.guardWordSource {P : Type} (m : Machine P) (act : ActId) (p : Place) : Bool :=
  match p.root with
  | .word w =>
    m.liveRoot w p.root && m.store.roots.any fun (r, h) =>
      match r with
      | .binding a _ => a == act && (h.handleList.contains w ||
          (h.targets.getD []).any fun q =>
            match q.root with
            | .binding _ _ => (m.store.get? q).any fun v => v.handleList.contains w
            | _ => false)
      | _ => false
  | _ => false

/-- The control carries an object identity. A share names its argument's
object [EXEC-2]. An atomic statement reads a handle to the shared state
before it holds the state [SHARE-2]. -/
def Control.handleSelected {P : Type} (m : Machine P) (selected : ObjId → Prop) : Control P → Prop
  | .share o _ _ => selected o
  | .atomicBegin o h _ => ∀ i ∈ h.held o, selected i ∧ m.liveRoot i (.state i) = true
  | _ => True

theorem Control.handleSelected_mono {P : Type} {m : Machine P} {selected selected' : ObjId → Prop}
    (hs : ∀ o, selected o → selected' o) {ctl : Control P} (h : ctl.handleSelected m selected) :
    ctl.handleSelected m selected' := by
  cases ctl with
  | share o _ _ => exact hs o h
  | atomicBegin o _ _ => exact fun i mem => ⟨hs i (h i mem).1, (h i mem).2⟩
  | _ => trivial

/-- The part of `RowSources` that rests on what the frame keeps by a borrow. -/
def RowHandles {P : Type} (kept : ObjId → Prop) (m : Machine P) (st : Strand P) (f : Frame P)
    (evs : List RowEvent) (ctl : Control P) : Prop :=
  HandleSources kept m st f (RowEvent.accesses evs) ctl.guardWords ∧
  ctl.handleSelected m (SelectsHandle kept m.store st f (ReadIn (RowEvent.accesses evs)))

theorem RowHandles.mono {P : Type} {kept kept' : ObjId → Prop} {m : Machine P} {st : Strand P} {f : Frame P}
    {evs : List RowEvent} {ctl : Control P} (hk : ∀ o, kept o → kept' o) (h : RowHandles kept m st f evs ctl) :
    RowHandles kept' m st f evs ctl :=
  ⟨h.1.mono hk, Control.handleSelected_mono (fun _ sel => sel.mono hk fun _ => id) h.2⟩

/-- A member's entry can forward a reference read from the binding
given to it. Its first activation has the member's identity under both
choices, including when the starter runs that frame itself. -/
def Control.argumentReads {P : Type} (m : Machine P) (f : Frame P) (evs : List RowEvent) :
    Control P → List Access
  | .call _ _ [] _ =>
    if f.act.2 == 0 && m.members.any (·.1 == f.act.1) then RowEvent.accesses evs else []
  | _ => []

/-- A plain read of a whole binding that holds exactly the passed
reference. No access in this row changes that binding. -/
def forwardsRead (s : Store) (reads : List Access) (v : Held) (a : Access) : Bool :=
  v.targets.isSome && a == { kind := .read, place := a.place } && a.place.path.isEmpty &&
    (match a.place.root with | .binding .. => true | _ => false) &&
    !(reads.any fun b => b.writes && b.place.root == a.place.root) &&
    s.root? a.place.root == some v

/-- A passed value names its places directly or through the binding
that supplied the entire value. Both sources must be local before the row. -/
def Held.sources (s : Store) (reads : List Access) (v : Held) : List Place :=
  match reads.find? (forwardsRead s reads v) with
  | none => v.places
  | some a => [a.place]

/-- Trace each selected place back to the frame before the row. A
reference forwarded within the row still names a place under an original
selection. Its own write cannot justify that selection [REF-1, WAIT-3]. A
frozen value lent by a caller is read with no handle: some route keeps it
alive at the machine before the row (`FrozenBorrow.Order.Keeps`). -/
def RowSources {P : Type} (env : Env) (m : Machine P) (st : Strand P) (f : Frame P)
    (evs : List RowEvent) (ctl : Control P) : Prop :=
  ctl.receivesValue env m f.origin = true ∧ evs.all (RowEvent.validOrigin m.store f.act) = true ∧
  HandleSources (FrozenBorrow.Order.Keeps m st.id) m st f (RowEvent.accesses evs) ctl.guardWords ∧
  ctl.handleSelected m
    (SelectsHandle (FrozenBorrow.Order.Keeps m st.id) m.store st f (ReadIn (RowEvent.accesses evs))) ∧
  ∀ p ∈ RowEvent.places evs ++ ctl.places ++
      ctl.passes.flatMap (Held.sources m.store (ctl.argumentReads m f evs)),
    LocalTo [m.store] f.act st.reach.redirect p

/-- Each step the execution reaching `m` took names only places its frame
may name (`LocalTo`), which part L4 gives: a static place's root selects a
binding of the frame's activation, the target or the elements of the
reference such a binding holds, a constant, or the state of the object whose
handle such a binding holds [REF-1, EXEC-2], and a step of code that realizes
an accepted program makes its accesses at the places its node's locations
select. A row checks its accesses, the places a reference it writes
selects, the places its control names and the sources of the values it
passes on, including the supplying binding for a forwarded reference.
For a waiting call, the host supplies values at production, when its
argument writes take effect, even if the strand never resumes. For a guard
the checks cover each word read, including a retry, and the reads of its
test where its strand evaluates it. -/
def RowsStayLocalIn {C P : Type} [Code C P] (c : C) (env : Env) (m : Machine P) : Prop :=
  (∀ (m₀ : Machine P) (st : Strand P) (f : Frame P) (callers : List (Frame P)) (s' : Store)
      (evs : List RowEvent) (ctl : Control P),
    StepTaken c env m m₀ st.id → st ∈ m₀.strands → st.mode = .run → st.pending = [] →
    st.frames = f :: callers →
    execRow st.reach (Code.rowAt c f.point f.act) m₀.store [] = .ok s' evs ctl →
    RowSources env m₀ st f evs ctl) ∧
  (∀ (m₀ m₁ : Machine P) (st : Strand P) k dest writes next,
    Reaches c env (Machine.start c) m₀ → stepAt c env m₀ (.host st.id) = some m₁ →
    Reaches c env m₁ m → m₀.strand? st.id = some st → st.mode = .host k dest writes next none →
    env.inputs.hostValues st.origin k writes = true) ∧
  (∀ (m₀ : Machine P) (st : Strand P) (f : Frame P) (callers : List (Frame P)) (o : ObjId) (h : Atomic)
      (seen : List (Held × Nat)) (next : P) (p : Place),
    StepTaken c env m m₀ st.id → st ∈ m₀.strands → st.mode = .atomic o h seen next →
    st.pending = [] → st.frames = f :: callers → h.words[seen.length]? = some p →
    m₀.guardWordSource f.act p = true) ∧
  (∀ (m₀ : Machine P) (st : Strand P) (f : Frame P) (callers : List (Frame P)) (o : ObjId) (h : Atomic)
      (seen : List (Held × Nat)) (next : P) (b : Bool) (reads : List Access),
    PassesThrough c env m m₀ → st ∈ m₀.strands → st.mode = .atomic o h seen next →
    st.frames = f :: callers → seen.length = h.words.length →
    evalTest (h.held o) (h.test (seen.map (·.1))) m₀.store [] = .ok (b, reads) →
    (StepTaken c env m m₀ st.id →
      HandleSources (FrozenBorrow.Order.Keeps m₀ st.id) m₀ { st with holding := h.held o } f reads) ∧
    ∀ r ∈ reads, LocalTo [m₀.store] f.act st.reach.redirect r.place)

/-- Whether a strand's mode is a join of strand `s`. -/
def Mode.joins {P : Type} (s : StrandId) : Mode P → Bool
  | .joining ids _ _ => ids.contains s
  | _ => false

/-- Whether some strand of the machine has still to join strand `s`: it is
joining it, or one of its activations started it and has not joined it. -/
def Machine.joinsLater {P : Type} (m : Machine P) (s : StrandId) : Bool :=
  m.strands.any fun x => x.mode.joins s || x.frames.any fun f => f.children.contains s

/-- The machine holds the handles of `o` in its store, in unjoined results
and in all results a context delivers. Each unfinished atomic statement on
`o` also holds one [EXEC-2]. A host termination supplies an external status
[HOST-2] and leaves all these holders in place. -/
def handlesHeld {P : Type} (m : Machine P) (o : ObjId) : Nat :=
  (m.store.roots.flatMap fun x => x.2.handleList).count o +
    ((m.strands.filter fun st => m.joinsLater st.id).flatMap fun st =>
      st.result.toList.flatMap Held.handleList).count o +
    (if m.endedByHost then 0 else (returnedHandles m.ended).count o) +
    (m.strands.filter fun st => st.holding.contains o || st.mode.begun o).length

/-- Each live object's count of handles is the handles of it the machine
holds (`handlesHeld`): a handle is made only by a creation or a share and
ended only by its consumption, close or release [EXEC-2], so no step copies
a handle a share did not count or drops one it did not end. Part L4's
`ReleasedExactlyOnce` counts the ends over the trace; this is the count on
the store, which the reads of a frozen value through a handle a context holds
need. -/
def HandlesCountedIn {P : Type} (m : Machine P) : Prop :=
  ∀ (o : ObjId) (ob : Obj), m.obj? o = some ob → ob.live = true → ob.handles = handlesHeld m o

/-- Whether a held value is or holds a handle of a shared object. -/
def Machine.holdsShared {P : Type} (m : Machine P) (h : Held) : Bool :=
  h.handleList.any fun o => (m.obj? o).any (·.kind == .shared)

/-- No value in a frozen or one-word object holds a handle of a shared
object: such a handle could change what the object holds [SHARE-1, TYPE-12].
So the cleanup of a frozen or one-word object ends no handle of a shared one
[EXEC-6]. -/
def FrozenHoldsNoShared {P : Type} (m : Machine P) : Prop :=
  ∀ (r : Root) (h : Held), m.store.root? r = some h →
    (∃ o, r = .frozen o ∨ r = .word o) → m.holdsShared h = false

/-- A member of a taken site ends no handle of a shared object that existed
before the site and that the member did not take itself. Each step of the
execution reaching `m` that starts such a member hands it no value that holds
a handle of a shared object, and at each step a member takes, no place it
writes or consumes outside its own storage (`OwnRoot`) holds one. The member
may take a further handle through a reference and end it: the handle it was
taken from outlives the member, so that end is not the object's last.

The end of a shared object's last handle decides which close receives the
state [EXEC-2, SHARE-3], and a member's cleanup of the state is seen by every
later statement and close, so two members that end such handles are not
independent. The machine binds a member's arguments in the starter's step, so
the first clause reads the bindings of the member's first activation. -/
def MembersEndNoOutsideShared {C P : Type} [Code C P] (c : C) (env : Env) (m : Machine P) : Prop :=
  ∀ (m₀ m₁ : Machine P) (s : StepSource),
    Reaches c env (Machine.start c) m₀ → stepAt c env m₀ s = some m₁ → Reaches c env m₁ m →
    (∀ (y : StrandId) (k : MemberKey), (y, k) ∈ m₁.members → (y, k) ∉ m₀.members → k.taken = true →
      ∀ (name : String) (h : Held), m₁.store.root? (.binding (y, 0) name) = some h →
        m₁.holdsShared h = false) ∧
    ∀ (y : StrandId) (k : MemberKey), (y, k) ∈ m₀.members → k.taken = true →
      y <+: m₀.originOf s.concerns →
      ∀ e ∈ m₁.trace.toList.drop m₀.trace.size, ∀ a : Access, e.kind = .access a → a.writes = true →
        ¬ OwnRoot y a.place.root → ∀ h, m₀.store.get? a.place = some h → m₀.holdsShared h = false

/-- Every start of the code passes only values [WAIT-3].
`siteCode_startArgsAreValues` proves this for every `SiteCode`. -/
def StartArgsAreValues {C P : Type} [Code C P] (c : C) : Prop :=
  ∀ (pt : P) (act : ActId) (r : StrandReach) (s s' : Store) (accs : List RowEvent) (entry : P)
    (args : List (String × Held)) (dest : Option Place) (next : P) (walk : Option (Owned → List ObjId)),
    execRow r (Code.rowAt c pt act) s [] = .ok s' accs (.start entry args dest next walk) →
    ∀ a ∈ args, ∃ v, a.2 = .owned v

-- spec PAR-1 dc35131b6545d3cd
/-- A member's first frame makes a self-tail transfer only where the member's
view has a row that leaves it other than by its normal continuation [PAR-1].
A `return` statement leaves the member, and a self-tail transfer is the sole
expression of one [FN-10], so a member that PAR-1 lets overlap never makes it
at its first frame, the frame of the activation `(y, 0)` it begins in: a call
the member makes runs in a frame of its own, whose transfers end that
frame's activation and not the member's first. The transfer from a first
frame ends the activation with the member's copies of the cells it
accumulates [WAIT-2], which the join reads, so the premise bars exactly the
members whose copies the machine would lose. It reads each member of the
machine, whether its site is taken or the member runs in order on its
starter's stack. -/
def FirstFrameTailsIn {C P Q : Type} [Code C P] (c : C) (V : Views Q) (env : Env) (m : Machine P) : Prop :=
  ∀ (m₀ : Machine P) (st : Strand P) (f : Frame P) (callers : List (Frame P)) (s' : Store)
    (accs : List RowEvent) (ctl : Control P) (y : StrandId) (k : MemberKey),
    PassesThrough c env m m₀ → st ∈ m₀.strands → st.mode = .run → st.pending = [] →
    st.frames = f :: callers →
    execRow st.reach (Code.rowAt c f.point f.act) m₀.store [] = .ok s' accs ctl → ctl.isTail = true →
    (y, k) ∈ m₀.members → f.act = (y, 0) → ((V k.origin k.site).member k.index).leaves = true

/-- A row that never ends with a self-tail transfer, whatever its reads give. -/
def Row.NoTail {P : Type} : Row P → Prop
  | .read _ k => ∀ h, Row.NoTail (k h)
  | .consume _ k _ => ∀ h, Row.NoTail (k h)
  | .write _ _ next => Row.NoTail next
  | .claim _ _ k => ∀ h, Row.NoTail (k h)
  | .outside _ => True
  | .finish ctl => ctl.isTail = false

theorem execRow_noTail {P : Type} {r : StrandReach} (row : Row P) :
    ∀ {s : Store} {acc : List RowEvent} {s' : Store} {evs : List RowEvent} {ctl : Control P},
      row.NoTail → execRow r row s acc = .ok s' evs ctl → ctl.isTail = false := by
  induction row with
  | read p k ih =>
    intro s acc s' evs ctl no
    simp only [execRow]
    split
    · exact ih _ (no _)
    · intro h; cases h
  | consume p k mark ih =>
    intro s acc s' evs ctl no
    simp only [execRow]
    split
    · exact ih _ (no _)
    · intro h; cases h
  | write p v next ih =>
    intro s acc s' evs ctl no
    simp only [execRow]
    split
    · exact ih no
    · intro h; cases h
  | claim p update k ih =>
    intro s acc s' evs ctl no
    simp only [execRow]
    split
    · split
      · exact ih _ (no _)
      · split
        · exact ih _ (no _)
        · intro h; cases h
    · intro h; cases h
  | outside why =>
    intro s acc s' evs ctl _ h
    simp [execRow] at h
  | finish c =>
    intro s acc s' evs ctl no h
    simp only [execRow, RowResult.ok.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    exact no

/-- A code none of whose rows ends with a self-tail transfer meets the premise
of members' first frames. -/
theorem FirstFrameTailsIn.of_noTail {C P Q : Type} [Code C P] {c : C} {V : Views Q} {env : Env}
    {m : Machine P} (h : ∀ (pt : P) (act : ActId), (Code.rowAt c pt act).NoTail) :
    FirstFrameTailsIn c V env m := by
  intro m₀ st f callers s' accs ctl y k _ _ _ _ _ hrow htail _ _
  have no := execRow_noTail (r := st.reach) (Code.rowAt c f.point f.act) (h f.point f.act) hrow
  rw [htail] at no
  cases no

/-- The construct table gives operands at the source places [GRAM-13].
Only the machine's redirection can turn one into a copy [WAIT-2]. -/
def Place.outsideCopies (p : Place) : Bool :=
  match p.root with
  | .binding _ name => !name.startsWith copyPrefix
  | _ => true

/-- The places a cell stands for are none of the copies' where the place it names is none. -/
theorem CellPlaces.Part.outside {c : CellPlaces} {q : Place} {sub : Path} (h : c.Part q sub) :
    q.outsideCopies = c.toPlace.outsideCopies := by
  unfold Place.outsideCopies
  rw [h.root]

def Control.outsideCopies {P : Type} (ctl : Control P) : Bool :=
  let namesOk := fun (args : List (String × Held)) => args.all fun a => !a.1.startsWith copyPrefix
  (ctl.places ++ ctl.passes.flatMap Held.places).all Place.outsideCopies &&
    match ctl with
    | .call _ args _ _ | .start _ args _ _ _ | .tail _ args _ => namesOk args
    | .overlap entries _ _ => entries.all fun e => namesOk e.2
    | .atomicBegin _ h _ => h.words.all Place.outsideCopies
    | _ => true

/-- Check the original operands on the path a row takes. A trace alone
cannot distinguish a write through the cell from a direct write to its
copy. This check uses `execRow` with the same reads and continuations.
It is used only to state a property of a successful row. -/
def Row.checkCopyNames {P : Type} : Row P → Row P
  | .read p k =>
    if p.outsideCopies then .read p (fun h => Row.checkCopyNames (k h))
    else .outside "read names a copy"
  | .consume p k updateTarget =>
    if p.outsideCopies then .consume p (fun h => Row.checkCopyNames (k h)) updateTarget
    else .outside "consumption names a copy"
  | .write p h next =>
    if p.outsideCopies && h.places.all Place.outsideCopies then
      .write p h (Row.checkCopyNames next)
    else .outside "write names a copy"
  | .claim p update k =>
    if p.outsideCopies then .claim p update (fun h => Row.checkCopyNames (k h))
    else .outside "claim names a copy"
  | .finish ctl => if ctl.outsideCopies then .finish ctl else .outside "control names a copy"
  | .outside why => .outside why

/-- Reserved names are disjoint from the program's names on the actual
path, in order and with varied copy starts. A failing row owes no event. -/
def CopyNamesApart {C P : Type} [Code C P] (c : C) (m : Machine P) (y : StrandId) : Prop :=
  ∀ st f fs store evs ctl, m.strand? y = some st → st.mode = .run → st.pending = [] →
    st.frames = f :: fs →
    execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl →
    execRow st.reach (Code.rowAt c f.point f.act).checkCopyNames m.store [] = .ok store evs ctl

/-- The row strand `y` of `m` is to execute, if it succeeds, ends no atomic
statement. A strand that holds no statement ends none in its record or its trace
when it runs one's end, so only its control says that it did. -/
def EndsNoStatement {C P : Type} [Code C P] (c : C) (m : Machine P) (y : StrandId) : Prop :=
  ∀ st f fs store evs ctl, m.strand? y = some st → st.mode = .run → st.pending = [] →
    st.frames = f :: fs →
    execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl →
    ∀ next, ctl ≠ .atomicEnd next

/-- No step the execution reaching `m` took names a member's copy of a cell:
source names come from the construct table [GRAM-13] and the copies' names
are reserved to the machine, which alone turns a cell into a copy [WAIT-2].
Without it a nested site could list the enclosing member's copy as its cell,
and two of its members would reach that one copy through the enclosing site's
cell (`copyListed`, `Fixtures/ConcurrencyCounterexamples.lean`). -/
def CopiesUnnamedIn {C P : Type} [Code C P] (c : C) (env : Env) (m : Machine P) : Prop :=
  ∀ n y, StepTaken c env m n y → CopyNamesApart c n y

/-- A site as presented by the construct row. In particular `store` is
after the row and before the child activations are bound. -/
structure MemberSite (P : Type) where
  before : Machine P
  starter : Strand P
  frame : Frame P
  entries : List (P × List (String × Held))
  cells : List Cell
  next : P
  store : Store
  start : Machine P

section
variable {C P Q : Type} [Code C P]

/-- A taken launch on the path in question, even under a later member. -/
def MemberSite.Occurs (b : MemberSite P) (c : C) (env : Env) (m : Machine P) : Prop :=
  Reaches c env (Machine.start c) b.before ∧
  b.before.strand? b.starter.id = some b.starter ∧ b.starter.mode = .run ∧
  b.starter.pending = [] ∧ (∃ fs, b.starter.frames = b.frame :: fs) ∧
  (∃ evs, execRow b.starter.reach (Code.rowAt c b.frame.point b.frame.act) b.before.store [] =
    .ok b.store evs (.overlap b.entries b.cells b.next)) ∧
  env.overlap b.frame.origin (b.before.counts b.frame.origin).sites = true ∧
  stepBy c env b.before b.starter.id = some b.start ∧ Reaches c env b.start m

/-- A direct child and its index at the launch, even when the launching
frame itself runs in order on another origin's strand. -/
def MemberSite.Starts (b : MemberSite P) (z : StrandId) (k : MemberKey) : Prop :=
  k.origin = b.frame.origin ∧ k.site = (b.before.counts k.origin).sites ∧
  k.taken = true ∧ k.index < b.entries.length ∧
  z = k.origin ++ [(b.before.counts k.origin).started + k.index] ∧
  (z, k) ∉ b.before.members ∧ (z, k) ∈ b.start.members

/-- What the view of member `(w, l)` leaves alone in a caller's storage: the
place is not the member's own, and each write the view declares has a place,
every reading of which is apart from it [EFF-2, PAR-1]. A write with an
unresolved place can be anywhere, so it is not allowed. Nothing here speaks of
the accesses the member makes. -/
structure Ordinary.CallerLayer (V : Views Q) (den : Denotes Q) (w : StrandId) (l : MemberKey)
    (p : Place) : Prop where
  externalRoot : ¬ OwnRoot w p.root
  apart : ∀ u ∈ ((V l.origin l.site).member l.index).accesses, u.own = false → u.use.writes = true →
    ∃ q, u.place = some q ∧ ∀ x, den l.origin l.site l.index q x → x.overlaps p = false

/-- What protects a holder's place at each launch around the strand that uses
it: the strand's own side lists a place that covers it, or it is the side's
own storage, or the other member's view leaves it alone. Each is chosen
separately at each launch. -/
def FrozenBorrow.Order.Layers (c : C) (env : Env) (V : Views Q) (den : Denotes Q)
    (m : Machine P) (origin : StrandId) (p : Place) : Prop :=
  ∀ (b : MemberSite P) y z k l, b.Occurs c env m → b.Starts y k → b.Starts z l →
    k.index ≠ l.index → (y, k) ∈ m.members → (z, l) ∈ m.members → y <+: origin →
    (∃ a, AccessCovered V den m y k a ∧ a.place.covers p = true) ∨
      OwnRoot y p.root ∨ Ordinary.CallerLayer V den z l p

/-- One route by which the strand reaches `o` at `m` without reading a handle
in the step, with the layers of its ordinary holders at the horizon `n`. Every
layer speaks of this one route. -/
def FrozenBorrow.Order.Supported (c : C) (env : Env) (V : Views Q) (den : Denotes Q) (n m : Machine P)
    (actor : StrandId) (o : ObjId) : Prop :=
  ∃ ls, Retaining m actor ls o ∧
    ∀ l ∈ ls, ((∃ act x, l.place.root = .binding act x) ∨ ∃ u, l.place.root = .state u) →
      Layers c env V den n (m.originOf actor) l.place

theorem FrozenBorrow.Order.Supported.keeps {c : C} {env : Env} {V : Views Q} {den : Denotes Q}
    {n m : Machine P} {actor : StrandId} {o : ObjId} (h : Supported c env V den n m actor o) :
    Keeps m actor o :=
  h.imp fun _ => And.left

/-- Each row and each guard test the execution ran took the frozen values it
read under by reads of the handles or by a route that `kept` gives. -/
def RowsKeptBy (kept : Machine P → StrandId → ObjId → Prop) (c : C) (env : Env) (m : Machine P) : Prop :=
  (∀ (m₀ : Machine P) (st : Strand P) (f : Frame P) (callers : List (Frame P)) (s' : Store)
      (evs : List RowEvent) (ctl : Control P),
    StepTaken c env m m₀ st.id → st ∈ m₀.strands → st.mode = .run → st.pending = [] →
    st.frames = f :: callers →
    execRow st.reach (Code.rowAt c f.point f.act) m₀.store [] = .ok s' evs ctl →
    RowHandles (kept m₀ st.id) m₀ st f evs ctl) ∧
  ∀ (m₀ : Machine P) (st : Strand P) (f : Frame P) (callers : List (Frame P)) (o : ObjId) (h : Atomic)
      (seen : List (Held × Nat)) (next : P) (b : Bool) (reads : List Access),
    StepTaken c env m m₀ st.id → st ∈ m₀.strands → st.mode = .atomic o h seen next →
    st.frames = f :: callers → seen.length = h.words.length →
    evalTest (h.held o) (h.test (seen.map (·.1))) m₀.store [] = .ok (b, reads) →
    HandleSources (kept m₀ st.id) m₀ { st with holding := h.held o } f reads

theorem RowsKeptBy.mono {kept kept' : Machine P → StrandId → ObjId → Prop} {c : C} {env : Env} {m : Machine P}
    (hk : ∀ m₀ y o, kept m₀ y o → kept' m₀ y o) (h : RowsKeptBy kept c env m) : RowsKeptBy kept' c env m :=
  ⟨fun m₀ st f callers s' evs ctl t mem run idle frames row =>
      (h.1 m₀ st f callers s' evs ctl t mem run idle frames row).mono (hk _ _),
    fun m₀ st f callers o hd seen next b reads t mem mode frames len eq =>
      (h.2 m₀ st f callers o hd seen next b reads t mem mode frames len eq).mono (hk _ _)⟩

end

/-- What the execution under `env` reaching `m` gives chapter 12's
statements, each a fact of its own steps: the effect cover of its trace, that
the words its members read to find a place are written by no other member's
view, the sites it passed, the places its steps named, the layers of each route that
keeps a frozen value alive with no read of its handle, the count of handles at every
machine it passed through, tail transfers of a member's first frame only where
its view may leave, and no step that names a member's copy of a cell. -/
structure StepsFaithful {C P Q : Type} [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q)
    (den : Denotes Q) (m : Machine P) : Prop where
  covered : CoveredIn V den m
  positions : PositionReadsApart J V den
  sites : SitesFaithfulIn c J V den env m
  stayLocal : RowsStayLocalIn c env m
  layered : RowsKeptBy (FrozenBorrow.Order.Supported c env V den m) c env m
  counted : ∀ m₀, PassesThrough c env m m₀ → HandlesCountedIn m₀
  firstFrame : FirstFrameTailsIn c V env m
  names : CopiesUnnamedIn c env m

/-- Index the value domain by the part listed at the launch. The same address
can have different families in different executions. The original part stays
the index when a member redirects its accesses to a copy. -/
abbrev CellDomain := CellPart → Owned → Prop

/-- The values a member's copy of a cell may start from: for an operation, a
value of the cell's type `T`, and for a mark, a value or none [WAIT-2]. -/
def Family.Starts (T : Owned → Prop) : Family → Option Held → Prop
  | .op _ _, some (.owned v) => T v
  | .op _ _, _ => False
  | .mark _, _ => True

/-- How a member leaves a cell it accumulates, run once from `w₁` and once
from `w₂`, ending with `e₁` and `e₂`: by an operation, the row applied to each
start and to one contribution `d` of the cell's type `T`, the row taking the
cell's type as both operands [PAR-4]; by a mark, the mark in both, or each
start unchanged. -/
def Family.Leaves (T : Owned → Prop) :
    Family → Option Held → Option Held → Option Held → Option Held → Prop
  | .op _ combine, some (.owned u₁), some (.owned u₂), e₁, e₂ =>
    ∃ d, T d ∧ e₁ = some (.owned (combine u₁ d)) ∧ e₂ = some (.owned (combine u₂ d))
  | .op _ _, _, _, _, _ => False
  | .mark constant, w₁, w₂, e₁, e₂ =>
    (e₁ = some (.owned constant) ∧ e₂ = some (.owned constant)) ∨ (e₁ = w₁ ∧ e₂ = w₂)

/-- Strand `s` alone takes steps from one machine to another, each from a
machine of which `inside` holds. -/
inductive StepsAlone {C P : Type} [Code C P] (c : C) (env : Env) (s : StrandId)
    (inside : Machine P → Prop) : Machine P → Machine P → Prop where
  | refl (m : Machine P) : StepsAlone c env s inside m m
  | step (m m' m'' : Machine P) :
      inside m → stepBy c env m s = some m' → StepsAlone c env s inside m' m'' →
      StepsAlone c env s inside m m''

/-- A member runs without waiting for effects of absent strands. The host's
termination does not stop it either: the count of host effects at which the
host terminates [HOST-2] also counts the effects of strands that do not run
here. The outcomes and values still come from the same origins [EXEC-7]. -/
def Env.solo (env : Env) : Env :=
  ({ env.inOrder with inputs := { env.inputs with termination := none } } : Env).unordered

/-- The actual launch of this member, including the prefix before the site.
The later member need not be reachable from the entry in sequential order. -/
def MemberStart {C P : Type} [Code C P] (c : C) (env : Env) (m : Machine P)
    (y : StrandId) (k : MemberKey) (start : Machine P) : Prop :=
  ∃ before s, Reaches c env (Machine.start c) before ∧ stepBy c env before s = some start ∧
    Reaches c env start m ∧ (y, k) ∉ before.members ∧ (y, k) ∈ start.members ∧ k.taken = true

/-- Every enclosing taken view, including the member's own view. -/
def EnclosingCover {P Q : Type} (V : Views Q) (den : Denotes Q) (m : Machine P)
    (y : StrandId) (a : Access) : Prop :=
  ∀ z k, (z, k) ∈ m.members → k.taken = true → z <+: y → AccessCovered V den m z k a

/-- Row facts for the successful isolated step [GRAM-13, REF-1, REF-3,
WAIT-3, PAR-1]. In particular an input or host result cannot import a
reference, only a private word can be reached, and a frozen read or share
uses a handle. No interleaving is involved in these judgments. -/
def SoloRow {C P : Type} [Code C P] (c : C) (env : Env) (m : Machine P) (y : StrandId) : Prop :=
  ∀ st f fs store evs ctl, m.strand? y = some st → st.mode = .run → st.pending = [] →
    st.frames = f :: fs →
    execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl →
    ctl.waits = false ∧
    RowSources env m st f evs ctl ∧
    (∀ a ∈ RowEvent.accesses evs, a.shared = true → m.privateWord y a.place.root = true) ∧
    ∀ next, ctl ≠ .atomicEnd next

/-- Storage that is not a frozen value's or a word's. -/
def OrdinaryRoot : Root → Prop
  | .binding .. | .constant _ | .state _ => True
  | .frozen _ | .word _ => False

/-- `FrozenBorrow.Order.Layers` for a member run alone to `n` from its launch
`start` in the execution reaching `m`: the reason for retaining a physical
place may differ at every enclosing launch. The left cover can be a prefix of
the holder. It need not occur in the trace. -/
structure Ordinary.HolderLayers {C P Q : Type} [Code C P] (c : C) (env : Env) (V : Views Q) (den : Denotes Q)
    (start m n : Machine P) (y : StrandId) (st : Strand P) (p : Place) : Prop where
  localRoot : Local m y p
  ordinary : OrdinaryRoot p.root
  held : ∀ o, p.root = .state o → o ∈ st.reach.holding
  layer : ∀ (b : MemberSite P) z w k l, b.Occurs c env m → Reaches c env b.start start →
    b.Starts z k → b.Starts w l → k.index ≠ l.index →
    (z, k) ∈ start.members → (w, l) ∈ start.members → z <+: y →
    (∃ a : Access, a.place.covers p = true ∧ (w, l) ∈ n.members ∧ AccessCovered V den n z k a ∧
      ((∃ q, a.place.covers (st.reached q) = true) ∨ OwnRoot y a.place.root)) ∨
      OwnRoot z p.root ∨ CallerLayer V den w l p

/-- One route by which the member run alone keeps `o`, with the layers of that
same route's ordinary holders. -/
def Ordinary.SoloSupported {C P Q : Type} [Code C P] (c : C) (env : Env) (V : Views Q) (den : Denotes Q)
    (start m n : Machine P) (y : StrandId) (st : Strand P) (o : ObjId) : Prop :=
  ∃ ls, FrozenBorrow.Order.Retaining n y ls o ∧
    ∀ l ∈ ls, OrdinaryRoot l.place.root → HolderLayers c env V den start m n y st l.place

/-- The counterpart of `StepsFaithful.layered` for a member run alone. -/
def SoloLayers {C P Q : Type} [Code C P] (c : C) (env : Env) (V : Views Q) (den : Denotes Q)
    (start m n : Machine P) (y : StrandId) : Prop :=
  ∀ st f fs store evs ctl, n.strand? y = some st → st.mode = .run → st.pending = [] →
    st.frames = f :: fs →
    execRow st.reach (Code.rowAt c f.point f.act) n.store [] = .ok store evs ctl →
    RowHandles (Ordinary.SoloSupported c env V den start m n y st) n st f evs ctl

theorem SoloRow.endsNoStatement {C P : Type} [Code C P] {c : C} {env : Env} {m : Machine P} {y : StrandId}
    (h : SoloRow c env m y) : EndsNoStatement c m y :=
  fun st f fs store evs ctl look mode idle frames row =>
    (h st f fs store evs ctl look mode idle frames row).2.2.2

-- spec PAR-1 6e6508ccaafa8a0d
-- spec PAR-1 740f48ce4e640be2
-- spec PAR-2 002efe7ba637d7e3
/-- The one derivation is sound for a member's obligations, at each site the
execution under `env` reaching `m` passed: where it derives each obligation
of a member with no fact a member before it establishes [PAR-1], or of an
iteration with no fact another iteration establishes [PAR-2], that member,
executed alone with all orders open and overlapping nothing from the machine the site's step
started it in, takes no step that is not defined and makes only program
accesses its view, and that of each taken site around it, covers, and a frozen
value it reads by a borrow has a route whose layers those views declare, whichever
members before one of those have run. The obligations are the domains of the member's partial
operations and its calls' requirements, derived from the facts of the state
before the first member, which is that machine's, and those the member itself
establishes, so none rests on a step of another member. It is a fact of the
code and the derivation at the sites the execution at hand passed, which
parts L4 and L9 give at each step of part L14's induction: the derivation's
facts hold of a site's store where the steps before it have no race. It runs
the member overlapping nothing inside it, so that a site inside the member is
executed in order and the member's steps after that site are run too. -/
def ObligationsSound {C P Q : Type} [Code C P] (c : C) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (env : Env) (m : Machine P) : Prop :=
  ∀ y k start, MemberStart c env m y k start →
    J.obligations ((V k.origin k.site).member k.index) = .proved →
    ∀ n, StepsAlone c env.solo y (fun _ => True) start n →
      (∀ why, stepStrand c env.solo n y ≠ .stop (.stuck why)) ∧
      SoloRow c env n y ∧ CopyNamesApart c n y ∧
      (∀ (i : Nat) (e : Event) (a : Access), n.trace[i]? = some e → y <+: e.origin →
        e.kind = .access a → n.objectReleaseAt i = false → EnclosingCover V den n y a) ∧
      SoloLayers c env V den start m n y

/-- The record installed at offset k of the new members, before any
later launch can extend the list. -/
def OrderedMember {P : Type} (m after : Machine P) (o y : StrandId) (k : Nat) : Prop :=
  after.members[m.members.length + k]? = some (y, ⟨o, (m.counts o).sites, k, false⟩)

/-- Until the first turn of this frame, earlier members may run and leave
cleanup pending. No step starting with this frame ready belongs to the prefix,
even if the step emits no event and leaves the point unchanged. -/
inductive BeforeMember {C P : Type} [Code C P] (c : C) (env : Env) (s : StrandId)
    (stack : List (Frame P)) : Machine P → Machine P → Prop where
  | here (m : Machine P) (st : Strand P) : m.strand? s = some st → st.frames = stack →
      st.pending = [] → st.mode = .run → BeforeMember c env s stack m m
  | earlier (m u n : Machine P) (src : StepSource) (st : Strand P) (above : List (Frame P)) :
      m.strand? s = some st → st.frames = above ++ stack → (above ≠ [] ∨ st.pending ≠ []) →
      stepAt c env m src = some u → BeforeMember c env s stack u n → BeforeMember c env s stack m n

/-- What part L2 gives of each cell a site lists, from the construct table's
dataflow [PAR-4], with `T` the values of each cell's type: a write of the
cell is the row applied to the value read from it and to a value that reads
no cell the members accumulate, or the one mark, and a read of the cell
reaches only those writes. Stated of the machine: in an execution that
overlaps nothing, member `k` of a site, from its first turn until it
returns, executed alone once with the cell holding `w₁` and once with it
holding `w₂`, any two values its copy may start from (`Family.Starts`), makes
the same events, leaves every place apart from the cell the same, and leaves
the cell as its family says (`Family.Leaves`). Of a family of cells it varies
one cell at a time. It is a fact of the code, not
of one execution: it runs a member apart from the execution that reaches its
site. For `SiteCode` it is owed (#2152): `siteCode_touchesAccumulate` gives
which statements touch a listed cell, and `follow_runs` compares the runs once
each step is known to be one of those or to touch none. -/
def CellsAccumulate {C P : Type} [Code C P] (c : C) (T : CellDomain) : Prop :=
  ∀ (env : Env) (m m₀ m₁ m₂ : Machine P) (st st₁ : Strand P) (f g : Frame P)
      (callers rest : List (Frame P)) (s' : Store) (accs : List RowEvent)
      (members : List (P × List (String × Held))) (cells : List Cell) (next : P) (k : Nat) (x : CellPart)
      (w₁ w₂ : Option Held) (store₁ store₂ : Store),
    Reaches c env.inOrder (Machine.start c) m → m.strand? st.id = some st → st.mode = .run →
    st.pending = [] → st.frames = f :: callers →
    execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok s' accs (.overlap members cells next) →
    stepBy c env.inOrder m st.id = some m₀ →
    OrderedMember m m₀ f.origin g.origin k →
    BeforeMember c env.inOrder st.id (g :: rest) m₀ m₁ →
    m₁.strand? st.id = some st₁ → st₁.frames = g :: rest →
    g.origin = f.origin ++ [(m.counts f.origin).started + k] → g.act = (g.origin, 0) →
    (∀ e ∈ m₁.trace.toList, ¬ g.origin <+: e.origin) →
    x.In cells → x.family.Starts (T x) w₁ → x.family.Starts (T x) w₂ →
    m₁.store.put x.cell w₁ = some store₁ → m₁.store.put x.cell w₂ = some store₂ →
    StepsAlone c env.inOrder st.id (fun u => ∃ y, u.strand? st.id = some y ∧ rest.length < y.frames.length)
      { m₁ with store := store₁ } m₂ →
    (∃ st₂, m₂.strand? st.id = some st₂ ∧ st₂.frames = rest) →
    ∃ m₂', StepsAlone c env.inOrder st.id
        (fun u => ∃ y, u.strand? st.id = some y ∧ rest.length < y.frames.length)
        { m₁ with store := store₂ } m₂' ∧
      (∃ st₂', m₂'.strand? st.id = some st₂' ∧ st₂'.frames = rest) ∧ m₂'.trace = m₂.trace ∧
      (∀ q, x.cell.overlaps q = false → m₂'.store.get? q = m₂.store.get? q) ∧
      x.family.Leaves (T x) w₁ w₂ (m₂.store.get? x.cell) (m₂'.store.get? x.cell)

-- spec PAR-4 ce48f978ad046b8d
/-- A row of the operation table with an accumulation identity: its
operation and its identity. -/
structure AccRow where
  op : Owned → Owned → Owned
  identity : Owned

-- spec PAR-4 ce48f978ad046b8d
/-- At a type, the values `T`, at which the row has an accumulation identity
[OP-17]: the row takes the type as both operands and result, so `T` holds the
identity and is closed under the row [PAR-4]; and on `T` the row is
associative and commutative with the identity on both sides. Totality and no
domain obligation are its being a function of `Owned`. -/
def AccRow.Lawful (r : AccRow) (T : Owned → Prop) : Prop :=
  T r.identity ∧ (∀ a b, T a → T b → T (r.op a b)) ∧
    (∀ a b c, T a → T b → T c → r.op (r.op a b) c = r.op a (r.op b c)) ∧
    (∀ a b, T a → T b → r.op a b = r.op b a) ∧ ∀ a, T a → r.op r.identity a = a

/-- A cell's family is lawful at its type's values `T`: an operation
accumulation's row at `T` [OP-17, PAR-4]; a mark at any type. -/
def Family.Lawful (T : Owned → Prop) : Family → Prop
  | .op identity combine => (AccRow.mk combine identity).Lawful T
  | .mark _ => True

/-- A cell holds a value of its type `T` where its site is reached: an
operation accumulation's row is applied to the value read from the cell
[PAR-4]; a mark writes its value whatever the cell held. -/
def Family.Holds (T : Owned → Prop) : Family → Option Held → Prop
  | .op _ _, some (.owned v) => T v
  | .op _ _, _ => False
  | .mark _, _ => True

/-- The default of the keyed component a read gives (`Sparse.numbers`). -/
def keyedRead : Option Held → Option EntryDefault
  | some (.owned (.keyed s)) => some s.numbers
  | _ => none

/-- The default of the keyed component the last step of a place selects into,
where it selects into one. -/
def Store.selectsEntry (s : Store) (p : Place) : Option EntryDefault :=
  if p.path.isEmpty then none else keyedRead (s.get? ⟨p.root, p.path.dropLast⟩)

/-- Whether the component a place selects into takes a value there: a map's
entry holds only `Option` values [PRE-1]. -/
def Store.takesAt (s : Store) (p : Place) (v : Owned) : Bool :=
  (s.selectsEntry p).all fun numbers =>
    (Sparse.pack numbers (p.path.getLast?.getD 0) (some v)).isSome

/-- The type of a pending reduction target at its reached address.
A map entry has type Option<V> [PRE-1, OP-4]. This constrains the values
of the cell type at a join even for a mark into a vacant place [PAR-4].
The family laws alone say nothing about the shape of those values. -/
def CellPart.EntryTypeAtJoin {C P : Type} [Code C P] (c : C) (env : Env) (m : Machine P)
    (starter : Strand P) (cells : List Cell) (next : P) (x : CellPart) (T : Owned → Prop) : Prop :=
  ∀ (u : Machine P) (st : Strand P) (ids : List StrandId),
    PassesThrough c env m u → u.strand? starter.id = some st →
    st.frames = starter.frames → st.reach = starter.reach → st.mode = .joining ids cells next →
    ∀ v, T v → u.store.takesAt (st.reached x.cell) v = true

/-- Every place the cells of a site stand for, at each site the execution
reaching `m` passes, is of a lawful family at its type's values and holds, as
the strand that reaches the site reaches it, a value of that type (part L3). An
element of a family may hold nothing: the row need not know which elements an
array has (`MemberSite.Uses`).
For `SiteCode` it is owed (#2186); the laws of each listed cell's family are
proved (`Varied.family_lawful`). -/
def CellsLawfulIn {C P : Type} [Code C P] (c : C) (T : CellDomain) (env : Env)
    (m : Machine P) : Prop :=
  ∀ (m₀ : Machine P) (st : Strand P) (f : Frame P) (callers : List (Frame P)) (s' : Store)
      (accs : List RowEvent) (members : List (P × List (String × Held))) (cells : List Cell) (next : P)
      (x : CellPart),
    PassesThrough c env m m₀ → st ∈ m₀.strands → st.mode = .run → st.pending = [] →
    st.frames = f :: callers →
    execRow st.reach (Code.rowAt c f.point f.act) m₀.store [] = .ok s' accs (.overlap members cells next) →
    x.In cells → x.family.Lawful (T x) ∧
      (x.family.Holds (T x) (s'.get? (st.reached x.cell)) ∨
        x.sub ≠ [] ∧ s'.get? (st.reached x.cell) = none) ∧
      x.EntryTypeAtJoin c env m st cells next (T x)

/-! ## The cells of an actual launch -/

section
variable {C P Q : Type} [Code C P]

/-- Each entry that the machine starts has a view whose obligations were
proved. An empty or shorter run view cannot supply the default member. -/
theorem MemberSite.unbarredOfFit {b : MemberSite P} {c : C} {env : Env} {m : Machine P}
    {J : Judges Q} {V : Views Q} {den : Denotes Q} (launch : b.Occurs c env m)
    (fit : LaunchesFitIn c J V den env m) (permitted : PermittedChoice J V env)
    {i : Nat} (hi : i < b.entries.length) :
    ((V b.frame.origin (b.before.counts b.frame.origin).sites).member i).barred J = false := by
  obtain ⟨reach, present, run, pending, ⟨fs, frames⟩, ⟨evs, row⟩, taken, step, rest⟩ := launch
  have atSite : PassesThrough c env m b.before :=
    ⟨reach, .step _ _ _ (.strand b.starter.id) step rest⟩
  have listed : b.starter ∈ b.before.strands := List.mem_of_find?_eq_some present
  have fits := (fit b.before b.starter b.frame fs b.store evs b.entries b.cells b.next
    atSite listed run pending frames row).1
  rw [taken] at fits
  exact SiteView.unbarred _ J fits (permitted _ _ taken) hi

theorem MemberSite.unbarred {b : MemberSite P} {c : C} {env : Env} {m : Machine P}
    {J : Judges Q} {V : Views Q} {den : Denotes Q} (launch : b.Occurs c env m)
    (faithful : SitesFaithfulIn c J V den env m) (permitted : PermittedChoice J V env)
    {i : Nat} (hi : i < b.entries.length) :
    ((V b.frame.origin (b.before.counts b.frame.origin).sites).member i).barred J = false :=
  MemberSite.unbarredOfFit launch faithful.1 permitted hi

/-- Some member, run alone from the launch, makes an access under its copy of
the part. -/
def MemberSite.Touched (b : MemberSite P) (c : C) (env : Env) (x : CellPart) : Prop :=
  ∃ y k u, (y, k) ∈ b.start.members ∧ (y, k) ∉ b.before.members ∧
    StepsAlone c env.solo y (fun _ => True) b.start u ∧
    ∃ e ∈ u.trace.toList.drop b.start.trace.size, ∃ a, e.kind = .access a ∧
      (x.copy (y, 0)).covers a.place = true

/-- The parts of its cells that a site's join may combine: a cell that is one
place, and each element of a family that some member accumulates into. What a
join needs of a target is asked of these alone. An inner site can so list a
family of a whole matrix where each member of the site around it works on a
row, which is all its view covers. -/
def MemberSite.Uses (b : MemberSite P) (c : C) (env : Env) (x : CellPart) : Prop :=
  x.In b.cells ∧ (x.sub = [] ∨ b.Touched c env x)

/-- A site that lists no cell combines nothing. -/
theorem MemberSite.uses_none {b : MemberSite P} (none_ : b.cells = []) {c : C} {env : Env} {x : CellPart} :
    ¬ b.Uses c env x := fun h => by
  have in_ := h.1
  rw [none_] at in_
  exact (CellPart.in_nil x).mp in_

/-- The join uses the starter's existing copies. It reads even an operation
cell to which no child contributes, where the cell is one place. A listed mark
may write its constant and never needs the old value [WAIT-2, PAR-4]. -/
def CellPart.reductionAccesses (r : StrandReach) (x : CellPart) : List Access :=
  let p := x.cell.redirectBy r.redirect
  let write : Access := { kind := .write, place := p }
  match x.family with
  | .op _ _ => [{ kind := .read, place := p }, write]
  | .mark _ => [write]

/-- The join's accesses at a cell that is one place. -/
def Cell.reductionAccesses (r : StrandReach) (cl : Cell) : List Access := (cl.part 0).reductionAccesses r

/-- Locations and rights at launch, before the child redirects. The view
that permits the enclosing site must include even a potential mark.
`CellsLawfulIn` supplies the operation value at the post-row store. All of it
is asked only of the parts the join may combine (`MemberSite.Uses`). -/
def MemberSite.Targets (b : MemberSite P) (c : C) (env : Env) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) : Prop :=
  (∀ x z : CellPart, b.Uses c env x → b.Uses c env z → x ≠ z →
    (b.starter.reached x.cell).overlaps (b.starter.reached z.cell) = false) ∧
  ∀ x : CellPart, b.Uses c env x →
    (match x.family with
     | .mark v => T x v ∧
       (b.store.get? (b.starter.reached x.cell) = none ∨
         ∃ w, b.store.get? (b.starter.reached x.cell) = some (.owned w) ∧ T x w)
     | .op _ _ => True) ∧
    ∀ a ∈ x.reductionAccesses b.starter.reach,
      LocalTo [b.before.store] b.frame.act b.starter.reach.redirect a.place ∧
      a.defined b.store (if a.writes then b.starter.writes else b.starter.reach.holding) = true ∧
      EnclosingCover V den b.before b.frame.origin a

theorem MemberSite.targets_none {b : MemberSite P} (none_ : b.cells = []) {c : C} {env : Env} {V : Views Q}
    {den : Denotes Q} {T : CellDomain} : b.Targets c env V den T :=
  ⟨fun _ _ h => absurd h (uses_none none_), fun _ h => absurd h (uses_none none_)⟩

/-- Change only the initial copies. Include the actual launch verbatim:
rewriting an unchanged binding can reorder the store's roots. A family's copy
keeps each element's payload slot. A map entry can exist but refuse a scalar write. -/
def MemberSite.CopyStarts (b : MemberSite P) (T : CellDomain) (y : StrandId)
    (s : Store) : Prop :=
  (s = b.start.store ∨ ∃ init : Nat → Option Held,
    s = (List.range b.cells.length).foldl (fun store i =>
      store.setRoot (copyPlace (y, 0) i).root (init i)) b.start.store) ∧
  ∀ x : CellPart, x.In b.cells →
    let w := s.get? (x.copy (y, 0))
    x.family.Starts (T x) w ∧ (w = none ∨ ∃ v, w = some (.owned v) ∧ T x v) ∧
      (x.sub = [] ∨ s.placeExists (x.copy (y, 0)) = true ∧ s.selectsEntry (x.copy (y, 0)) = none)

/-- A child leaves the starter's target alone. For an access under its
own copy, putting the suffix back on the original cell and then reaching
it on the starter must give the same place as extending the target.
An enclosing redirection can cover a field without covering its record. -/
def CellPart.copyAccess (x : CellPart) (r : StrandReach) (y : StrandId) (p : Place) : Bool :=
  let target := x.cell.redirectBy r.redirect
  !p.overlaps target &&
    (!(x.copy (y, 0)).covers p ||
      (Place.mk x.cell.root (x.cell.path ++ p.path.drop x.sub.length)).redirectBy r.redirect ==
        ⟨target.root, target.path ++ p.path.drop x.sub.length⟩)

/-- `CellPart.copyAccess` at a cell that is one place. -/
def Cell.copyAccess (cl : Cell) (r : StrandReach) (y : StrandId) (i : Nat) (p : Place) : Bool :=
  (cl.part i).copyAccess r y p

/-- Dataflow of one child [PAR-4] as a relation on its isolated executions.
Vary the initial copies together. Old values can flow through private
temporaries, never into control, effects or other storage, nor into the walk
of an object the child creates: in order the starter creates it from the
cell's value, and the two objects would release in different orders
(`walkByCell`, `Fixtures/SerialRows.lean`). From any copies
no row of the child ends an atomic statement: `SoloRow` says it of the run
from the launch alone, and a member that ran its starter's end would leave
the record and trace of one that went on (`endsStarters`,
`Fixtures/SerialShared.lean`). An access of the child's copy of a cell lies
under one of the places the cell stands for. At return each copy has the same
contribution in both runs, including no mark. Neither run performs a join. -/
def MemberSite.Contributions (b : MemberSite P) (c : C) (env : Env)
    (T : CellDomain) : Prop :=
  ∀ y k, (y, k) ∈ b.start.members → (y, k) ∉ b.before.members →
    (∀ x : CellPart, x.In b.cells → b.start.store.get? (x.copy (y, 0)) = x.family.initialCopy) ∧
    b.CopyStarts T y b.start.store ∧
    ∀ s t, b.CopyStarts T y s → b.CopyStarts T y t →
    ∀ u, StepsAlone c env.solo y (fun _ => True) { b.start with store := s } u →
      (CopyNamesApart c u y ∧ EndsNoStatement c u y) ∧
      ∃ v, StepsAlone c env.solo y (fun _ => True) { b.start with store := t } v ∧
        v.strand? y = u.strand? y ∧ v.trace = u.trace ∧ v.origins = u.origins ∧
        (v.objects = u.objects ∧ v.walks = u.walks) ∧ v.store.acts = u.store.acts ∧
        (∀ p : Place, (∀ a n, p.root = .binding a n → ¬ y <+: a.1) →
          v.store.get? p = u.store.get? p) ∧
        (∀ e ∈ u.trace.toList.drop b.start.trace.size, ∀ a, e.kind = .access a →
          (∀ x : CellPart, x.In b.cells → x.copyAccess b.starter.reach y a.place = true) ∧
          ∀ i, i < b.cells.length → a.place.root = (copyPlace (y, 0) i).root →
            ∃ x : CellPart, x.In b.cells ∧ x.index = i ∧ (x.copy (y, 0)).covers a.place = true) ∧
        (∀ st, u.strand? y = some st → st.completed = true →
          ∀ x : CellPart, x.In b.cells →
            let p := x.copy (y, 0)
            x.family.Leaves (T x) (s.get? p) (t.get? p) (u.store.get? p) (v.store.get? p))

/-- Every handle the store holds names a live object [EXEC-2]: no step
installs a handle of an object whose life has ended. Counting live
objects alone misses such a handle. -/
def StoredHandlesLive (m : Machine P) : Prop :=
  ∀ h ∈ m.store.roots, ∀ o ∈ h.2.handleList, ∃ ob, m.obj? o = some ob ∧ ob.live = true

/-- Ownership of the handles a release will end and its type walk [EXEC-2,
EXEC-6, STOR-3]. The last handle queues a separate object step. Its
pending state may differ between an actual and an isolated execution. -/
def MemberResources (m : Machine P) (st : Strand P) : Prop :=
  StoredHandlesLive m ∧
  match st.pending with
  | .release p walk :: _ =>
    (∀ v, m.store.get? p = some (.owned v) → (walk v).Perm v.handles) ∧
    (∀ o ob, m.obj? o = some ob → ob.live = false → p.root = ob.kind.root o →
      m.store.root? p.root ≠ none)
  | .endOfLife o r :: _ =>
    r = none ∧ ∃ ob walk, m.obj? o = some ob ∧ ob.live = true ∧ ob.handles = 0 ∧
      m.walk? o = some walk ∧ m.store.root? (ob.kind.root o) ≠ none
  | .drop _ :: _ | [] => True

/-- Whether `o` is a frozen or one-word object. -/
def Machine.unshared {P : Type} (m : Machine P) (o : ObjId) : Bool := (m.obj? o).any (·.kind != .shared)

/-- Whether a step a strand owes is part of the cleanup of a frozen or
one-word object: its end of life, or the release of its root after it. -/
def Machine.cleanupEntry {P : Type} (m : Machine P) : Pending → Bool
  | .endOfLife o _ => m.unshared o
  | .release p _ => (m.cleanupObject? p).any m.unshared
  | .drop _ => false

/-- The cleanup of frozen and one-word objects ends exactly the handles the
released values hold, whichever strand does it and wherever it stands in that
strand's queue [EXEC-2, EXEC-6, STOR-3]: every stored handle names a live
object; each live frozen or one-word object has a value and a walk that lists
the value's handles; and every such cleanup a strand owes is owned as
`MemberResources` says it of the step owed next. The head of a queue is not
enough: a cleanup behind one that is not defined is never a strand's next
step, though it may be done before that one (`Machine.drain`). -/
structure CleanupOwned (m : Machine P) : Prop where
  live : StoredHandlesLive m
  objects : ∀ (o : ObjId) (ob : Obj), m.obj? o = some ob → ob.kind ≠ .shared → ob.live = true →
    ∃ walk v, m.walk? o = some walk ∧ m.store.root? (ob.kind.root o) = some (.owned v) ∧
      (walk v).Perm v.handles
  queued : ∀ st ∈ m.strands, ∀ x ∈ st.pending, m.cleanupEntry x = true →
    MemberResources m { st with pending := [x] }

/-- The source premises specific to the member simulation. Each ranges
over launches or ownership facts of the prefix at hand. -/
structure MemberFacts (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P) : Prop where
  separation : SeparationSound J V den
  obligations : ObligationsSound c J V den env m
  permitted : PermittedChoice J V env
  values : StartArgsAreValues c
  inexhaustible : NoExhaustion env
  reached : Reaches c env (Machine.start c) m
  faithful : StepsFaithful c env J V den m
  lawful : CellsLawfulIn c T env m
  sites : ∀ b : MemberSite P, b.Occurs c env m → b.Targets c env V den T ∧ b.Contributions c env T
  resources : ∀ n, PassesThrough c env m n → ∀ st ∈ n.strands, st.member = true →
    MemberResources n st
  /-- Run alone from its actual launch, a member keeps every stored handle
  live and every live object's count at the handles held, at each machine
  through its cleanup and its return [EXEC-2]. An isolated run from a
  reinstalled copy owes neither. -/
  soloHandles : ∀ y k start, MemberStart c env m y k start →
    ∀ n, StepsAlone c env.solo y (fun _ => True) start n → StoredHandlesLive n ∧ HandlesCountedIn n

/-- `env'` takes no site `env` does not take, and differs from `env` otherwise
only in the four orders of its inputs. -/
structure Env.Within (env' env : Env) : Prop where
  choice : ∀ o n, env'.overlap o n = true → env.overlap o n = true
  exhaust : env'.exhaust = env.exhaust
  hostOutcome : env'.inputs.hostOutcome = env.inputs.hostOutcome
  hostWrites : env'.inputs.hostWrites = env.inputs.hostWrites
  termination : env'.inputs.termination = env.inputs.termination
  inputValue : env'.inputs.inputValue = env.inputs.inputValue
  maps : env'.inputs.maps = env.inputs.maps

/-- The premises of the members hold at every machine of every execution that
takes no more sites than `env` does, whatever its orders (`Env.Within`), and
no strand is stuck there: of the execution at hand, of the one that overlaps nothing, and of those that
take only the sites up to one level of nesting, which the proof that a taken
execution gives the in-order result passes through. The statements that say
so take it: `PermissionKeepsInOrder`, `HostEffectsFollowSharedState`,
`NonCompletingIteration` and the pieces of their simulation. The absence of
races does not: `ChapterTwelveRaceFree` takes the facts of the execution at
hand alone, so part L14's induction on an execution needs no fact of another
one.

That no strand is stuck is what the safety theorem concludes of each of these
executions (`SafeRunsUnderEnv`), and no proof of safety takes these facts. A
member can write a reference into its copy, a whole binding, where in order the
cell is a part of a value and holds none, so only the execution in order is
stuck (`Fixtures/NestingLevels.lean`, `refInCell`).

The views and what their places stand for are those of the machine reached.
`Views` names a site by the origin that reaches it and how many it reached
before, and which site that is depends on the execution: another order of the
shared effects may give a context another value to branch on. So one view of
a key need not fit every execution (`Fixtures/ConcurrencyCounterexamples.lean`,
`orderedSite`). -/
def ChoiceFaithful (c : C) (env : Env) (J : Judges Q) (T : CellDomain) : Prop :=
  ∀ (env' : Env) (m : Machine P), env'.Within env → Reaches c env' (Machine.start c) m →
    (∃ (V : Views Q) (den : Denotes Q), MemberFacts c env' J V den T m) ∧
      ∀ s why, stepStrand c env' m s ≠ .stop (.stuck why)

/-- What the rearrangement of an execution takes of the handles at a machine
it reaches, besides `MemberFacts`. The first field is the premise the overlap
permission gives [PAR-1]; no other premise repeats it. -/
structure HandleFacts (c : C) (env : Env) (m : Machine P) : Prop where
  members : MembersEndNoOutsideShared c env m
  frozen : FrozenHoldsNoShared m
  /-- `MemberFacts.resources` says what the next step of a member's queue
  releases. A context outside the site may end an object's last handle too, and
  the cleanup may stand behind other steps. -/
  owed : CleanupOwned m

/-- `HandleFacts` at every machine of every execution that takes no more
sites than `env` does, whatever its orders, as `ChoiceFaithful` has
`MemberFacts`. The pieces that rearrange an execution take it
(`TakenFaithful`), and so do the three simulation statements; the piece that
compares a serial execution with one that overlaps nothing does not. -/
def HandlesFaithful (c : C) (env : Env) : Prop :=
  ∀ (env' : Env) (m : Machine P), env'.Within env → Reaches c env' (Machine.start c) m → HandleFacts c env' m

end

theorem Env.Within.refl (env : Env) : env.Within env :=
  ⟨fun _ _ h => h, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Env.Within.trans {a b d : Env} (h : a.Within b) (h' : b.Within d) : a.Within d :=
  ⟨fun o n t => h'.choice o n (h.choice o n t), h.exhaust.trans h'.exhaust, h.hostOutcome.trans h'.hostOutcome,
    h.hostWrites.trans h'.hostWrites, h.termination.trans h'.termination, h.inputValue.trans h'.inputValue,
    h.maps.trans h'.maps⟩

theorem ChoiceFaithful.within {C P Q : Type} [Code C P] {c : C} {env env' : Env} {J : Judges Q}
    {T : CellDomain} (h : ChoiceFaithful (P := P) c env J T) (w : env'.Within env) :
    ChoiceFaithful (P := P) c env' J T :=
  fun e m we r => h e m (we.trans w) r

/-- Where the trusted base reports no exhaustion, opening the orders leaves
the choice and everything else as it was. -/
theorem Env.Within.unordered {env : Env} (h : NoExhaustion env) : env.unordered.Within env :=
  ⟨fun _ _ t => t, funext fun s => funext fun n => (h s n).symm, rfl, rfl, rfl, rfl, rfl⟩

/-- No strand owes a step of an operation it began (`Strand.pending`):
between two steps of an object's cleanup some strand does. -/
def Machine.OwesNothing {P : Type} (m : Machine P) : Prop :=
  ∀ st ∈ m.strands, st.pending = []

/-- Every taken site is past its join and no strand owes a step. A strand may
end the execution at any machine of another one [EXEC-8], also before a
site's join, when every member may have completed and still has its bindings
and its copies in the store, which in order each member's return takes out
[WAIT-2]. So the stores of a taken execution and of one that overlaps nothing
are compared here, and not wherever every member completed
(`Fixtures/CleanupTransfer.lean`). -/
structure Machine.Settled {P : Type} (m : Machine P) : Prop where
  complete : MembersComplete m
  joined : ∀ (y : StrandId) (k : MemberKey), (y, k) ∈ m.members → k.taken = true →
    ∀ st ∈ m.strands, st.mode.joins y = false
  owes : m.OwesNothing

/-- A list that interleaves two lists, keeping the order of each. -/
inductive Merge {α : Type} : List α → List α → List α → Prop where
  | nil : Merge [] [] []
  | left (a : α) {l r out : List α} : Merge l r out → Merge (a :: l) r (a :: out)
  | right (b : α) {l r out : List α} : Merge l r out → Merge l (b :: r) (b :: out)

/-- An event's kind as the history shows it [EXEC-7]: a host call that does
not wait without the accesses its step made. Those are the state the call
reaches, which [HOST-1]'s order reads (`HostConflict`), and a member's
accesses of a cell it accumulates reach its own copy when its site is taken,
so they are no part of what the execution shows. -/
def EvKind.observed : EvKind → EvKind
  | .hostNow fn args k v ws _ => .hostNow fn args k v ws []
  | k => k

/-- An event as the history of an execution that overlaps nothing gives it:
its origin and its kind as the history shows it, whatever strand executed
it. -/
def Event.proj (e : Event) : StrandId × EvKind :=
  (e.origin, e.kind.observed)

/-- The accesses of a host event. -/
def EvKind.hostAccesses : EvKind → List Access
  | .hostNow _ _ _ _ _ accesses => accesses
  | _ => []

/-- Two host events reach state both reach, with at least one write. -/
def HostConflict (a b : EvKind) : Prop :=
  ∃ x ∈ a.hostAccesses, ∃ y ∈ b.hostAccesses, x.overlaps y = true ∧ (x.writes || y.writes) = true

/-- Origin `x` executes for a member of a site `m` took and origin `y`
executes outside it: `y` is not under the member's origin, and is not the
origin that reached the site, whose strand is joining the members [WAIT-2].
Two members of one taken site are each outside the other. Another proper
prefix of the member's origin is outside it: a starting call gives its strand
an origin under the starter's, and the starter runs beside it, so its host
effects may come between a member's [WAIT-3, HOST-1]; the origin that reached
an enclosing site takes no step while the members run. -/
def OutsideMember {P : Type} (m : Machine P) (x y : StrandId) : Prop :=
  ∃ (z : StrandId) (k : MemberKey), (z, k) ∈ m.members ∧ k.taken = true ∧ z <+: x ∧ ¬ z <+: y ∧
    y ≠ k.origin

/-- Two origins whose relative place a taken member's overlap may change:
one executes for a member of a taken site and the other outside it
[HOST-1]. -/
def Exchangeable {P : Type} (m : Machine P) (x y : StrandId) : Prop :=
  OutsideMember m x y ∨ OutsideMember m y x

-- spec HOST-1 27c7fe7d5a002a4d
-- spec HOST-1 3f317845584bc85e
-- spec HOST-1 99233ef3764e5619
/-- The order of host effects [HOST-1], between the history `h₀` of an
execution that overlaps nothing and the history `h` of one whose taken sites
`m` records: `h` reaches `h₀`'s order, as the history shows it
(`Event.proj`), by exchanging adjacent host events only of a taken member and
an origin outside it, and only when the accesses those events made do not
overlap with a write. Those are the accesses of the execution `m` records, in
which a member's accesses of a cell it accumulates reach its own copy, as
[PAR-1] counts a pair of accumulating accesses as no conflict. So an order
between two host operations exists only through state both reach, and a
program that needs two ordered passes both through one owner whose state both
reach. -/
def HostOrderAdmits {P : Type} (m : Machine P) (h₀ h : List Event) : Prop :=
  ∃ h₁, Swaps (fun (a b : Event) => Exchangeable m a.origin b.origin ∧ ¬ HostConflict a.kind b.kind) h h₁ ∧
    h₁.map Event.proj = h₀.map Event.proj

/-- An environment `env'` that differs from `env` only in the relative
places, in its orders, of an origin of a member of a site `m` took and an
origin outside that member: the same host outcomes and writes, the same
termination, input values, map positions, storage costs and trusted base.
The order in which the handles of a frozen object or a one-word cell end is
free: the origin that ends the last one owes the cleanup, whose own ends of
handles are then of that origin, so an exchange of two members' ends moves
those to another origin (`Fixtures/CleanupTransfer.lean`). Of a shared
object only the relative places change. The order of a release is the
code's, which the step that owes it carries [STOR-3]. -/
def MemberReordering {P : Type} (m : Machine P) (env env' : Env) : Prop :=
  let swapped := Swaps (Exchangeable m)
  env'.inputs.hostOutcome = env.inputs.hostOutcome ∧ env'.inputs.hostWrites = env.inputs.hostWrites ∧
    env'.inputs.termination = env.inputs.termination ∧ env'.inputs.inputValue = env.inputs.inputValue ∧
    env'.inputs.maps = env.inputs.maps ∧ env'.exhaust = env.exhaust ∧
    swapped env.inputs.hostOrder env'.inputs.hostOrder ∧
    swapped env.inputs.sharedOrder env'.inputs.sharedOrder ∧
    swapped env.inputs.firstEnd env'.inputs.firstEnd ∧
    ∀ o, (∀ ob, m.obj? o = some ob → ob.kind = .shared) →
      swapped (env.inputs.handleEndOrder o) (env'.inputs.handleEndOrder o)

-- spec PAR-1 2c5f21deeda384ab
/-- [PAR-1] separates program accesses of different members of a taken
site. A conflict with object cleanup needs the handle order of [EXEC-4]
in `ChapterTwelveRaceFree`, and so has one in the value of a frozen object,
where two places the site's judgment separates may meet. -/
def PermissionSeparates : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (m : Machine P),
    SeparationSound J V den → PositionReadsApart J V den → PermittedChoice J V env →
    Reaches c env (Machine.start c) m → CoveredIn V den m → SitesFaithfulIn c J V den env m →
    CopiesUnnamedIn c env m →
    ∀ (i j : Nat) (e e' : Event), m.trace[i]? = some e → m.trace[j]? = some e' →
      Apart m e.origin e'.origin → m.objectReleaseAt i = false → m.objectReleaseAt j = false →
      (∀ a, e.kind = .access a → a.place.root.isFrozen = false) → conflict m.trace i j = false

-- spec LEAD.overlap-permission 067873b7dc8e1da2
-- spec PAR-1 a53e44f372cd968a
-- spec PAR-1 900d25299ffe4cf7
-- spec PAR-2 b4676eaf61efccad
/-- The lead block of "Overlap permission" and [PAR-1]: taking a permission
changes no observable. (a) Under one environment, each final execution that
overlaps nothing and in which every member returned is matched by a final
execution of the permitted choice with the same store, the same end and the
same history. (b) Each final execution of the permitted choice that is past
the join of every taken site and leaves no strand owing a step
(`Machine.Settled`), whose inputs' orders name every ordered effect it took
[EXEC-7], and which the host has not terminated (`HostTerminated`), is
matched by a final execution that overlaps nothing, under an environment
that reorders only taken members' places in the orders, with the same store
and end, and a history whose host effects follow [HOST-1]. Every
endpoint is evaluated once and each member executes once in both, so a
permission changes only the order of the members and how each cell's
contributions are combined [PAR-2]. [PAR-1] promises each place's in-order
value at the end of the members; a final execution that stops before that,
because a member does not complete or another strand ends the execution, is `NonCompletingIteration`'s, whose later members may still run
when the site is taken. Both directions take the members' premises of every
execution that takes no more sites (`ChoiceFaithful`): the premises of the
execution at hand say nothing of the other choice's, whose member may read
another path (`Fixtures/ConcurrencyCounterexamples.lean`). They also take
that no member ends a handle of a shared object it was given
(`HandlesFaithful`): the order of two such ends decides which close receives
the state (`Fixtures/CleanupTransfer.lean`, `closesSee`). -/
def PermissionKeepsInOrder : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q)
    (T : CellDomain),
    ChoiceFaithful (P := P) c env J T → HandlesFaithful (P := P) c env →
    (∀ m, Reaches c env.inOrder (Machine.start c) m → Final c env.inOrder m → MembersReturned m →
      ∃ m', Reaches c env (Machine.start c) m' ∧ Final c env m' ∧ SameStore m.store m'.store ∧
        m'.ended = m.ended ∧ (history m.trace).map Event.proj = (history m'.trace).map Event.proj) ∧
    (∀ m, Reaches c env (Machine.start c) m → OrdersCover env m → ¬ HostTerminated m → Final c env m →
      m.Settled →
      ∃ env' m', MemberReordering m env env' ∧ Reaches c env'.inOrder (Machine.start c) m' ∧
        Final c env'.inOrder m' ∧ SameStore m.store m'.store ∧ m'.ended = m.ended ∧
        HostOrderAdmits m (history m'.trace) (history m.trace))

/-- Origin `x` executes for a member of a taken site an earlier member of
which has not completed. -/
def AfterIncomplete {P : Type} (m : Machine P) (x : StrandId) : Prop :=
  ∃ k, MemberOf m x k ∧ k.taken = true ∧
    ∃ (y : StrandId) (k' : MemberKey) (st : Strand P), (y, k') ∈ m.members ∧ k'.taken = true ∧
      k'.origin = k.origin ∧ k'.site = k.site ∧ k'.index < k.index ∧ m.strand? y = some st ∧
      st.completed = false

-- spec HOST-1 3f317845584bc85e
-- spec HOST-1 d37c71d1e88fc3e3
/-- [HOST-1], with the stop of one iteration [PAR-2]: every execution of the
permitted choice, final or not, whose inputs' orders name every ordered
effect it took [EXEC-7] and which the host has not terminated
(`HostTerminated`), has the history of an execution that overlaps
nothing, under an environment that reorders only taken members' places in
the orders, merged with host effects `late` of members an earlier member of
whose site has not completed, and rearranged only as `HostOrderAdmits`
allows. So members and other strands produce host effects interleaved in any
way with an independent member, also while an earlier one has not completed
or never completes, and the overlapped execution has no other observable
after a member that does not reach its continuation: its starter never
passes the site's join. [PAR-2]'s state-place observables are the state the
join publishes. -/
def HostEffectsFollowSharedState : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q)
    (T : CellDomain) (m : Machine P),
    ChoiceFaithful (P := P) c env J T → HandlesFaithful (P := P) c env →
    Reaches c env (Machine.start c) m → OrdersCover env m →
    ¬ HostTerminated m →
    ∃ (env' : Env) (m' : Machine P) (late merged : List Event),
      MemberReordering m env env' ∧ Reaches c env'.inOrder (Machine.start c) m' ∧
      (∀ e ∈ late, AfterIncomplete m e.origin) ∧ Merge (history m'.trace) late merged ∧
      HostOrderAdmits m merged (history m.trace)

/-- An object whose state an execution of the permitted choice and one that
overlaps nothing compare: no strand holds it, no origin after a member that
has not completed (`AfterIncomplete`) created it, and no such origin ended
one of its handles. Only such origins' steps follow the point where the
in-order execution stops [PAR-2]. -/
def UntouchedLate {P : Type} (m : Machine P) (o : ObjId) : Prop :=
  (∀ st ∈ m.strands, o ∉ st.holding) ∧ ¬ AfterIncomplete m o.1 ∧
    ∀ e ∈ m.trace.toList, e.kind = .handleEnd o → ¬ AfterIncomplete m e.origin

-- spec PAR-2 320dc70688834397
/-- [PAR-2]: when one member of a taken site does not reach its continuation,
the overlapped execution has the state-place observables the in-order
execution has before that point and none after it, and the host effects of
the other members follow [HOST-1]. A final execution of the permitted
choice whose inputs' orders name every ordered effect it took [EXEC-7], which
the host has not terminated (`HostTerminated`), which ended or left no strand
owing a step (an order may stop a member in a cleanup that in order another
member has), and which is not past the join of every taken site
(`Machine.Settled`), a member not having completed or another strand having
ended the execution first, is matched, under an environment that reorders
only taken members' places in the orders, by a
final execution that overlaps nothing that ends alike and holds the same
state in every shared object that no late step touched (`UntouchedLate`): the
starter never passes the site's join, so no later statement observes what
later members wrote. Its history is the in-order one's merged with host
effects `late` of origins after a member that has not completed, which the
in-order execution never reaches, rearranged only as `HostOrderAdmits`
allows, since [HOST-1] lets an independent member's host effects come while
an earlier member never completes. -/
def NonCompletingIteration : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q)
    (T : CellDomain) (m : Machine P),
    ChoiceFaithful (P := P) c env J T → HandlesFaithful (P := P) c env →
    Reaches c env (Machine.start c) m → OrdersCover env m →
    ¬ HostTerminated m → Final c env m → (m.ended = none → m.OwesNothing) → ¬ m.Settled →
    ∃ (env' : Env) (m' : Machine P) (late merged : List Event),
      MemberReordering m env env' ∧ Reaches c env'.inOrder (Machine.start c) m' ∧
      Final c env'.inOrder m' ∧ m'.ended = m.ended ∧
      (∀ o, UntouchedLate m o → m'.store.root? (.state o) = m.store.root? (.state o)) ∧
      (∀ e ∈ late, AfterIncomplete m e.origin) ∧ Merge (history m'.trace) late merged ∧
      HostOrderAdmits m merged (history m.trace)

/-- The event of the host's termination of an execution with a status
[HOST-2]: its source is the host, and it concerns no context's call
(`terminateStep`). -/
def Event.termination (status : Held) : Event :=
  { strand := [], kind := .hostTermination status, origin := [], byHost := true }

/-- `env` with the host's termination, with status `status`, once `k` host
effects have taken effect (`Inputs.termination`). -/
def Env.terminatedAt (env : Env) (k : Nat) (status : Held) : Env :=
  { env with inputs := { env.inputs with termination := some (k, status) } }

-- spec HOST-1 d37c71d1e88fc3e3
-- spec HOST-2 ae59ce969aa9552d
-- spec EXEC-7 95f49dab2e4546a8
/-- What overlap permission promises of an execution the host terminates
[HOST-2], also while members of a taken site run. Of every execution of the
permitted choice that the host terminated (`HostTerminated`), whose inputs'
orders name every ordered effect it took [EXEC-7], let `u` be the machine the
termination was taken from. The history at `u` is the history of an execution
that overlaps nothing, under an environment that reorders only taken members'
places in the orders, merged with host effects `late` of members an earlier
member of whose site has not completed, and rearranged only as
`HostOrderAdmits` allows. The host terminates that execution at once, with the
same status, and each history ends with the termination's event.

The history before the termination need not be a prefix of what an execution
in order observes: [HOST-1] lets an independent member's host effect come
while an earlier member has not completed, and the termination may follow it
at once (`terminatedHosts`, `Fixtures/HostTermination.lean`). So `late` is set
aside first.

The execution in order is terminated after as many host effects as its history
holds, which is `late.length` fewer than `u`'s: a machine's count of host
effects is the length of its history, a merge adds two lengths, and
`HostOrderAdmits` keeps them. Where nothing is late the termination thus keeps
its place, and the two executions' inputs differ only in the places of taken
members.

Only the history and the end are compared, because nothing else of an
execution is observable [EXEC-7]: after the termination no strand takes a step
that could read what the members left in the store. -/
def TerminatedFollowsInOrder : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q)
    (T : CellDomain) (m : Machine P),
    ChoiceFaithful (P := P) c env J T → HandlesFaithful (P := P) c env →
    Reaches c env (Machine.start c) m → OrdersCover env m →
    HostTerminated m →
    ∃ (u : Machine P) (status : Held) (env' : Env) (m' n : Machine P) (late merged : List Event),
      Reaches c env (Machine.start c) u ∧ ¬ HostTerminated u ∧ stepAt c env u .terminate = some m ∧
      m.ended = some [status] ∧ history m.trace = history u.trace ++ [Event.termination status] ∧
      MemberReordering u env env' ∧
      Reaches c (env'.inOrder.terminatedAt m'.hostDone status) (Machine.start c) m' ∧
      stepAt c (env'.inOrder.terminatedAt m'.hostDone status) m' .terminate = some n ∧
      n.ended = some [status] ∧ history n.trace = history m'.trace ++ [Event.termination status] ∧
      (∀ e ∈ late, AfterIncomplete u e.origin) ∧ Merge (history m'.trace) late merged ∧
      HostOrderAdmits u merged (history u.trace)

/-- (PAR-4) The in-order value of a cell that the members accumulate through
a row lawful at the cell's type `T`, each member contributing `cs` of that
type in order from the value of that type the cell held before them, is the
row applied over the copies the machine keeps: each starts at the identity
and takes its member's contributions, and the join combines them in member
order from the cell's value (`reduceCell`). -/
def AccumulationRecombines : Prop :=
  ∀ (r : AccRow) (T : Owned → Prop), r.Lawful T → ∀ (v₀ : Owned) (members : List (List Owned)),
    T v₀ → (∀ cs ∈ members, ∀ x ∈ cs, T x) →
    members.flatten.foldl r.op v₀ = (members.map fun cs => cs.foldl r.op r.identity).foldl r.op v₀

/-- A tree of applications of a row: a value, an identity, or the row applied
to two trees. -/
inductive AccTree where
  | leaf (v : Owned)
  | unit
  | node (l r : AccTree)

/-- The value of a tree of applications of a row. -/
def AccTree.eval (r : AccRow) : AccTree → Owned
  | .leaf v => v
  | .unit => r.identity
  | .node l t => r.op (l.eval r) (t.eval r)

/-- The values at a tree's leaves that are not identity leaves. -/
def AccTree.leaves : AccTree → List Owned
  | .leaf v => [v]
  | .unit => []
  | .node l t => l.leaves ++ t.leaves

-- spec PAR-4 ce48f978ad046b8d
/-- (PAR-4) The in-order value of an accumulated cell is the row applied over
any tree whose leaves are the cell's value before the members and each
contribution, each once and each of the cell's type `T`, at which the row is
lawful, with any number of identity leaves. -/
def AccumulationAnyTree : Prop :=
  ∀ (r : AccRow) (T : Owned → Prop), r.Lawful T → ∀ (v₀ : Owned) (cs : List Owned) (t : AccTree),
    T v₀ → (∀ x ∈ cs, T x) → t.leaves.Perm (v₀ :: cs) → t.eval r = cs.foldl r.op v₀

/-- (PAR-4) The in-order value of a marked cell is its mark when any member
wrote it and its previous value otherwise, which the join gives from copies
that hold the mark when their member wrote it (`reduceCell`). It holds of
every value, so it takes no type. -/
def MarkRecombines : Prop :=
  ∀ (mark v₀ : Owned) (members : List (List Owned)),
    (∀ cs ∈ members, ∀ x ∈ cs, x = mark) →
    members.flatten.foldl (fun _ x => x) v₀ = if members.any (fun cs => !cs.isEmpty) then mark else v₀

-- spec PAR-3 adb68d8088a58db6
/-- [PAR-3]: under a sound derivation, a holding certificate makes the places
of each pair of accesses of two distinct iterations of which one writes
disjoint, unless they are a pair of accumulating accesses of one cell whose
accumulation lies in the loop body; it establishes nothing more. -/
def CertificateGivesDisjointness : Prop :=
  ∀ (Q : Type) (J : Judges Q) (V : Views Q) (den : Denotes Q) (l : CertifiedLoop Q) (o : StrandId)
    (n : Nat),
    SeparationSound J V den → V o n = .certified l → J.certificate l = none →
    ∀ (k k' : Nat) (a b : FootAccess Q), k ≠ k' → a ∈ l.iteration.accesses → b ∈ l.iteration.accesses →
      a.own = false → b.own = false → (a.use.writes || b.use.writes) = true →
      accumulatingPair (J.accOf .certificate [l.iteration]) a.use b.use = false →
      ∃ p q, a.place = some p ∧ b.place = some q ∧
        ∀ x y, den o n k p x → den o n k' q y → x.clashes y = false

-- spec WAIT-3 e1ad815f0cb259af
/-- [WAIT-3]: a started strand's accesses are the storage moved or copied into
it, the bindings of its own activations and of what it starts and overlaps,
and no other strand reaches those: of every access to a binding, the strand
that makes it descends from a started strand exactly when the activation of
the binding does. The result binding is the starter's, written by the
starter at the join. It takes that every step names only places its frame
may name (`RowsStayLocalIn`): a row may otherwise name a binding of another
strand's activation with no reference passed (`foreignBinding`). -/
def StartedStrandIsolated : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m : Machine P),
    StartArgsAreValues c → Reaches c env (Machine.start c) m → RowsStayLocalIn c env m →
    ∀ (x : StrandId) (e : Event) (a : Access) (y : StrandId) (n : Nat) (name : String),
      x ≠ [] → IsContext m x → e ∈ m.trace.toList → e.kind = .access a →
      a.place.root = .binding (y, n) name → (x <+: e.strand ↔ x <+: y)

/-! `AtomicExclusive`, `GuardHoldsAtEffect`, `GuardChangesOnlyByWrites` and
`ReadOnlyNeverWrites` speak of every object the machine's atomic statement
holds: its target and the objects it names beside the target [SHARE-2]. -/

-- spec SHARE-3 e21f139e01feccd2
-- spec SHARE-3 58ab9b2c85edb0e3
/-- [SHARE-3]: no two strands hold one object at once, so a statement's guard
and block execute with exclusive access to the state of every object it holds;
and two strands that have not completed reach such a state only within one
statement: the strand that holds the object and the members of sites in its
block that it started, whose ids it prefixes (`Strand.within`). The machine holds the
whole state; an implementation that holds less gives these outcomes. -/
def AtomicExclusive : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m : Machine P) (o : ObjId) (x y : Strand P),
    Reaches c env (Machine.start c) m → x ∈ m.strands → y ∈ m.strands →
    (x.id ≠ y.id → o ∈ x.holding → o ∉ y.holding) ∧
    (x.completed = false → y.completed = false → o ∈ x.reach.holding → o ∈ y.reach.holding →
      ∃ z ∈ m.strands, o ∈ z.holding ∧ z.id <+: x.id ∧ z.id <+: y.id)

/-- The events a step added to the trace. -/
def stepEvents {P : Type} (m m' : Machine P) : List Event :=
  m'.trace.toList.drop m.trace.size

-- spec SHARE-3 e21f139e01feccd2
/-- [SHARE-3]: a statement takes effect at a step at which its guard is true,
on the states then of all the objects it holds and on the value each of its
reads of a one-word cell observed, every read made before; a source's guard
reads no such cell [SHARE-2], so its test depends on those states alone. The
step has an effect event for each object the statement holds, and this is said
of each of them, the target's or another's. -/
def GuardHoldsAtEffect : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m m' : Machine P) (s : StrandId) (o : ObjId) (point : Bool),
    Reaches c env (Machine.start c) m → stepBy c env m s = some m' →
    ({ strand := s, kind := .atomicEffect o point, origin := m.originOf s } : Event) ∈ stepEvents m m' →
    ∃ (st : Strand P) (target : ObjId) (h : Atomic) (seen : List (Held × Nat)) (next : P) (reads : List Access),
      m.strand? s = some st ∧ st.mode = .atomic target h seen next ∧ o ∈ h.held target ∧
      seen.length = h.words.length ∧ evalTest (h.held target) (h.test (seen.map (·.1))) m.store [] = .ok (true, reads)

-- spec SHARE-3 bb0f1dcaf25123ca
/-- [SHARE-3]: a strand that waits at a false guard, every word its guard
read having the claims it had when read, keeps waiting across a step of
another source, another strand or the host, that writes no place its guard's
test reads and writes no part of a one-word cell its guard read: its guard
changes only by such a write. A false test with a word claimed since it was
read reads the words again (`guardClaimed`). A word's claims are counted for
the whole cell, so a claim of a part the guard did not read has it read again
too (`guardPart`), and the premise on the words names the cell and not the
place. A test that reads a binding of another strand's activation is not
defined once that activation returns, with no write (`guardForeign`), which
`RowsStayLocalIn` leaves out. A source's guard reads no one-word cell
[SHARE-2], so the premise on the words asks nothing of it. -/
def GuardChangesOnlyByWrites : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m m' : Machine P) (s : StrandId) (t : StepSource)
    (o : ObjId) (st : Strand P) (h : Atomic) (seen : List (Held × Nat)) (next : P) (reads : List Access),
    NoExhaustion env → Reaches c env (Machine.start c) m → RowsStayLocalIn c env m → StepSource.strand s ≠ t →
    m.strand? s = some st → st.mode = .atomic o h seen next → seen.length = h.words.length →
    (∀ (i : Nat) (p : Place) (w : ObjId) (v : Held) (n : Nat), h.words[i]? = some p → p.root = .word w →
      seen[i]? = some (v, n) → ∃ ob, m.obj? w = some ob ∧ ob.claims = n) →
    evalTest (h.held o) (h.test (seen.map (·.1))) m.store [] = .ok (false, reads) →
    stepStrand c env m s = .stop (.waits (.atomic o)) →
    stepAt c env m t = some m' → m'.ended = none →
    (∀ e ∈ stepEvents m m', ∀ a, e.kind = .access a → a.writes = true →
      (∀ r ∈ reads, a.place.overlaps r.place = false) ∧ ∀ p ∈ h.words, a.place.root ≠ p.root) →
    stepStrand c env m' s = .stop (.waits (.atomic o))

-- spec SHARE-1 00eb04b496506146
-- spec SHARE-2 7102ea1d0cbe7866
/-- [SHARE-1, SHARE-2]: a strand executing a statement, or a member of a site
in the statement's block, makes no step that writes, replaces, exchanges or
consumes the state of an object the statement holds beside its target, whatever
the target's handle is, nor that of the target where its handle is read-only,
while the object lives. The target is the first object held. A statement counts
as one handle of each object it holds until it completes [EXEC-2], and a
release an object's end of life owes consumes its state (`readOnlyRelease`). -/
def ReadOnlyNeverWrites : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m m' : Machine P) (s : StrandId) (st : Strand P)
    (o : ObjId),
    Reaches c env (Machine.start c) m → m.strand? s = some st → o ∈ st.reach.holding →
    (st.reach.readOnly = true ∨ st.reach.holding.head? ≠ some o) → stepBy c env m s = some m' →
    (∃ ob, m'.obj? o = some ob ∧ ob.live = true) →
    ∀ e ∈ stepEvents m m', ∀ a, e.kind = .access a → a.writes = true → a.place.root ≠ .state o

-- spec SHARE-1 6cfda82d76fa0f5f
/-- [SHARE-1]: a frozen object's value never changes while the object lives:
its root admits only reads, and only its end of life releases it. -/
def FrozenNeverChanges : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m m' : Machine P) (o : ObjId) (ob ob' : Obj),
    Reaches c env (Machine.start c) m → Reaches c env m m' → m.obj? o = some ob →
    m'.obj? o = some ob' → ob'.kind = .frozen → ob'.live = true →
    m'.store.root? (.frozen o) = m.store.root? (.frozen o)

/-- Object `o`'s state holds a handle of object `h`: its value holds the
handle, or holds a handle of an object whose state does, the owned parts of
the state a handle names counting as owned parts of the handle [SHARE-1]. -/
inductive HoldsHandle {P : Type} (m : Machine P) : ObjId → ObjId → Prop where
  | direct (o h : ObjId) (v : Owned) :
      m.store.root? (.state o) = some (.owned v) → h ∈ v.handles → HoldsHandle m o h
  | through (o h h' : ObjId) : HoldsHandle m o h → HoldsHandle m h h' → HoldsHandle m o h'

/-- A type table whose owned parts are closed through handles: the owned
parts of the state a handle part names are owned parts of every type that
owns the handle [OWN-15, SHARE-1]. Part L4 gives the table so. -/
def TypeTable.Closed (T : TypeTable) : Prop :=
  ∀ (t p u : Nat), p ∈ T.parts t → (T.facts p).handleTo = some u → ∀ q ∈ T.parts u, q ∈ T.parts t

/-- A typing of the objects' states, which parts L3 and L4 give: `ty o` is
the type of object `o`'s state, and each handle its value holds is an owned
part of that type whose state type is the type of the named object's state. -/
def StatesTyped {P : Type} (T : TypeTable) (ty : ObjId → Nat) (m : Machine P) : Prop :=
  ∀ (o h : ObjId) (v : Owned), m.store.root? (.state o) = some (.owned v) → h ∈ v.handles →
    ∃ p ∈ T.parts (ty o), (T.facts p).handleTo = some (ty h)

-- spec SHARE-1 9b94a0e3a02b5344
/-- [SHARE-1]: when every linear state type passes the judgment, no object
whose state has a linear type holds a handle of itself, so nothing keeps the
object's last close from being reached. -/
def NoLinearSelfHandle : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (T : TypeTable) (ty : ObjId → Nat) (m : Machine P),
    T.Closed → (∀ m', Reaches c env (Machine.start c) m' → StatesTyped T ty m') →
    (∀ o loc, (T.facts (ty o)).linear = true → shareTypes T (.typeArg loc .state [ty o]) = none) →
    Reaches c env (Machine.start c) m → ∀ o, (T.facts (ty o)).linear = true → ¬ HoldsHandle m o o

/-- The piece of SAFE-3 that chapter 12 gives (part L14 composes it): under a
permitted choice, a sound derivation and starts that pass only values, an
execution whose own steps are faithful (`StepsFaithful`: views that cover
its members' accesses and write no word another member finds a place through,
the code's sites, steps that name only their frames'
places and no member's copy, counted handles, and tail transfers of members'
first frames only where their views may leave) has no race. -/
def ChapterTwelveRaceFree : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (m : Machine P),
    SeparationSound J V den → PermittedChoice J V env → StartArgsAreValues c →
    Reaches c env (Machine.start c) m → StepsFaithful c env J V den m → ¬ Race m.trace

/-! ## The laws of a row at a type -/

theorem foldl_closed (r : AccRow) (T : Owned → Prop) (hclosed : ∀ a b, T a → T b → T (r.op a b)) :
    ∀ (xs : List Owned) (v : Owned), T v → (∀ x ∈ xs, T x) → T (xs.foldl r.op v) := by
  intro xs
  induction xs with
  | nil => intro v hv _; exact hv
  | cons x xs ih =>
    intro v hv hxs
    simp only [List.foldl_cons]
    exact ih (r.op v x) (hclosed v x hv (hxs x (List.mem_cons_self ..)))
      (fun y hy => hxs y (List.mem_cons_of_mem x hy))

theorem foldl_op_assoc (r : AccRow) (T : Owned → Prop) (hclosed : ∀ a b, T a → T b → T (r.op a b))
    (hassoc : ∀ a b c, T a → T b → T c → r.op (r.op a b) c = r.op a (r.op b c)) :
    ∀ (xs : List Owned) (a b : Owned), T a → T b → (∀ x ∈ xs, T x) →
      xs.foldl r.op (r.op a b) = r.op a (xs.foldl r.op b) := by
  intro xs
  induction xs with
  | nil => intro a b _ _ _; rfl
  | cons x xs ih =>
    intro a b ha hb hxs
    have hx : T x := hxs x (List.mem_cons_self ..)
    have hrest : ∀ y ∈ xs, T y := fun y hy => hxs y (List.mem_cons_of_mem x hy)
    simp only [List.foldl_cons]
    rw [hassoc a b x ha hb hx]
    exact ih a (r.op b x) ha (hclosed b x hb hx) hrest

theorem foldl_op_from (r : AccRow) (T : Owned → Prop) (h : r.Lawful T) (v : Owned) (xs : List Owned)
    (hv : T v) (hxs : ∀ x ∈ xs, T x) : xs.foldl r.op v = r.op v (xs.foldl r.op r.identity) := by
  obtain ⟨hid, hclosed, hassoc, hcomm, hleft⟩ := h
  have right : r.op v r.identity = v := by rw [hcomm v r.identity hv hid]; exact hleft v hv
  rw [← foldl_op_assoc r T hclosed hassoc xs v r.identity hv hid hxs, right]

theorem accumulationRecombines : AccumulationRecombines := by
  intro r T h v₀ members
  induction members generalizing v₀ with
  | nil => intro _ _; rfl
  | cons cs rest ih =>
    intro hv hm
    have hcs : ∀ x ∈ cs, T x := hm cs (List.mem_cons_self ..)
    have hrest : ∀ ds ∈ rest, ∀ x ∈ ds, T x := fun ds hd => hm ds (List.mem_cons_of_mem cs hd)
    simp only [List.flatten_cons, List.foldl_append, List.map_cons, List.foldl_cons]
    rw [ih (cs.foldl r.op v₀) (foldl_closed r T h.2.1 cs v₀ hv hcs) hrest,
      foldl_op_from r T h v₀ cs hv hcs]

/-- A list's fold from the identity takes its head last. -/
theorem foldl_cons_identity (r : AccRow) (T : Owned → Prop) (h : r.Lawful T) (x : Owned)
    (xs : List Owned) (hx : T x) (hxs : ∀ y ∈ xs, T y) :
    (x :: xs).foldl r.op r.identity = r.op x (xs.foldl r.op r.identity) := by
  simp only [List.foldl_cons]
  rw [h.2.2.2.2 x hx]
  exact foldl_op_from r T h x xs hx hxs

/-- The fold from the identity of a list of values of `T` does not depend on
the list's order. -/
theorem foldl_perm (r : AccRow) (T : Owned → Prop) (h : r.Lawful T) {l₁ l₂ : List Owned}
    (hp : l₁.Perm l₂) : (∀ x ∈ l₁, T x) → l₁.foldl r.op r.identity = l₂.foldl r.op r.identity := by
  induction hp with
  | nil => intro _; rfl
  | @cons x l₁ l₂ p ih =>
    intro hl
    have hx : T x := hl x (List.mem_cons_self ..)
    have h1 : ∀ y ∈ l₁, T y := fun y hy => hl y (List.mem_cons_of_mem x hy)
    have h2 : ∀ y ∈ l₂, T y := fun y hy => h1 y (p.mem_iff.mpr hy)
    rw [foldl_cons_identity r T h x l₁ hx h1, foldl_cons_identity r T h x l₂ hx h2, ih h1]
  | swap x y l =>
    intro hl
    have hy : T y := hl y (List.mem_cons_self ..)
    have hxl : ∀ z ∈ x :: l, T z := fun z hz => hl z (List.mem_cons_of_mem y hz)
    have hx : T x := hxl x (List.mem_cons_self ..)
    have hl' : ∀ z ∈ l, T z := fun z hz => hxl z (List.mem_cons_of_mem x hz)
    have hyl : ∀ z ∈ y :: l, T z := by
      intro z hz
      rcases List.mem_cons.mp hz with e | e
      · rw [e]; exact hy
      · exact hl' z e
    have hF : T (l.foldl r.op r.identity) := foldl_closed r T h.2.1 l r.identity h.1 hl'
    rw [foldl_cons_identity r T h y (x :: l) hy hxl, foldl_cons_identity r T h x l hx hl',
      foldl_cons_identity r T h x (y :: l) hx hyl, foldl_cons_identity r T h y l hy hl',
      ← h.2.2.1 y x (l.foldl r.op r.identity) hy hx hF, h.2.2.2.1 y x hy hx,
      h.2.2.1 x y (l.foldl r.op r.identity) hx hy hF]
  | trans p₁ _ ih₁ ih₂ =>
    intro hl
    exact (ih₁ hl).trans (ih₂ (fun z hz => hl z (p₁.mem_iff.mpr hz)))

/-- A tree's value is the fold of its leaves from the identity. -/
theorem eval_leaves (r : AccRow) (T : Owned → Prop) (h : r.Lawful T) :
    ∀ (t : AccTree), (∀ x ∈ t.leaves, T x) → t.eval r = t.leaves.foldl r.op r.identity
  | .leaf v, hl => by
    have hv : T v := hl v (by simp [AccTree.leaves])
    exact (h.2.2.2.2 v hv).symm
  | .unit, _ => rfl
  | .node l t, hl => by
    have h1 : ∀ x ∈ l.leaves, T x := fun x hx => hl x (List.mem_append_left _ hx)
    have h2 : ∀ x ∈ t.leaves, T x := fun x hx => hl x (List.mem_append_right _ hx)
    show r.op (l.eval r) (t.eval r) = (l.leaves ++ t.leaves).foldl r.op r.identity
    rw [List.foldl_append, eval_leaves r T h l h1, eval_leaves r T h t h2]
    exact (foldl_op_from r T h _ t.leaves (foldl_closed r T h.2.1 l.leaves r.identity h.1 h1) h2).symm

theorem accumulationAnyTree : AccumulationAnyTree := by
  intro r T h v₀ cs t hv hcs hp
  have hall : ∀ x ∈ v₀ :: cs, T x := by
    intro x hx
    rcases List.mem_cons.mp hx with e | e
    · rw [e]; exact hv
    · exact hcs x e
  have hleaves : ∀ x ∈ t.leaves, T x := fun x hx => hall x (hp.mem_iff.mp hx)
  rw [eval_leaves r T h t hleaves, foldl_perm r T h hp hleaves,
    foldl_cons_identity r T h v₀ cs hv hcs]
  exact (foldl_op_from r T h v₀ cs hv hcs).symm

theorem foldl_keep_last (mark : Owned) :
    ∀ (xs : List Owned) (v : Owned), (∀ x ∈ xs, x = mark) →
      xs.foldl (fun _ y => y) v = if xs.isEmpty then v else mark := by
  intro xs
  induction xs with
  | nil => intro v _; simp
  | cons y ys ih =>
    intro v h
    simp only [List.foldl_cons]
    rw [ih y (fun z hz => h z (List.mem_cons_of_mem y hz))]
    have hy : y = mark := h y (List.mem_cons_self ..)
    simp [hy]

theorem markRecombines : MarkRecombines := by
  intro mark v₀ members
  induction members generalizing v₀ with
  | nil => intro _; simp
  | cons cs rest ih =>
    intro hm
    simp only [List.flatten_cons, List.foldl_append, List.any_cons]
    rw [ih (cs.foldl (fun _ x => x) v₀) (fun ds hd => hm ds (List.mem_cons_of_mem cs hd)),
      foldl_keep_last mark cs v₀ (hm cs (List.mem_cons_self ..))]
    cases cs <;> simp

end Kernel

module

public import Whitefoot.ConcurrencyProof.SourceStops

/-!
# Every start is joined before its activation returns

`Owing` says of a code's points which starts each owes a join, by a key, the
place that receives each one's result, and at which points the activation may
have contexts whose results no binding receives. Where the code's rows change
that as their controls do (`Owing.Keeps`), each frame of a reached machine has
started and not joined exactly the contexts its point owes, beside those no
binding receives (`Owing.At`), so a return and a self-tail transfer leave none
behind, a join finds the context it names, and a joined context has the result
its binding waits for (`Owing.joined`) [WAIT-3].

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel

variable {P K : Type}

/-- The point a strand goes on at when its mode ends. -/
def Mode.onward : Mode P → Option P
  | .run => none
  | .joining _ _ n => some n
  | .host _ _ _ n _ => some n
  | .atomic _ _ _ n => some n

/-- Frames with the first at another point. -/
def facingOf : Option P → List (Frame P) → List (Frame P)
  | some n, f :: fs => { f with point := n } :: fs
  | some _, [] => []
  | none, fs => fs

/-- A strand's frames, the running one at the point it goes on at. -/
def Strand.facing (st : Strand P) : List (Frame P) := facingOf st.mode.onward st.frames

/-- What a code's points owe: the starts a point owes a join, each by a key;
whether the activation at a point may have contexts whose results no binding
receives; and the place that receives the result of the start with a key. What
the contexts kept rest on nothing else: `starts` and `near` say besides which
points' rows may start or join a context at all, and which points a row may go
on at in its own activation, for a member of a site, whose rows do neither.
The keys at a binding start and its join identify the same statement. -/
structure Owing (P K : Type) where
  owes : P → K → Prop
  whole : P → Prop
  place : ActId → K → Place
  launches : P → K → Prop
  joins : P → K → Prop
  starts : P → Prop
  near : P → P → Prop

namespace Owing

variable (w : Owing P K)

/-- The point owes no start a join. -/
def Clear (p : P) : Prop := ∀ k, ¬ w.owes p k

/-- Point `n` owes what `p` does. -/
def Same (p n : P) : Prop := (∀ k, w.owes n k ↔ w.owes p k) ∧ (w.whole p → w.whole n) ∧ w.near p n

/-- A control of the row at `p` changes what is owed as it changes which
contexts the activation has started and not joined. -/
def Keeps (p : P) (act : ActId) : Control P → Prop
  | .goto n => w.Same p n
  | .call e _ _ r => w.Clear e ∧ w.Same p r
  | .ret _ => w.Clear p ∧ ¬ w.whole p
  | .tail e _ _ => w.Clear e ∧ w.Clear p ∧ ¬ w.whole p
  | .start e _ (some d) n _ => w.Clear e ∧ w.starts p ∧ ∃ k, d = w.place act k ∧ ¬ w.owes p k ∧
      (∀ k', w.owes n k' ↔ w.owes p k' ∨ k' = k) ∧ (w.whole p → w.whole n) ∧ w.launches p k ∧ w.near p n
  | .start e _ none n _ => w.Clear e ∧ w.starts p ∧ w.Same p n ∧ w.whole n
  | .join n => w.Clear n ∧ w.near p n
  | .joinOne d n => w.starts p ∧ ∃ k, d = w.place act k ∧ w.owes p k ∧
      (∀ k', w.owes n k' ↔ w.owes p k' ∧ k' ≠ k) ∧ (w.whole p → w.whole n) ∧ w.near p n ∧ w.joins p k
  | .overlap ms _ n => (∀ e ∈ ms, w.Clear e.1) ∧ w.Same p n
  | .create _ _ _ _ n => w.Same p n
  | .share _ _ n => w.Same p n
  | .close _ _ _ => False
  | .scopeExit _ _ n => w.Same p n
  | .atomicBegin _ _ n => w.Same p n
  | .atomicEnd n => w.Same p n
  | .host _ _ _ _ _ n => w.Same p n
  | .input _ _ => False
  | .endExecution .. => True

/-- An activation's row goes on at points of the activation. -/
theorem Keeps.on {w : Owing P K} {p : P} {act : ActId} {ctl : Control P} (h : w.Keeps p act ctl) :
    ∀ n ∈ ctl.continuations, w.near p n := by
  intro n mem
  cases ctl with
  | goto _ | create _ _ _ _ _ | share _ _ _ | scopeExit _ _ _ | atomicBegin _ _ _ | atomicEnd _ | host _ _ _ _ _ _ =>
    obtain rfl := List.mem_singleton.1 mem
    exact h.2.2
  | call _ _ _ _ | overlap _ _ _ =>
    obtain rfl := List.mem_singleton.1 mem
    exact h.2.2.2
  | start _ _ dest _ _ =>
    obtain rfl := List.mem_singleton.1 mem
    cases dest with
    | none => exact h.2.2.1.2.2
    | some _ =>
      obtain ⟨_, _, _, _, _, _, _, _, on⟩ := h
      exact on
  | join _ =>
    obtain rfl := List.mem_singleton.1 mem
    exact h.2
  | joinOne _ _ =>
    obtain rfl := List.mem_singleton.1 mem
    obtain ⟨_, _, _, _, _, _, on, _⟩ := h
    exact on
  | close _ _ _ | input _ _ => exact h.elim
  | ret _ | tail _ _ _ | endExecution _ _ _ _ => exact absurd mem List.not_mem_nil

/-- The rows of a code at the points of `G` keep what its points owe. -/
structure Kept {C : Type} [Code C P] (c : C) (G : P → Prop) : Prop where
  entry : w.Clear (Code.entry c)
  rows : ∀ pt act, G pt → RowFinishes (w.Keeps pt act) (Code.rowAt c pt act)

/-- A frame has started and not joined the contexts its point owes, by the
places `D` their results go to, and beside them only contexts whose results no
binding receives, where the point allows them. -/
def At (D : StrandId → Option Place) (f : Frame P) : Prop :=
  ∃ (O : List K) (rest : List (Option Place)), O.Nodup ∧ (∀ k, k ∈ O ↔ w.owes f.point k) ∧
    (f.children.map D).Perm (O.map (fun k => some (w.place f.act k)) ++ rest) ∧ (∀ r ∈ rest, r = none) ∧
      (rest ≠ [] → w.whole f.point) ∧ f.children.Nodup

variable {w} {D D' : StrandId → Option Place} {f : Frame P} {n : P} {i : StrandId} {k : K}

theorem At.clear (clear : w.Clear f.point) (none_ : f.children = []) : w.At D f :=
  ⟨[], [], List.nodup_nil, fun k => ⟨fun h => (by cases h), fun h => absurd h (clear k)⟩,
    (by rw [none_]; exact List.Perm.refl _), fun _ h => (by cases h), fun h => absurd rfl h,
    (by rw [none_]; exact List.nodup_nil)⟩

theorem At.same (h : w.At D f) (next : w.Same f.point n) : w.At D { f with point := n } := by
  obtain ⟨O, rest, nodup, all, perm, none_, some_, kids⟩ := h
  exact ⟨O, rest, nodup, fun k => (all k).trans (next.1 k).symm, perm, none_, fun ne => next.2.1 (some_ ne), kids⟩

theorem At.congr (h : w.At D f) (same : ∀ i ∈ f.children, D' i = D i) : w.At D' f := by
  obtain ⟨O, rest, nodup, all, perm, none_, some_, kids⟩ := h
  exact ⟨O, rest, nodup, all, by rw [List.map_congr_left same]; exact perm, none_, some_, kids⟩

/-- A start whose result a binding receives. -/
theorem At.add (h : w.At D f) (fresh : i ∉ f.children) (to : D i = some (w.place f.act k))
    (new : ¬ w.owes f.point k) (next : ∀ k', w.owes n k' ↔ w.owes f.point k' ∨ k' = k)
    (whole : w.whole f.point → w.whole n) :
    w.At D { f with point := n, children := f.children ++ [i] } := by
  obtain ⟨O, rest, nodup, all, perm, none_, some_, kids⟩ := h
  refine ⟨k :: O, rest, List.nodup_cons.2 ⟨fun h => new ((all k).1 h), nodup⟩, fun k' => ?_, ?_, none_,
    fun ne => whole (some_ ne), (List.perm_append_singleton i f.children).nodup_iff.2 (List.nodup_cons.2 ⟨fresh, kids⟩)⟩
  · show k' ∈ k :: O ↔ w.owes n k'
    rw [List.mem_cons, next, all, or_comm]
  · show ((f.children ++ [i]).map D).Perm _
    simp only [List.map_append, List.map_cons, List.map_nil, List.cons_append, to]
    exact (List.perm_append_singleton _ _).trans (perm.cons _)

/-- A start whose result no binding receives. -/
theorem At.addWhole (h : w.At D f) (fresh : i ∉ f.children) (to : D i = none) (next : w.Same f.point n)
    (whole : w.whole n) : w.At D { f with point := n, children := f.children ++ [i] } := by
  obtain ⟨O, rest, nodup, all, perm, none_, _, kids⟩ := h
  refine ⟨O, none :: rest, nodup, fun k => (all k).trans (next.1 k).symm, ?_, fun r hr => ?_, fun _ => whole,
    (List.perm_append_singleton i f.children).nodup_iff.2 (List.nodup_cons.2 ⟨fresh, kids⟩)⟩
  · show ((f.children ++ [i]).map D).Perm _
    simp only [List.map_append, List.map_cons, List.map_nil, to]
    exact (List.perm_append_singleton _ _).trans ((perm.cons _).trans List.perm_middle.symm)
  · rcases List.mem_cons.1 hr with rfl | hr
    · rfl
    · exact none_ r hr

/-- The join of the start with key `k` finds its context. -/
theorem At.child (h : w.At D f) (owed : w.owes f.point k) : ∃ i ∈ f.children, D i = some (w.place f.act k) := by
  obtain ⟨O, rest, _, all, perm, _⟩ := h
  exact List.mem_map.1 (perm.mem_iff.2 (List.mem_append_left _ (List.mem_map.2 ⟨k, (all k).2 owed, rfl⟩)))

/-- A context whose result goes to a place is that of a start the point owes. -/
theorem At.owed (h : w.At D f) (mem : i ∈ f.children) {d : Place} (to : D i = some d) :
    ∃ k, d = w.place f.act k ∧ w.owes f.point k := by
  obtain ⟨O, rest, _, all, perm, none_, _⟩ := h
  rcases List.mem_append.1 (perm.mem_iff.1 (List.mem_map.2 ⟨i, mem, to⟩)) with there | there
  · obtain ⟨k, own, eq⟩ := List.mem_map.1 there
    exact ⟨k, (Option.some.inj eq).symm, (all k).1 own⟩
  · cases none_ _ there

/-- The join of a context whose result goes to the place of key `k`. -/
theorem At.take (h : w.At D f) (mem : i ∈ f.children) (to : D i = some (w.place f.act k))
    (owed : w.owes f.point k) (next : ∀ k', w.owes n k' ↔ w.owes f.point k' ∧ k' ≠ k)
    (whole : w.whole f.point → w.whole n) :
    w.At D { f with point := n, children := f.children.filter (· != i) } := by
  obtain ⟨O, rest, nodup, all, perm, none_, some_, kids⟩ := h
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ((all k).2 owed)
  obtain ⟨a, b, eq⟩ := List.append_of_mem mem
  rw [eq] at perm kids
  have apart := List.nodup_cons.1 ((List.perm_middle.nodup_iff).1 kids)
  have keep : ∀ l : List StrandId, i ∉ l → l.filter (· != i) = l := fun l no =>
    List.filter_eq_self.2 fun x hx => by
      have ne : x ≠ i := fun e => no (e ▸ hx)
      simpa using ne
  have filtered : f.children.filter (· != i) = a ++ b := by
    rw [eq, List.filter_append, List.filter_cons_of_neg (p := (· != i)) (a := i) (l := b) (by simp),
      keep a (fun h => apart.1 (List.mem_append_left _ h)), keep b (fun h => apart.1 (List.mem_append_right _ h))]
  have own := List.nodup_cons.1 ((List.perm_middle.nodup_iff).1 nodup)
  have left : ((a ++ i :: b).map D).Perm (D i :: (a ++ b).map D) := by
    simp only [List.map_append, List.map_cons]
    exact List.perm_middle
  have right : ((s ++ k :: t).map (fun k => some (w.place f.act k)) ++ rest).Perm
      (some (w.place f.act k) :: ((s ++ t).map (fun k => some (w.place f.act k)) ++ rest)) := by
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    exact List.perm_middle
  have cut := left.symm.trans (perm.trans right)
  rw [to] at cut
  refine ⟨s ++ t, rest, own.2, fun k' => ?_, ?_, none_, fun ne => whole (some_ ne), ?_⟩
  · show k' ∈ s ++ t ↔ w.owes n k'
    rw [next, ← all, List.mem_append, List.mem_append, List.mem_cons]
    constructor
    · intro h
      exact ⟨h.imp id .inr, fun e => own.1 (List.mem_append.2 (e ▸ h))⟩
    · rintro ⟨h | h | h, ne⟩
      · exact .inl h
      · exact absurd h ne
      · exact .inr h
  · show ((f.children.filter (· != i)).map D).Perm _
    rw [filtered]
    exact cut.cons_inv
  · show (f.children.filter (· != i)).Nodup
    rw [filtered]
    exact apart.2

/-- Where the point owes nothing and no other context is allowed, there is
none. -/
theorem At.none_left (h : w.At D f) (clear : w.Clear f.point) (no : ¬ w.whole f.point) : f.children = [] := by
  obtain ⟨O, rest, _, all, perm, _, some_, _⟩ := h
  have empty : O = [] := List.eq_nil_iff_forall_not_mem.2 fun k mem => clear k ((all k).1 mem)
  have rest' : rest = [] := by
    cases rest with
    | nil => rfl
    | cons r rs => exact absurd (some_ (List.cons_ne_nil _ _)) no
  subst empty rest'
  exact List.map_eq_nil_iff.1 perm.eq_nil

/-- What a strand keeps: each frame has the contexts it owes, and a strand
whose result a binding receives has a frame until it completes with one. -/
structure Ok (w : Owing P K) (D : StrandId → Option Place) (st : Strand P) : Prop where
  frames : ∀ f ∈ st.facing, w.At D f
  result : st.resultTo.isSome = true →
    (st.completed = true → st.result.isSome = true) ∧ (st.completed = false → st.frames ≠ [])

def All (w : Owing P K) (D : StrandId → Option Place) (m : Machine P) : Prop := ∀ st ∈ m.strands, w.Ok D st

section Records

variable {y st : Strand P} {fs : List (Frame P)}

theorem facing_run (run : st.mode = .run) : st.facing = st.frames := by
  unfold Strand.facing
  rw [run]
  rfl

theorem Ok.run (run : y.mode = .run) (frames : ∀ f ∈ y.frames, w.At D f)
    (result : y.resultTo.isSome = true →
      (y.completed = true → y.result.isSome = true) ∧ (y.completed = false → y.frames ≠ [])) : w.Ok D y :=
  ⟨(by rw [facing_run run]; exact frames), result⟩

theorem Ok.running (run : y.mode = .run) (active : y.completed = false) (some_ : y.frames ≠ [])
    (frames : ∀ f ∈ y.frames, w.At D f) : w.Ok D y :=
  .run run frames fun _ => ⟨fun done => (by rw [active] at done; cases done), fun _ => some_⟩

theorem Ok.waiting (on : y.mode.onward = some n) (eq : y.frames = f :: fs) (active : y.completed = false)
    (head : w.At D { f with point := n }) (tail : ∀ g ∈ fs, w.At D g) : w.Ok D y := by
  refine ⟨?_, fun _ => ⟨fun done => ?_, fun _ => ?_⟩⟩
  · unfold Strand.facing
    rw [on, eq]
    exact List.forall_mem_cons.2 ⟨head, tail⟩
  · rw [active] at done
    cases done
  · rw [eq]
    exact List.cons_ne_nil _ _

/-- A strand whose record a step changed only beside what `Ok` reads. -/
theorem Ok.beside (h : w.Ok D st) (frames : y.frames = st.frames) (mode : y.mode.onward = st.mode.onward)
    (to : y.resultTo = st.resultTo) (completed : y.completed = st.completed) (result : y.result = st.result) :
    w.Ok D y := by
  refine ⟨?_, ?_⟩
  · unfold Strand.facing
    rw [frames, mode]
    exact h.frames
  · rw [to, completed, result, frames]
    exact h.result

/-- The wait of a strand over, it goes on at the point its mode gave. -/
theorem Ok.goto (h : w.Ok D st) (on : st.mode.onward = some n) (run : y.mode = .run)
    (frames : y.frames = st.frames) (active : y.completed = false) (some_ : st.frames ≠ []) :
    w.Ok D (Strand.goto y n) := by
  have faced := h.frames
  unfold Strand.facing at faced
  rw [on, ← frames] at faced
  rw [← frames] at some_
  unfold Strand.goto
  split
  · rename_i f rest eq
    rw [eq] at faced
    exact .running run active (List.cons_ne_nil _ _) faced
  · rename_i eq
    exact absurd eq some_

end Records

section Step

variable {m m' : Machine P} {y : Strand P}

private theorem keep (h : w.All D m) (same : m'.strands = m.strands) : w.All D m' := by
  intro st hst
  rw [same] at hst
  exact h st hst

private theorem left (m : Machine P) (s : StrandId) (ks : List EvKind) (act : ActId) :
    ((m.emit s ks).dropActivation act).strands = m.strands := Machine.emit_strands m s ks

private theorem set (h : w.All D m) (hy : w.Ok D y) : w.All D (m.setStrand y) := by
  intro x hx
  rcases FrameStep.setStrand_mem hx with rfl | hx
  · exact hy
  · exact h x hx

private theorem append (h : w.All D m) (same : m'.strands = m.strands ++ [y]) (hy : w.Ok D y) : w.All D m' := by
  intro x hx
  rw [same] at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · obtain rfl := List.mem_singleton.mp hx
    exact hy

private theorem begun (frames : y.frames = [f]) (clear : w.Clear f.point) (none_ : f.children = [])
    (run : y.mode = .run) (active : y.completed = false) : w.Ok D y :=
  .running run active (by rw [frames]; exact List.cons_ne_nil _ _) fun g hg => by
    rw [frames] at hg
    obtain rfl := List.mem_singleton.mp hg
    exact At.clear clear none_

private theorem launch (s o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (i : Nat) (m : Machine P), w.All D m →
      (∀ e ∈ entries, w.Clear e.1) → w.All D (startMembers m s o site cells r i entries).1
  | [], _, _, h, _ => h
  | (entry, args) :: rest, i, m, h, good => by
    rw [startMembers_cons]
    refine launch s o site cells r rest (i + 1) _ ?_ fun e he => good e (List.mem_cons_of_mem _ he)
    unfold startNext
    refine keep ?_ (Machine.emit_strands _ _ _)
    exact append h rfl (begun rfl (good _ List.mem_cons_self) rfl rfl rfl)

private theorem inOrder (o : StrandId) (site : Nat) :
    ∀ (entries : List (P × List (String × Held))) (i : Nat) (m : Machine P), w.All D m →
      (∀ e ∈ entries, w.Clear e.1) → w.All D (inOrderMembers m o site i entries).1 ∧
        ∀ g ∈ (inOrderMembers m o site i entries).2, w.At D g
  | [], _, _, h, _ => ⟨h, fun _ mem => by cases mem⟩
  | (entry, args) :: rest, i, m, h, good => by
    rw [inOrderMembers_cons]
    obtain ⟨ok, frames⟩ := inOrder o site rest (i + 1) (inOrderNext m o site i args) (keep h rfl)
      fun e he => good e (List.mem_cons_of_mem _ he)
    exact ⟨ok, List.forall_mem_cons.2 ⟨At.clear (good _ List.mem_cons_self) rfl, frames⟩⟩

private theorem received {to : Option Place} {results : List Owned} (some_ : to.isSome = true)
    (len : ¬ (!to.toList.isEmpty && results.length != to.toList.length) = true) :
    (results.head?.map Held.owned).isSome = true := by
  cases to with
  | none => cases some_
  | some d =>
    cases results with
    | nil => simp at len
    | cons r rs => rfl

private theorem unreceived {to : Option Place} (some_ : to.isSome = true) (no : ¬ (!to.toList.isEmpty) = true) :
    False := by
  cases to with
  | none => cases some_
  | some d => simp at no

private theorem child_found {y st : Strand P} (same : m'.strands = m.strands ++ [y]) (absent : m.strand? y.id = none)
    (ne : y.id ≠ st.id) : (m'.setStrand st).strand? y.id = some y := by
  rw [FrameStep.strand?_setStrand_other _ ne]
  unfold Machine.strand? at absent ⊢
  rw [same, FrameStep.find?_append_none absent]
  simp

private theorem control {env : Env} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {ctl : Control P}
    {accs : List Access} {eff e : List Effect} (h : applyControl env m st f callers ctl accs eff = .next m' e)
    (hm : w.All D m) (run : st.mode = .run) (frames : st.frames = f :: callers) (active : st.completed = false)
    (hf : w.At D f) (hc : ∀ g ∈ callers, w.At D g) (found : ∃ x, m.strand? st.id = some x)
    (old : ∀ i z, m.strand? i = some z → D i = z.resultTo) (new : ∀ i z, m'.strand? i = some z → D i = z.resultTo)
    (absent : m.strand? (f.origin ++ [(m.counts f.origin).started]) = none)
    (kids : ∀ i ∈ f.children, ∃ x, m.strand? i = some x) (hk : w.Keeps f.point f.act ctl) : w.All D m' := by
  -- The running frame at another point, over its callers.
  have on : ∀ {y : Strand P} {g : Frame P}, y.mode = .run → y.frames = g :: callers → y.completed = false →
      w.At D g → w.Ok D y := fun run frames active hg =>
    .running run active (by rw [frames]; exact List.cons_ne_nil _ _)
      (by rw [frames]; exact List.forall_mem_cons.2 ⟨hg, hc⟩)
  cases ctl with
  | goto next =>
    simp only [applyControl] at h
    cases h
    exact set hm (on run rfl active (hf.same hk))
  | call entry args dests resume =>
    simp only [applyControl] at h
    cases h
    refine set (keep hm ?_) (.running run active (List.cons_ne_nil _ _)
      (List.forall_mem_cons.2 ⟨At.clear hk.1 rfl, List.forall_mem_cons.2 ⟨hf.same hk.2, hc⟩⟩))
    exact (OwnStep.setCounts_strands _ _ _).trans (Machine.emit_strands _ _ _)
  | ret results =>
    cases callers <;> simp only [applyControl, List.isEmpty_nil, List.isEmpty_cons, ↓reduceIte] at h
    all_goals repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         exact keep hm (Machine.emit_strands _ _ _))
      | (cases h
         refine set (keep hm (lifecycleWrite_strands (by assumption)))
           (.run run (fun _ mem => by cases mem) fun some_ => ?_)
         have none_ : st.resultTo = none := by assumption
         have some_ : st.resultTo.isSome = true := some_
         rw [none_] at some_
         cases some_)
      | (cases h
         exact set (keep hm ((writePairs_strands (by assumption)).trans (left _ _ _ _)))
           (.running run active (List.cons_ne_nil _ _) hc))
      | (cases h
         refine set (keep hm (Machine.lastReturn_strands _ _ _))
           (.run run (fun _ mem => by cases mem) fun some_ => ⟨fun _ => ?_, fun open_ => by cases open_⟩)
         first
           | exact received some_ (by assumption)
           | exact (unreceived some_ (by assumption)).elim)
  | tail entry args rel =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         refine set (keep hm ?_) (on run rfl active (At.clear hk.1 rfl))
         exact (OwnStep.setCounts_strands _ _ _).trans (Machine.emit_strands _ _ _))
  | start entry args dest next walk =>
    simp only [applyControl] at h
    cases h
    have apart : f.origin ++ [(m.counts f.origin).started] ≠ st.id := fun e => by
      obtain ⟨x, found⟩ := found
      rw [e, found] at absent
      cases absent
    have to : D (f.origin ++ [(m.counts f.origin).started]) = dest := by
      refine new _ { id := f.origin ++ [(m.counts f.origin).started],
                     frames := [{ point := entry, act := (f.origin ++ [(m.counts f.origin).started], 0),
                                  origin := f.origin ++ [(m.counts f.origin).started] }],
                     resultTo := dest, resultRelease := walk } ?_
      refine child_found (m := m)
        (y := { id := f.origin ++ [(m.counts f.origin).started],
                frames := [{ point := entry, act := (f.origin ++ [(m.counts f.origin).started], 0),
                             origin := f.origin ++ [(m.counts f.origin).started] }],
                resultTo := dest, resultRelease := walk }) ?_ absent apart
      exact Machine.emit_strands _ _ _
    have fresh : f.origin ++ [(m.counts f.origin).started] ∉ f.children := fun mem => by
      obtain ⟨x, there⟩ := kids _ mem
      rw [there] at absent
      cases absent
    refine set (append (y := { id := f.origin ++ [(m.counts f.origin).started],
                               frames := [{ point := entry, act := (f.origin ++ [(m.counts f.origin).started], 0),
                                            origin := f.origin ++ [(m.counts f.origin).started] }],
                               resultTo := dest, resultRelease := walk }) hm ?_ ?_) (on run rfl active ?_)
    · exact Machine.emit_strands _ _ _
    · cases dest with
      | none => exact begun rfl hk.1 rfl rfl rfl
      | some d => exact begun rfl hk.1 rfl rfl rfl
    · cases dest with
      | none => exact hf.addWhole fresh to hk.2.2.1 hk.2.2.2
      | some d =>
        obtain ⟨_, _, k, rfl, notYet, owed, whole, _⟩ := hk
        exact hf.add fresh to notYet owed whole
  | join next =>
    simp only [applyControl] at h
    cases h
    exact set hm (.waiting rfl rfl active (At.clear hk.1 rfl) hc)
  | joinOne dest next =>
    simp only [applyControl] at h
    split at h
    · rename_i i found
      cases h
      obtain ⟨_, k, rfl, owed, rest, whole, _⟩ := hk
      have mem := List.mem_of_find?_eq_some found
      have to : D i = some (w.place f.act k) := by
        have named := List.find?_some found
        obtain ⟨x, there⟩ := kids i mem
        rw [there] at named
        rw [old i x there]
        simpa using named
      exact set hm (.waiting rfl rfl active (hf.take mem to owed rest whole) hc)
    · cases h
  | overlap members cells next =>
    obtain ⟨entries, same⟩ := hk
    simp only [applyControl] at h
    have counted : w.All D (m.setCounts f.origin
        { m.counts f.origin with sites := (m.counts f.origin).sites + 1 }) := keep hm rfl
    split at h
    · cases h
      exact set (keep (launch _ _ _ _ _ members 0 _ counted entries) rfl)
        (.waiting rfl frames active (hf.same same) hc)
    · cases h
      obtain ⟨ok, made⟩ := inOrder f.origin (m.counts f.origin).sites members 0 _ counted entries
      refine set (keep ok (Machine.emit_strands _ _ _)) (.running run active
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) ?_)
      intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact made g hg
      · exact (List.forall_mem_cons.2 ⟨hf.same same, hc⟩ : ∀ g ∈ { f with point := next } :: callers, w.At D g) g hg
  | create kind walk v dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set (keep hm ((OwnStep.setCounts_strands _ _ _).trans (create_strands (by assumption))))
        (on run rfl active (hf.same hk))
    · cases h
  | share o dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set (keep hm (OwnStep.share_strands (by assumption))) (on run rfl active (hf.same hk))
    · cases h
  | close handle dest next => exact hk.elim
  | scopeExit ends rel next =>
    simp only [applyControl] at h
    split at h
    · cases h
      refine set (keep hm ?_) (on run rfl active (hf.same hk))
      split
      · rfl
      · exact Machine.emit_strands _ _ _
    · cases h
  | atomicBegin target header next =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         exact set (keep hm (OwnStep.begins_strands (by assumption))) (.waiting rfl frames active (hf.same hk) hc))
  | atomicEnd next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set (keep hm (OwnStep.complete_strands _ (by assumption))) (on run rfl active (hf.same hk))
    · cases h
  | host fn args waits dest writes next =>
    simp only [applyControl] at h
    split at h
    · split at h
      · cases h
      · cases h
        refine set (keep hm ?_) (.waiting rfl rfl active (hf.same hk) hc)
        exact (Machine.emit_strands _ _ _).trans rfl
    · split at h
      · cases h
      · rename_i wrote
        split at h
        · rename_i stored
          cases h
          exact set (keep hm ((lifecycleWrite_strands stored).trans ((writePairs_strands wrote).trans
            ((Machine.emit_strands _ _ _).trans rfl)))) (on run rfl active (hf.same hk))
        · cases h
  | input => exact hk.elim
  | endExecution fn args status dest =>
    simp only [applyControl] at h
    split at h
    · cases h
    · cases h
      exact keep hm ((OwnStep.setCounts_strands _ _ _).trans ((Machine.emit_strands _ _ _).trans rfl))

private theorem owed {st : Strand P} {p : Pending} {e : List Effect} (h : pendingStep m st p = .next m' e)
    (hm : w.All D m) (active : st.completed = false) (hst : w.Ok D st) : w.All D m' := by
  cases p with
  | release q walk =>
    simp only [pendingStep] at h
    split at h
    · cases h
      exact set (keep hm (release_strands (by assumption))) (hst.beside rfl rfl rfl rfl rfl)
    · cases h
  | endOfLife o r =>
    simp only [pendingStep] at h
    split at h
    · cases h
      exact set (keep hm (endOfLife_strands (by assumption))) (hst.beside rfl rfl rfl rfl rfl)
    · cases h
  | drop act =>
    simp only [pendingStep] at h
    split at h
    · cases h
    · cases h
      refine set (keep hm (Machine.emit_strands _ _ _)) ⟨hst.frames, fun some_ => ?_⟩
      have still := (hst.result some_).2 active
      refine ⟨fun done => ?_, fun _ => still⟩
      have done : (st.completed || (st.frames.isEmpty && st.pending.isEmpty)) = true := done
      cases eq : st.frames with
      | nil => exact absurd eq still
      | cons g rest => simp [active, eq] at done

private theorem goto_to {st : Strand P} {next : P} : (Strand.goto st next).resultTo = st.resultTo := by
  unfold Strand.goto
  split <;> rfl

private theorem goto_id {st : Strand P} {next : P} : (Strand.goto st next).id = st.id := by
  unfold Strand.goto
  split <;> rfl

private theorem control_to {env : Env} {st y : Strand P} {f : Frame P} {callers : List (Frame P)} {ctl : Control P}
    {accs : List Access} {eff e : List Effect} {s : StrandId}
    (h : applyControl env m st f callers ctl accs eff = .next m' e) (id : st.id = s)
    (still : ∀ y, m.strand? s = some y → y.resultTo = st.resultTo) (hy : m'.strand? s = some y) :
    y.resultTo = st.resultTo := by
  cases ctl <;> simp only [applyControl] at h
  all_goals repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h
       exact (congrArg Strand.resultTo (ReadyArrivalsProof.setStrand_found hy id)).trans rfl)
    | (cases h
       refine still y ?_
       rw [← hy]
       refine Eq.symm (StrandOrigins.strand?_same ?_ s)
       exact Machine.emit_strands _ _ _)

private theorem commit_found {e : List Effect} {s : StrandId} : (commit m e).strand? s = m.strand? s := rfl

private theorem produce_to {env : Env} {s : StrandId} {st y : Strand P} (h : produceStep env m s = some m')
    (hs : m.strand? s = some st) (hy : m'.strand? s = some y) : y.resultTo = st.resultTo := by
  have id : st.id = s := by simpa using List.find?_some hs
  simp only [produceStep, hs] at h
  split at h
  · split at h
    · split at h
      · cases h
        exact (congrArg Strand.resultTo (ReadyArrivalsProof.setStrand_found (commit_found.symm.trans hy) id)).trans rfl
      · cases h
    · cases h
  · cases h

/-- The place a strand's result goes to. -/
def dest (m : Machine P) (i : StrandId) : Option Place := (m.strand? i).bind (·.resultTo)

theorem dest_of {i : StrandId} {z : Strand P} (h : m.strand? i = some z) : dest m i = z.resultTo := by
  rw [dest, h]
  rfl

variable {C : Type} [Code C P] {c : C} {env : Env} {G : P → Prop}

private theorem own (rows : w.Kept c G) (settled : m.SettledIn G) {s : StrandId} {e : List Effect}
    (framed : ∀ st, m.strand? s = some st → RunningFrames.Framed st)
    (h : stepStrand c env m s = .next m' e) (hm : w.All D m)
    (old : ∀ i z, m.strand? i = some z → D i = z.resultTo) (new : ∀ i z, m'.strand? i = some z → D i = z.resultTo)
    (absent : ∀ o, m.strand? (o ++ [(m.counts o).started]) = none)
    (kids : ∀ st, m.strand? s = some st → ∀ g ∈ st.frames, ∀ i ∈ g.children, ∃ x, m.strand? i = some x) :
    w.All D m' := by
  obtain ⟨live, ⟨st, hs, active⟩, room⟩ := stepStrand_next_shape h
  have hst : w.Ok D st := hm st (List.mem_of_find?_eq_some hs)
  have points := settled st (List.mem_of_find?_eq_some hs)
  have hid : st.id = s := by simpa using List.find?_some hs
  simp only [stepStrand, live, hs, active, room, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · exact owed h hm rfl (hst.beside rfl rfl rfl active.symm rfl)
  · rename_i owes
    have owes : st.pending = [] := owes
    have some_ : st.frames ≠ [] := by
      rcases framed st hs with done | frames | ⟨qs, act, eq⟩
      · rw [active] at done
        cases done
      · exact frames
      · rw [owes] at eq
        exact absurd eq.symm (List.append_ne_nil_of_right_ne_nil qs (List.cons_ne_nil _ _))
    split at h
    · rename_i mode
      have mode : st.mode = .run := mode
      simp only [rowStep] at h
      split at h
      · cases h
      · rename_i f callers eq
        have eq : st.frames = f :: callers := eq
        have frames : ∀ g ∈ f :: callers, w.At D g := by
          have faced := hst.frames
          rw [facing_run mode, eq] at faced
          exact faced
        split at h
        · cases h
        · rename_i row
          have point : G f.point := points.1 f (by rw [eq]; exact List.mem_cons_self)
          have strands : ∀ (evs : List RowEvent) (store : Store) (accs : List Access),
              ((({ m with store } : Machine P).emit st.id (evs.map RowEvent.toEvKind)).noteClaims accs).strands =
                m.strands := by
            intro evs store accs
            rw [Machine.noteClaims_strands, Machine.emit_strands]
          have looks := fun (evs : List RowEvent) (store : Store) (accs : List Access) (i : StrandId) =>
            StrandOrigins.strand?_same (strands evs store accs) i
          refine control h (keep hm (strands _ _ _)) mode eq rfl (frames f List.mem_cons_self)
            (fun g hg => frames g (List.mem_cons_of_mem _ hg)) ⟨st, ?_⟩ (fun i z hz => old i z ?_) new ?_
            (fun i hi => ?_) (own_execRow_finishes st.reach (rows.rows _ _ point) row)
          · refine (looks _ _ _ _).trans ?_
            show m.strand? st.id = some st
            rw [hid]
            exact hs
          · exact (looks _ _ _ _).symm.trans hz
          · rw [Strands.noteClaims_counts, StepWalk.counts_emit]
            exact (looks _ _ _ _).trans (absent _)
          · obtain ⟨x, hx⟩ := kids st hs f (by rw [eq]; exact List.mem_cons_self) i hi
            exact ⟨x, (looks _ _ _ _).trans hx⟩
    · rename_i ids cells next eq
      have eq : st.mode = .joining ids cells next := eq
      split at h
      · cases h
      · split at h
        · rename_i reduced
          split at h
          · rename_i joined
            cases h
            refine set (keep hm ?_) (hst.goto (by rw [eq]; rfl) rfl rfl rfl some_)
            exact (Machine.emit_strands _ _ _).trans ((OwnStep.joinResults_strands _ joined).trans
              ((OwnStep.reduceCells_strands _ reduced).trans (Machine.emit_strands _ _ _)))
          · cases h
        · cases h
    · rename_i k dest writes next made eq
      have eq : st.mode = .host k dest writes next made := eq
      have on : st.mode.onward = some next := by
        rw [eq]
        rfl
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h
           exact set (keep hm ((lifecycleWrite_strands (by assumption)).trans (Machine.emit_strands _ _ _)))
             (hst.goto on rfl rfl rfl some_))
    · rename_i o hd seen next eq
      have eq : st.mode = .atomic o hd seen next := eq
      have faced : ∀ {y : Strand P}, y.mode.onward = some next → y.frames = st.frames → y.completed = false →
          w.Ok D y := by
        intro y on same open_
        refine ⟨?_, fun _ => ⟨fun done => ?_, fun _ => by rw [same]; exact some_⟩⟩
        · have was := hst.frames
          unfold Strand.facing at was ⊢
          rw [eq] at was
          rw [on, same]
          exact was
        · rw [open_] at done
          cases done
      simp only [atomicStep] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h
           exact set (keep hm (Machine.emit_strands _ _ _)) (faced rfl rfl rfl))
        | (cases h
           exact set (keep hm (Machine.emit_strands _ _ _)) (hst.goto (by rw [eq]; rfl) rfl rfl rfl some_))
        | (cases h
           exact set hm (faced rfl rfl rfl))

/-- A step leaves the stepping strand the place its result goes to. -/
private theorem step_to {s : StrandId} {e : List Effect} {st y : Strand P}
    (h : stepStrand c env m s = .next m' e) (hs : m.strand? s = some st) (hy : m'.strand? s = some y) :
    y.resultTo = st.resultTo := by
  obtain ⟨live, ⟨st', hs', active⟩, room⟩ := stepStrand_next_shape h
  cases hs.symm.trans hs'
  have id : st.id = s := by simpa using List.find?_some hs
  simp only [stepStrand, live, hs, active, room, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · rename_i p rest _
    cases p <;> simp only [pendingStep] at h <;> split at h
    all_goals first
      | (cases h; done)
      | (cases h
         exact (congrArg Strand.resultTo (ReadyArrivalsProof.setStrand_found hy id)).trans rfl)
  · split at h
    · simp only [rowStep] at h
      split at h
      · cases h
      · split at h
        · cases h
        · refine (control_to h id (fun y there => ?_) hy).trans rfl
          have there : m.strand? s = some y :=
            (StrandOrigins.strand?_same
              (by rw [Machine.noteClaims_strands, Machine.emit_strands]) s).symm.trans there
          rw [hs] at there
          cases there
          rfl
    · split at h
      · cases h
      · split at h
        · split at h
          · cases h
            exact (congrArg Strand.resultTo (ReadyArrivalsProof.setStrand_found hy (goto_id.trans id))).trans goto_to
          · cases h
        · cases h
    · split at h
      · cases h
      · split at h
        · cases h
          exact (congrArg Strand.resultTo (ReadyArrivalsProof.setStrand_found hy (goto_id.trans id))).trans goto_to
        · cases h
    · simp only [atomicStep] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h
           exact (congrArg Strand.resultTo (ReadyArrivalsProof.setStrand_found hy id)).trans rfl)
        | (cases h
           exact (congrArg Strand.resultTo (ReadyArrivalsProof.setStrand_found hy (goto_id.trans id))).trans goto_to)

/-- A step keeps the place each strand's result goes to. -/
theorem dest_kept {src : StepSource} (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some m') {i : StrandId} {z : Strand P} (hz : m.strand? i = some z) :
    dest m' i = z.resultTo := by
  have inv := FrameStep.inv_reaches reach (FrameStep.inv_start c)
  by_cases live : src = .terminate
  · subst live
    have same : m'.strands = m.strands := by
      simp only [stepAt, terminateStep] at step
      repeat' split at step
      all_goals first
        | (cases step; done)
        | (cases step; rfl)
    exact dest_of ((StrandOrigins.strand?_same same i).trans hz)
  obtain ⟨x, y, hs, mv⟩ := (StrandOrigins.moved inv (StrandOrigins.everyone reach) step).resolve_left live
  by_cases mine : i = src.concerns
  · subst mine
    obtain rfl : x = z := Option.some.inj (hs.symm.trans hz)
    rw [dest_of mv.here]
    cases src with
    | terminate => exact absurd rfl live
    | host s =>
      simp only [stepAt] at step
      split at step
      · exact produce_to step hs mv.here
      · cases step
    | strand s =>
      have step : stepBy c env m s = some m' := step
      obtain ⟨n', e, next⟩ := stepBy_next step
      simp only [stepBy, next] at step
      split at step
      · cases step
        exact step_to next hs mv.here
      · cases step
  · obtain ⟨z', hz'⟩ := mv.present i ⟨z, hz⟩
    rcases mv.others i z' mine hz' with same | ⟨_, j, le, e⟩
    · rw [dest_of hz', Option.some.inj (hz.symm.trans same)]
    · have res := inv.ids z (List.mem_of_find?_eq_some hz)
      rw [Lineage.foundId hz, e] at res
      exact absurd (res _ j (List.prefix_refl _)) (Nat.not_lt.mpr le)

/-- A step keeps each strand and the place its result goes to. -/
theorem strand_kept {src : StepSource} (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some m') {i : StrandId} {z : Strand P} (hz : m.strand? i = some z) :
    ∃ z', m'.strand? i = some z' ∧ z'.resultTo = z.resultTo := by
  suffices there : ∃ z', m'.strand? i = some z' by
    obtain ⟨z', found⟩ := there
    exact ⟨z', found, (dest_of found).symm.trans (dest_kept reach step hz)⟩
  by_cases live : src = .terminate
  · subst live
    have same : m'.strands = m.strands := by
      simp only [stepAt, terminateStep] at step
      repeat' split at step
      all_goals first
        | (cases step; done)
        | (cases step; rfl)
    exact ⟨z, (StrandOrigins.strand?_same same i).trans hz⟩
  · obtain ⟨_, _, _, moved⟩ := (StrandOrigins.moved (FrameStep.inv_reaches reach (FrameStep.inv_start c))
      (StrandOrigins.everyone reach) step).resolve_left live
    exact moved.present i ⟨z, hz⟩

theorem strand_along {n : Machine P} (reach : Reaches c env (Machine.start c) m) (path : Reaches c env m n)
    {i : StrandId} {z : Strand P} (hz : m.strand? i = some z) :
    ∃ z', n.strand? i = some z' ∧ z'.resultTo = z.resultTo := by
  induction path generalizing z with
  | refl => exact ⟨z, hz, rfl⟩
  | step m m' n src step _ ih =>
    obtain ⟨z', found, same⟩ := strand_kept reach step hz
    obtain ⟨z'', found', same'⟩ := ih (reach.tail step) found
    exact ⟨z'', found', same'.trans same⟩

/-- Every strand of a reached machine has the contexts its frames' points
owe. -/
theorem all (rows : w.Kept c G) (settle : RowsSettle c G) (reach : Reaches c env (Machine.start c) m) :
    w.All (dest m) m := by
  refine reaches_invariant (c := c) (env := env) (m₀ := Machine.start c) (fun m => w.All (dest m) m) ?_ ?_ reach
  · intro st hst
    obtain rfl := List.mem_singleton.mp hst
    exact begun rfl rows.entry rfl rfl rfl
  intro m n src here hm step
  have inv := FrameStep.inv_reaches here (FrameStep.inv_start c)
  have everyone := StrandOrigins.everyone here
  have nodup := strandIds_nodup here
  have fresh : ∀ o, m.strand? (o ++ [(m.counts o).started]) = none := by
    intro o
    cases hz : m.strand? (o ++ [(m.counts o).started]) with
    | none => rfl
    | some z =>
      have res := inv.ids z (List.mem_of_find?_eq_some hz)
      rw [Lineage.foundId hz] at res
      exact absurd (res _ _ (List.prefix_refl _)) (Nat.lt_irrefl _)
  have old : ∀ i z, m.strand? i = some z → dest n i = z.resultTo := fun i z hz => dest_kept here step hz
  have kids : ∀ s st, m.strand? s = some st → ∀ g ∈ st.frames, ∀ i ∈ g.children, ∃ x, m.strand? i = some x :=
    fun s st hs g hg i hi =>
      (everyone s st hs).kids i (List.mem_append_left _ (List.mem_flatMap.2 ⟨g, hg, hi⟩))
  have hm : w.All (dest n) m := by
    intro st hst
    have ok := hm st hst
    have hs : m.strand? st.id = some st := strand?_of_nodup nodup hst
    refine ⟨fun f hf => (ok.frames f hf).congr fun i hi => ?_, ok.result⟩
    have from' : ∃ g ∈ st.frames, i ∈ g.children := by
      unfold Strand.facing at hf
      cases on : st.mode.onward with
      | none =>
        rw [on] at hf
        exact ⟨f, hf, hi⟩
      | some n =>
        cases eq : st.frames with
        | nil =>
          rw [on, eq] at hf
          cases hf
        | cons g rest =>
          rw [on, eq] at hf
          rcases List.mem_cons.1 hf with rfl | hf
          · exact ⟨g, List.mem_cons_self, hi⟩
          · exact ⟨f, List.mem_cons_of_mem _ hf, hi⟩
    obtain ⟨g, hg, hi⟩ := from'
    obtain ⟨x, hx⟩ := kids _ st hs g hg i hi
    rw [old i x hx, dest_of hx]
  cases src with
  | terminate =>
    simp only [stepAt, terminateStep] at step
    repeat' split at step
    all_goals first
      | (cases step; done)
      | (cases step; exact keep hm rfl)
  | host s =>
    simp only [stepAt] at step
    split at step
    · unfold produceStep at step
      split at step
      · cases step
      · rename_i st hs
        split at step
        · rename_i k dest writes next eq
          have on : st.mode.onward = some next := by
            rw [eq]
            rfl
          split at step
          · dsimp only at step
            split at step
            · rename_i made
              cases step
              obtain ⟨u, wrote, rfl⟩ := produce_writes made
              refine keep (m := (u.markHost m.trace.size).setStrand
                { st with mode := .host k dest writes next (some (env.inputs.hostOutcome st.origin k)) })
                (set (keep hm ((writePairs_strands wrote).trans (Machine.emit_strands _ _ _)))
                  ((hm st (List.mem_of_find?_eq_some hs)).beside rfl on.symm rfl rfl rfl)) rfl
            · cases step
          · cases step
        · cases step
    · cases step
  | strand s =>
    have step' : stepBy c env m s = some n := step
    obtain ⟨n', e, next⟩ := stepBy_next step'
    simp only [stepBy, next] at step'
    split at step'
    · cases step'
      refine keep (own rows (SourceStops.settled settle here) (fun st hs => RunningFrames.framed here s st hs) next hm old
        (fun i z hz => dest_of (m := commit n' e) hz) fresh (kids s)) rfl
    · cases step'

end Step

variable {C : Type} [Code C P] {c : C} {env : Env} {G : P → Prop} {m : Machine P}

/-- No strand is stuck for a start's join: a return and a self-tail transfer
leave no context, a join finds the one it names, and a joined one has its
binding's result. -/
theorem joined (rows : w.Kept c G) (settle : RowsSettle c G) (reach : Reaches c env (Machine.start c) m)
    {s : StrandId} {why : String} (h : SourceStops.MachineStop c env m s why) :
    (MemberWaits c m s ∧ why = whyMemberHost) ∨ why ∈ statementStops ∨ why ∈ guardStops ∨
      why ∈ reduceStops := by
  have ok := all rows settle reach
  -- The running frame's contexts, and its row's control.
  have runs : ∀ {st : Strand P} {f : Frame P} {callers : List (Frame P)}, RunningFrame c env m s st f →
      st.frames = f :: callers → w.At (dest m) f ∧ RowFinishes (w.Keeps f.point f.act) (Code.rowAt c f.point f.act) := by
    intro st f callers running eq
    obtain ⟨_, _, found, _, mode, _⟩ := running
    have mem := List.mem_of_find?_eq_some found
    have faced := (ok st mem).frames
    rw [facing_run mode, eq] at faced
    exact ⟨faced f List.mem_cons_self, rows.rows _ _
      ((SourceStops.settled settle reach st mem).1 f (by rw [eq]; exact List.mem_cons_self))⟩
  cases h with
  | member waits eq => exact .inl ⟨waits, eq⟩
  | beginning _ _ _ _ mem => exact .inr (.inl mem)
  | guard _ _ _ _ _ _ _ mem => exact .inr (.inr (.inl mem))
  | reducing _ _ _ _ _ mem => exact .inr (.inr (.inr mem))
  | leaving running eq row children left_ =>
    obtain ⟨at_, keeps⟩ := runs running eq
    have kept := own_execRow_finishes _ keeps row
    rcases left_ with ⟨_, rs, rfl⟩ | ⟨_, e, args, rel, rfl⟩
    · exact absurd (at_.none_left kept.1 kept.2) children
    · exact absurd (at_.none_left kept.2.1 kept.2.2) children
  | joining running eq row missing _ =>
    obtain ⟨at_, keeps⟩ := runs running eq
    obtain ⟨_, k, rfl, owed, _⟩ := own_execRow_finishes _ keeps row
    obtain ⟨i, mem, to⟩ := at_.child owed
    unfold dest at to
    obtain ⟨x, there, to⟩ := Option.bind_eq_some_iff.1 to
    exact absurd to (missing i mem x there)
  | received _ _ _ found done to none_ _ =>
    have result := ((ok _ (List.mem_of_find?_eq_some found)).result to).1 done
    rw [none_] at result
    cases result

end Owing

end Kernel

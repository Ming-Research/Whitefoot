module

public import Whitefoot.DescribeProof.Forms.Walks
public import Whitefoot.DescribeProof.HostPassed
public import Whitefoot.DescribeProof.InPlaceCalls
public import Whitefoot.DescribeProof.RootTypes.Typed

/-!
# Host arguments at a continuation (#2192)

The control retains the owned arguments and the places selected for
writing. The distinction between a reference and a range comes from
the check on the full argument list before the control was made.
-/

@[expose] public section


namespace Kernel.DescribeProof.HostCalls

open FormsProof

/-- The walk of all the arguments has one end independently of what
the target does with their values. -/
theorem ends_arguments {P : Type} {r : StrandReach} (prm : RowParams) (source : Source)
    (act : ActId) (scope : List (String × String)) (fuel : Nat) (trees : List Tree) :
    Ends (P := P) r (withAtoms prm source act scope fuel trees) := by
  induction trees with
  | nil => exact Ends.gives []
  | cons a tail ih =>
    exact Ends.andThen (V := fun h k => withAtoms prm source act scope fuel tail fun hs => k (h :: hs))
      (ends_atom prm source act scope fuel a) fun h =>
        Ends.andThen (V := fun hs k => k (h :: hs)) ih fun hs => Ends.gives (h :: hs)

section Arguments

variable {r : StrandReach} {prm : RowParams} {source : Source} {act : ActId}
  {scope : List (String × String)} {fuel : Nat} {u store : Store} {events : List RowEvent}
  {hs : List Held} {trees : List Tree}

/-- Split the successful argument walk at the first atom, retaining the
intermediate store and the events needed to resume the walk. -/
theorem argument_cons {a : Tree}
    (walk : Walks (Q := SourcePt) r u (withAtoms prm source act scope fuel (a :: trees)) (.gives store events hs)) :
    ∃ mid first rest h tail, hs = h :: tail ∧ events = first ++ rest ∧
      Walks (Q := SourcePt) r u (withAtom prm source act scope fuel a) (.gives mid first h) ∧
      Walks (Q := SourcePt) r mid (withAtoms prm source act scope fuel trees) (.gives store rest tail) := by
  obtain ⟨one, headWalk, _⟩ := ends_atom (P := SourcePt) (r := r) prm source act scope fuel a u
  cases one with
  | stops why =>
    have stopped : Walks (Q := SourcePt) r u (withAtoms prm source act scope fuel (a :: trees)) (.stops why) :=
      fun k acc => headWalk (fun h => withAtoms prm source act scope fuel trees fun vs => k (h :: vs)) acc
    cases walk.unique stopped
  | gives mid first h =>
    obtain ⟨two, tailWalk, _⟩ := ends_arguments (P := SourcePt) (r := r) prm source act scope fuel trees mid
    cases two with
    | stops why =>
      have stopped : Walks (Q := SourcePt) r u (withAtoms prm source act scope fuel (a :: trees)) (.stops why) := by
        intro k acc
        rw [withAtoms, headWalk (fun x => withAtoms prm source act scope fuel trees fun vs => k (x :: vs)) acc,
          tailWalk (fun vs => k (h :: vs)) (acc ++ first)]
      cases walk.unique stopped
    | gives last rest tail =>
      have full : Walks (Q := SourcePt) r u (withAtoms prm source act scope fuel (a :: trees))
          (.gives last (first ++ rest) (h :: tail)) := by
        intro k acc
        rw [withAtoms, headWalk (fun x => withAtoms prm source act scope fuel trees fun vs => k (x :: vs)) acc,
          tailWalk (fun vs => k (h :: vs)) (acc ++ first), List.append_assoc]
      cases walk.unique full
      exact ⟨mid, first, rest, h, tail, rfl, rfl, headWalk, tailWalk⟩

theorem argument_count
    (walk : Walks (Q := SourcePt) r u (withAtoms prm source act scope fuel trees) (.gives store events hs)) :
    hs.length = trees.length := by
  induction trees generalizing u events hs with
  | nil =>
    have empty : Walks (Q := SourcePt) r u (withAtoms prm source act scope fuel []) (.gives u [] []) :=
      fun k acc => by rw [withAtoms, List.append_nil]
    cases walk.unique empty
    rfl
  | cons a trees ih =>
    obtain ⟨_, _, _, _, _, rfl, _, _, tail⟩ := argument_cons walk
    exact congrArg Nat.succ (ih tail)

/-- Isolate an argument at its actual store. Earlier atoms may have
consumed bindings, so a walk from the original store would not suffice. -/
theorem argument_at
    (walk : Walks (Q := SourcePt) r u (withAtoms prm source act scope fuel trees) (.gives store events hs))
    {i : Nat} {a : Tree} {h : Held} (tree : trees[i]? = some a) (held : hs[i]? = some h) :
    ∃ start finish pre here post, events = pre ++ here ++ post ∧
      Walks (Q := SourcePt) r u (withAtoms prm source act scope fuel (trees.take i))
        (.gives start pre (hs.take i)) ∧
      Walks (Q := SourcePt) r start (withAtom prm source act scope fuel a) (.gives finish here h) ∧
      Walks (Q := SourcePt) r finish (withAtoms prm source act scope fuel (trees.drop (i + 1)))
        (.gives store post (hs.drop (i + 1))) := by
  induction trees generalizing u events hs i with
  | nil => simp at tree
  | cons b trees ih =>
    obtain ⟨mid, first, rest, x, xs, rfl, rfl, headWalk, tailWalk⟩ := argument_cons walk
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at tree held
      subst b x
      exact ⟨u, mid, [], first, rest, by rw [List.nil_append],
        fun k acc => by rw [List.take_zero, withAtoms, List.take_zero, List.append_nil], headWalk, tailWalk⟩
    | succ j =>
      obtain ⟨start, finish, pre, here, post, rfl, before, one, after⟩ := ih tailWalk
        (i := j) (by simpa using tree) (by simpa using held)
      refine ⟨start, finish, first ++ pre, here, post, by simp only [List.append_assoc], ?_, one, after⟩
      intro k acc
      rw [List.take_succ_cons, List.take_succ_cons, withAtoms,
        headWalk (fun y => withAtoms prm source act scope fuel (trees.take j) fun ys => k (y :: ys)) acc,
        before (fun ys => k (x :: ys)) (acc ++ first), List.append_assoc]

end Arguments

def ownedInputs (hs : List Held) : List Owned :=
  hs.filterMap fun | .owned w => some w | _ => none

def referenceInputs (hs : List Held) : List Held :=
  hs.filter (·.targets.isSome)

/-- The control retains all owned values. Once the positions of the
references are known, only the references themselves remain to compare. -/
private theorem reassemble {xs ys : List Held}
    (modes : xs.map (·.targets.isSome) = ys.map (·.targets.isSome))
    (owned : ownedInputs xs = ownedInputs ys)
    (refs : referenceInputs xs = referenceInputs ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using modes.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at modes
    | cons y ys =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at modes
      obtain ⟨kind, tail⟩ := modes
      have same : x = y := by
        cases x <;> cases y <;> simp [Held.targets, ownedInputs, referenceInputs] at kind owned refs ⊢
        all_goals first | exact owned.1 | exact refs.1
      subst y
      apply congrArg (List.cons x)
      apply ih tail
      · cases x <;> simpa [ownedInputs] using owned
      · cases x <;> simpa [referenceInputs, Held.targets] using refs

private theorem ordered_references {xs ys : List Held}
    (flags : xs.map (·.targets.isSome) = ys.map (·.targets.isSome))
    (same : ∀ (i : Nat) u v, xs[i]? = some u → ys[i]? = some v →
      u.targets.isSome = true → v.targets.isSome = true → u = v) :
    referenceInputs xs = referenceInputs ys := by
  induction xs generalizing ys with
  | nil =>
    have eq : ys = [] := by simpa using flags.symm
    rw [eq]
  | cons x xs ih =>
    cases ys with
    | nil => simp at flags
    | cons y ys =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at flags
      have tail := ih flags.2 (fun i u v => same (i + 1) u v)
      unfold referenceInputs at tail ⊢
      by_cases ref : x.targets.isSome = true
      · have eq := same 0 x y rfl rfl ref (flags.1.symm.trans ref)
        subst y
        simp [ref, tail]
      · have other : y.targets.isSome ≠ true := fun yes => ref (flags.1.trans yes)
        simp [ref, other, tail]

/-- Two valuations of a row agree on all arguments when the control
fixes their owned inputs and one last event fixes their reference slots. -/
theorem same_host_inputs {xs ys checked : List Held}
    (flags : xs.map (·.targets.isSome) = ys.map (·.targets.isSome))
    (owned : ownedInputs xs = ownedInputs ys)
    (left : ∀ (i : Nat) u, xs[i]? = some u → u.targets.isSome = true → checked[i]? = some u)
    (right : ∀ (i : Nat) u, ys[i]? = some u → u.targets.isSome = true → checked[i]? = some u) :
    xs = ys := by
  refine reassemble flags owned (ordered_references flags ?_)
  intro i u v x y ref other
  exact Option.some.inj ((left i u x ref).symm.trans (right i v y other))

private theorem inputs_after {lead : List Held} {r : StrandReach} {prm : RowParams} {source : Source}
    {act : ActId} {scope : List (String × String)} {fuel : Nat} {trees : List Tree}
    {mk : SourcePt → List Passed → SourcePt} {t : CallTarget} {dest : Place} {resume : Option SourcePt}
    {u store : Store} {acc events : List RowEvent} {fn : HostFn} {args : List Owned} {waits : Bool}
    {d : Place} {writes : List Place} {next : SourcePt}
    (ran : execRow r (withAtoms prm source act scope fuel trees fun hs =>
      enterTarget mk t (lead ++ hs) dest resume) u acc =
      .ok store events (.host fn args waits d writes next)) :
    d = dest ∧ resume = some next ∧ waits = t.waits ∧ (∃ names, t.kind = .host fn names false) ∧
    ∃ hs bindings more, passArgs t.params (lead ++ hs) = .ok bindings ∧ ownedInputs (lead ++ hs) = args ∧ events = acc ++ more ∧
      Walks (Q := SourcePt) r u (withAtoms prm source act scope fuel trees) (.gives store more hs) ∧
      FormsProof.Passes (P := SourcePt) r u (withAtoms prm source act scope fuel trees) (.gives store more hs) := by
  obtain ⟨fin, walk, prefix_⟩ := ends_arguments (P := SourcePt) (r := r) prm source act scope fuel trees u
  cases fin with
  | stops why =>
    rw [walk (fun hs => enterTarget mk t (lead ++ hs) dest resume) acc] at ran
    cases ran
  | gives v more hs =>
    rw [walk (fun hs => enterTarget mk t (lead ++ hs) dest resume) acc] at ran
    unfold enterTarget withPassed at ran
    cases pass : passArgs t.params (lead ++ hs) with
    | error why => simp [pass, execRow] at ran
    | ok bindings =>
      rw [pass] at ran
      cases resume with
      | none => cases ran
      | some q =>
        cases kind : t.kind with
        | supplied entry => rw [kind] at ran; cases ran
        | host hostFn names ends =>
          rw [kind] at ran
          cases ends with
          | true =>
            simp only [↓reduceIte] at ran
            split at ran <;> cases ran
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, execRow] at ran
            cases ran
            exact ⟨rfl, rfl, rfl, ⟨names, rfl⟩, hs, bindings, more, pass, rfl, rfl, walk, prefix_⟩

/-- Recover the complete list before the control discards references.
The argument events and store are precisely those of the row. -/
theorem target_inputs {r : StrandReach} {prm : RowParams} {source : Source}
    {act : ActId} {scope : List (String × String)} {fuel : Nat} {trees : List Tree}
    {mk : SourcePt → List Passed → SourcePt} {t : CallTarget} {dest : Place} {resume : Option SourcePt}
    {u store : Store} {acc events : List RowEvent} {fn : HostFn} {args : List Owned} {waits : Bool}
    {d : Place} {writes : List Place} {next : SourcePt}
    (ran : execRow r (targetRow mk prm source act scope fuel t trees dest resume) u acc =
      .ok store events (.host fn args waits d writes next)) :
    d = dest ∧ resume = some next ∧ waits = t.waits ∧ (∃ names, t.kind = .host fn names false) ∧
    ∃ hs bindings more, passArgs t.params hs = .ok bindings ∧ ownedInputs hs = args ∧ events = acc ++ more ∧
      Walks (Q := SourcePt) r u (withAtoms prm source act scope fuel trees) (.gives store more hs) ∧
      FormsProof.Passes (P := SourcePt) r u (withAtoms prm source act scope fuel trees) (.gives store more hs) :=
  inputs_after (lead := []) (mk := mk) (t := t) (dest := dest) (resume := resume)
    (prm := prm) (source := source) (act := act) (scope := scope) (fuel := fuel) (trees := trees) ran

/-- The target and its old value come from one evaluation of the place.
Consuming and copying have different resulting stores. -/
def updateHead (prm : RowParams) (source : Source) (act : ActId)
    (scope : List (String × String)) (fuel : Nat) (up : TargetUpdate)
    (k : Place × Held → Row SourcePt) : Row SourcePt :=
  takeUpdated prm source act scope fuel up.place up.moves (fun p v => k (p, v))

private theorem ends_update_head {r : StrandReach} (prm : RowParams) (source : Source) (act : ActId)
    (scope : List (String × String)) (fuel : Nat) (up : TargetUpdate) :
    Ends r (updateHead prm source act scope fuel up) := by
  unfold updateHead takeUpdated
  refine Ends.andThen (V := fun (q : KeyedPlace) (k : Place × Held → Row SourcePt) =>
    if up.moves then .consume q.place (fun h => k (q.place, h)) true
    else .read q.place (fun h => k (q.place, h)))
    (ends_place prm source act scope fuel up.place) ?_
  intro q
  cases up.moves with
  | true =>
    simp only [↓reduceIte]
    exact Ends.andThen (V := fun (h : Held) (k : Place × Held → Row SourcePt) => k (q.place, h)) (Ends.consume q.place true)
      fun h => Ends.gives (q.place, h)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact Ends.andThen (V := fun (h : Held) (k : Place × Held → Row SourcePt) => k (q.place, h)) (Ends.read q.place)
      fun h => Ends.gives (q.place, h)

/-- The old value is passed at index zero. Only the tail walks from
the store left by the target access, including its possible hole. -/
theorem target_update_inputs {r : StrandReach} {prm : RowParams} {source : Source}
    {act : ActId} {scope : List (String × String)} {fuel : Nat} {up : TargetUpdate}
    {mk : SourcePt → List Passed → SourcePt} {resume : Option SourcePt}
    {u store : Store} {acc events : List RowEvent} {fn : HostFn} {args : List Owned} {waits : Bool}
    {d : Place} {writes : List Place} {next : SourcePt}
    (ran : execRow r (targetUpdateRow mk prm source act scope fuel up resume) u acc =
      .ok store events (.host fn args waits d writes next)) :
    resume = some next ∧ waits = up.target.waits ∧ (∃ names, up.target.kind = .host fn names false) ∧
    ∃ old mid first more tail bindings,
      Walks r u (updateHead prm source act scope fuel up) (.gives mid first (d, old)) ∧
      FormsProof.Passes r u (updateHead prm source act scope fuel up) (.gives mid first (d, old)) ∧
      passArgs up.target.params (old :: tail) = .ok bindings ∧ ownedInputs (old :: tail) = args ∧
      events = (acc ++ first) ++ more ∧
      Walks (Q := SourcePt) r mid (withAtoms prm source act scope fuel up.rest) (.gives store more tail) ∧
      FormsProof.Passes (P := SourcePt) r mid (withAtoms prm source act scope fuel up.rest) (.gives store more tail) := by
  let k := fun x : Place × Held => withAtoms prm source act scope fuel up.rest fun hs =>
    enterTarget mk up.target (x.2 :: hs) x.1 resume
  change execRow r (updateHead prm source act scope fuel up k) u acc = _ at ran
  obtain ⟨fin, head, prefix_⟩ := ends_update_head (r := r) prm source act scope fuel up u
  cases fin with
  | stops why =>
    rw [head k acc] at ran
    cases ran
  | gives mid first pair =>
    obtain ⟨q, old⟩ := pair
    rw [head k acc] at ran
    obtain ⟨eq, resumed, waiting, kind, tail, bindings, more, pass, owned, order, walk, rest⟩ :=
      inputs_after (lead := [old]) (t := up.target) (dest := q) (trees := up.rest)
        (mk := mk) (resume := resume) (prm := prm) (source := source) (act := act)
        (scope := scope) (fuel := fuel) ran
    subst d
    exact ⟨resumed, waiting, kind, old, mid, first, more, tail, bindings, head, prefix_,
      pass, owned, order, walk, rest⟩

/-- The execution supplies the full list through target_inputs or
target_update_inputs. Only its references must match the last event.
In particular the control's write list alone cannot witness this. -/
def CheckedOperands (target : CallTarget) (args : List Owned) (checked : List Held) : Prop :=
  ∃ hs bindings, passArgs target.params hs = .ok bindings ∧ ownedInputs hs = args ∧
    ∀ (i : Nat) u, hs[i]? = some u → u.targets.isSome = true → checked[i]? = some u

section Checked

variable {r : StrandReach} {prm : RowParams} {source : Source} {act : ActId}
  {scope : List (String × String)} {fuel : Nat} {mk : SourcePt → List Passed → SourcePt}
  {resume : Option SourcePt} {u store : Store} {acc events : List RowEvent}
  {fn : HostFn} {args : List Owned} {waits : Bool} {d : Place} {writes : List Place}
  {next : SourcePt} {checked : List Held}

theorem CheckedOperands.of_target {t : CallTarget} {trees : List Tree} {dest : Place}
    (ran : execRow r (targetRow mk prm source act scope fuel t trees dest resume) u acc =
      .ok store events (.host fn args waits d writes next))
    (refs : ∀ hs more, events = acc ++ more →
      Walks (Q := SourcePt) r u (withAtoms prm source act scope fuel trees) (.gives store more hs) →
      ∀ (i : Nat) h, hs[i]? = some h → h.targets.isSome = true → checked[i]? = some h) :
    CheckedOperands t args checked := by
  obtain ⟨_, _, _, _, hs, bindings, more, pass, owned, order, walk, _⟩ := target_inputs ran
  exact ⟨hs, bindings, pass, owned, refs hs more order walk⟩

theorem CheckedOperands.of_update {up : TargetUpdate}
    (ran : execRow r (targetUpdateRow mk prm source act scope fuel up resume) u acc =
      .ok store events (.host fn args waits d writes next))
    (refs : ∀ old mid first more tail, events = (acc ++ first) ++ more →
      Walks r u (updateHead prm source act scope fuel up) (.gives mid first (d, old)) →
      Walks (Q := SourcePt) r mid (withAtoms prm source act scope fuel up.rest) (.gives store more tail) →
      ∀ (i : Nat) h, (old :: tail)[i]? = some h → h.targets.isSome = true → checked[i]? = some h) :
    CheckedOperands up.target args checked := by
  obtain ⟨_, _, _, old, mid, first, more, tail, bindings, head, _, pass, owned, order, walk, _⟩ :=
    target_update_inputs ran
  exact ⟨old :: tail, bindings, pass, owned, refs old mid first more tail order head walk⟩

end Checked

/-- Read the operands in parameter order, before the split into owned
arguments and reference writes. -/
def operands {σ : StateSetting} (st : State σ) (info : CallInfo σ) (v : SValuation) : List Held :=
  info.contract.params.filterMap fun x =>
    (info.passed x).bind fun y => contentIn (evalAll σ v st) (st.canon y)

private theorem passed_entry {σ : StateSetting} {info : CallInfo σ} {st : State σ}
    (formed : info.argumentsFormed st = true) {x y : String}
    (mem : (x, y) ∈ info.values ++ info.refs) : info.passed x = some y := by
  simp only [CallInfo.argumentsFormed, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, keys⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := formed
  have unique : ((info.values ++ info.refs).map (·.1)).Nodup := by
    rw [List.map_append]
    exact of_decide_eq_true keys
  have found := StateProof.Bounds.lookup_mem_nodup _ unique mem
  rw [RootTypes.lookup_append] at found
  unfold CallInfo.passed
  cases h : info.values.lookup x <;> rw [h] at found <;> exact found

private theorem read_parts {σ : StateSetting} {info : CallInfo σ} {st : State σ} (v : SValuation)
    (formed : info.argumentsFormed st = true)
    (parts : List (String × List (Act σ) × String × Bool))
    (mem : ∀ p ∈ parts, (p.1, p.2.2.1) ∈ info.values ++ info.refs) :
    ((parts.map (·.1)).filterMap fun x =>
      (info.passed x).bind fun y => contentIn (evalAll σ v st) (st.canon y)) =
      parts.filterMap fun p => contentIn (evalAll σ v st) (st.canon p.2.2.1) := by
  induction parts with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons, List.filterMap_cons, List.filterMap_cons, passed_entry formed (mem p List.mem_cons_self),
      Option.bind_some, ih fun q hq => mem q (List.mem_cons_of_mem _ hq)]

/-- Splitting the evaluated arguments into values and references preserves
the order in which the caller supplies them to the host. -/
theorem call_operands {σ : StateSetting} {info : CallInfo σ} {st : State σ}
    {value : String → Tree → Option (List (Act σ) × String)} {dc : DeclaredCall σ}
    {nm : String → String} {result site : String} {acts : List (Act σ)}
    (made : callInfoBy value dc nm result site = some (acts, info))
    (formed : info.argumentsFormed st = true) (names : dc.args.map (·.1) = info.contract.params) :
    ∃ parts : List (String × List (Act σ) × String × Bool),
      (dc.args.mapM fun (n, a) => do
        let ty ← dc.decl.ctx.params.lookup n
        let (as, y) ← value (nm s!"argument {n}") a
        return (n, as, y, (σ.referent ty).isSome)) = some parts ∧
      parts.map (·.1) = dc.args.map (·.1) ∧ acts = parts.flatMap (·.2.1) ∧ ∀ v, operands st info v =
        parts.filterMap fun p => contentIn (evalAll σ v st) (st.canon p.2.2.1) := by
  unfold callInfoBy at made
  obtain ⟨parts, built, eq⟩ := Option.map_eq_some_iff.1 made
  have order : parts.map (·.1) = dc.args.map (·.1) := by
    clear eq
    generalize dc.args = args at built ⊢
    induction args generalizing parts with
    | nil => simp at built; subst parts; rfl
    | cons a tail ih =>
      rw [List.mapM_cons] at built
      obtain ⟨b, headBuilt, more⟩ := Option.bind_eq_some_iff.1 built
      obtain ⟨rest, tailBuilt, last⟩ := Option.bind_eq_some_iff.1 more
      obtain ⟨ty, _, val⟩ := Option.bind_eq_some_iff.1 headBuilt
      obtain ⟨⟨as, y⟩, _, first⟩ := Option.bind_eq_some_iff.1 val
      cases first
      cases last
      rw [List.map_cons, List.map_cons, ih rest tailBuilt]
  refine ⟨parts, built, order, ?_, ?_⟩
  · cases eq
    rfl
  · intro v
    unfold operands
    rw [← names, ← order]
    apply read_parts v formed
    intro p hp
    cases eq
    rcases p with ⟨n, as, y, b⟩
    cases b
    · exact List.mem_append_left _ (List.mem_filterMap.2 ⟨_, hp, rfl⟩)
    · exact List.mem_append_right _ (List.mem_filterMap.2 ⟨_, hp, rfl⟩)

theorem held_operands {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
    {params : List (RootEntry σ.toRelSetting)} (good : info.argumentsFormed st = true)
    (ret : ReturnArgs σ st info v params) : params.map (·.held) = operands st info v := by
  obtain ⟨names, each⟩ := EntryFrame.given good ret
  unfold operands
  rw [← names]
  clear names ret
  induction params with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨y, entry⟩ := each p List.mem_cons_self
    rw [List.map_cons, List.map_cons, List.filterMap_cons, entry.passed, Option.bind_some, entry.content]
    exact congrArg (List.cons p.held) (ih fun e he => each e (List.mem_cons_of_mem _ he))

theorem passed_modes : ∀ {ps : List (String × PassMode)} {hs : List Held} {bindings : List (String × Held)},
    passArgs ps hs = .ok bindings → hs.map (·.base.isSome) = ps.map (·.2 == .rangeRef) ∧
      hs.map (·.targets.isSome) = ps.map (·.2 != .owned)
  | [], [], _, _ => ⟨rfl, rfl⟩
  | [], _ :: _, _, pass => by cases pass
  | _ :: _, [], _, pass => by cases pass
  | (x, mode) :: ps, v :: hs, _, pass => by
    rw [passArgs] at pass
    cases tail : passArgs ps hs with
    | error why => rw [tail] at pass; cases pass
    | ok rest =>
      rw [tail] at pass
      obtain ⟨ranges, refs⟩ := passed_modes tail
      simp only [List.map_cons, ranges, refs]
      cases mode <;> cases v <;> first | exact ⟨rfl, rfl⟩ | cases pass

variable {R : Reader} {src : SourceProgram} {t : CallTarget} {sig : EntrySig (R.setting src)}
  {ty : (R.setting src).Ty} {written : List (R.setting src).Ty} {d : DeclaredFn (R.setting src)}

/-- A successful host call supplies exactly one atom per formal. Thus
the zip used by declaredCall? retains all the names in contract order. -/
theorem target_names (agree : DeclarationAgrees R src t sig ty written d)
    {r : StrandReach} {prm : RowParams} {source : Source} {act : ActId}
    {scope : List (String × String)} {fuel : Nat} {u store : Store} {events : List RowEvent}
    {trees : List Tree} {hs : List Held} {bindings : List (String × Held)}
    {info : CallInfo (R.setting src)} {st : State (R.setting src)}
    (walk : Walks (Q := SourcePt) r u (withAtoms prm source act scope fuel trees) (.gives store events hs))
    (pass : passArgs t.params hs = .ok bindings)
    (formed : info.argumentsFormed st = true) (ctx : info.ctx = d.ctx) :
    ((t.params.map (·.1)).zip trees).map Prod.fst = info.contract.params := by
  have size := congrArg List.length (passed_modes pass).1
  simp only [List.length_map, argument_count walk] at size
  rw [List.map_fst_zip (by rw [List.length_map]; exact Nat.le_of_eq size.symm)]
  simp only [CallInfo.argumentsFormed, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, named⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := formed
  rw [← beq_iff_eq.1 named, ctx, agree.types, List.map_map]
  exact agree.params.1.symm

private theorem read_zipped {α : Type} {g : String × Tree → Option α} {read : α → Option Held}
    {names : List String} {trees : List Tree} {parts : List α} {hs : List Held}
    (count : names.length = trees.length) (size : hs.length = trees.length)
    (built : (names.zip trees).mapM g = some parts) (full : parts.length = hs.length)
    (modes : (parts.filterMap read).map (·.targets.isSome) = hs.map (·.targets.isSome))
    (each : ∀ (i : Nat) n a p h, names[i]? = some n → trees[i]? = some a → g (n, a) = some p →
      hs[i]? = some h → h.targets.isSome = true → read p = some h) :
    referenceInputs (parts.filterMap read) = referenceInputs hs := by
  induction trees generalizing names parts hs with
  | nil =>
    simp at size
    subst hs
    simp at built
    subst parts
    rfl
  | cons a trees ih =>
    cases names with
    | nil => simp at count
    | cons n names =>
      cases hs with
      | nil => simp at size
      | cons h hs =>
        rw [List.zip_cons_cons, List.mapM_cons] at built
        obtain ⟨p, found, more⟩ := Option.bind_eq_some_iff.1 built
        obtain ⟨ps, tail, last⟩ := Option.bind_eq_some_iff.1 more
        cases last
        have len : ps.length = hs.length := by simpa using full
        cases got : read p with
        | none =>
          have short := List.length_filterMap_le read ps
          have equal := congrArg List.length modes
          simp only [List.length_map, List.filterMap_cons, got, List.length_cons] at equal
          omega
        | some x =>
          simp only [List.filterMap_cons, got, List.map_cons, List.cons.injEq] at modes
          have rest := ih (names := names) (hs := hs) (by simpa using count)
            (by simpa using size) tail len modes.2 fun i => each (i + 1)
          unfold referenceInputs at rest ⊢
          rw [List.filterMap_cons, got]
          change (x :: ps.filterMap read).filter (·.targets.isSome) = (h :: hs).filter (·.targets.isSome)
          rw [List.filter_cons, List.filter_cons, rest, modes.1]
          by_cases ref : h.targets.isSome = true
          · have same := Option.some.inj (got.symm.trans (each 0 n a p h rfl rfl found rfl ref))
            rw [same]
          · rw [ite_eq_right ref, ite_eq_right ref]

/-- Only a reference needs to be read from its atom walk. Matching
parameter modes ensure the symbolic reads skip no position. -/
theorem target_operands (agree : DeclarationAgrees R src t sig ty written d)
    {r : StrandReach} {prm : RowParams} {source : Source} {act : ActId}
    {scope : List (String × String)} {fuel : Nat} {u store : Store} {events : List RowEvent}
    {trees : List Tree} {hs : List Held} {bindings : List (String × Held)}
    {info : CallInfo (R.setting src)} {st : State (R.setting src)} {v : SValuation}
    {dc : DeclaredCall (R.setting src)} {nm : String → String} {result site : String}
    {value : String → Tree → Option (List (Act (R.setting src)) × String)}
    {acts : List (Act (R.setting src))}
    (walk : Walks (Q := SourcePt) r u (withAtoms prm source act scope fuel trees) (.gives store events hs))
    (pass : passArgs t.params hs = .ok bindings)
    (formed : info.argumentsFormed st = true) (ctx : info.ctx = d.ctx)
    (args : dc.args = (t.params.map (·.1)).zip trees)
    (made : callInfoBy value dc nm result site = some (acts, info))
    (modes : (operands st info v).map (·.targets.isSome) = hs.map (·.targets.isSome))
    (each : ∀ (i : Nat) n a h as y, (t.params.map (·.1))[i]? = some n → trees[i]? = some a →
      value (nm s!"argument {n}") a = some (as, y) →
      h.targets.isSome = true → ∀ start finish pre here post, events = pre ++ here ++ post →
      Walks (Q := SourcePt) r u (withAtoms prm source act scope fuel (trees.take i))
        (.gives start pre (hs.take i)) →
      Walks (Q := SourcePt) r start (withAtom prm source act scope fuel a) (.gives finish here h) →
      Walks (Q := SourcePt) r finish (withAtoms prm source act scope fuel (trees.drop (i + 1)))
        (.gives store post (hs.drop (i + 1))) →
      contentIn (evalAll (R.setting src) v st) (st.canon y) = some h) :
    referenceInputs (operands st info v) = referenceInputs hs := by
  obtain ⟨parts, built, order, _, read⟩ := call_operands made formed
    (by rw [args]; exact target_names agree walk pass formed ctx)
  rw [args] at built
  rw [read v] at modes ⊢
  rw [args] at order
  have size := congrArg List.length (passed_modes pass).1
  simp only [List.length_map, argument_count walk] at size
  have full := congrArg List.length order
  rw [List.map_fst_zip (by rw [List.length_map]; exact Nat.le_of_eq size.symm), List.length_map, List.length_map] at full
  refine read_zipped (by rw [List.length_map]; exact size.symm) (argument_count walk) built
    (full.trans (size.symm.trans (argument_count walk).symm)) modes ?_
  intro i n a p h name tree found held ref
  obtain ⟨_, _, val⟩ := Option.bind_eq_some_iff.1 found
  obtain ⟨⟨as, y⟩, evaluated, eq⟩ := Option.bind_eq_some_iff.1 val
  cases eq
  obtain ⟨start, finish, pre, here, post, order, before, one, after⟩ := argument_at walk tree held
  exact each i n a h as y name tree evaluated ref start finish pre here post order before one after

private theorem no_reference_inputs {hs : List Held}
    (flags : hs.map (·.targets.isSome) = t.params.map (·.2 != .owned))
    (plain : ¬ ∃ p ∈ t.params, p.2 ≠ .owned) : referenceInputs hs = [] := by
  apply List.filter_eq_nil_iff.2
  intro h mem ref
  have present : true ∈ hs.map (·.targets.isSome) := List.mem_map.2 ⟨h, mem, ref⟩
  rw [flags] at present
  obtain ⟨p, hp, mode⟩ := List.mem_map.1 present
  exact plain ⟨p, hp, by simpa using mode⟩

/-- A host taking only owned values needs no reconstruction of its
arguments from the individual atom walks. Both lists of references
are empty by the declaration and the successful parameter check. -/
theorem operands_of_references (agree : DeclarationAgrees R src t sig ty written d)
    (formed : sig.formed = true) {info : CallInfo (R.setting src)} {st : State (R.setting src)} {v : SValuation}
    {params : List (RootEntry (R.setting src).toRelSetting)} {bindings : List (String × Held)}
    {hs : List Held} {args : List Owned} (pass : passArgs t.params hs = .ok bindings)
    (ctx : info.ctx = d.ctx) (good : info.argumentsFormed st = true)
    (ret : ReturnArgs (R.setting src) st info v params) (owned : HostValuesAgree params args)
    (control : ownedInputs hs = args)
    (refs : (∃ p ∈ t.params, p.2 ≠ .owned) →
      (operands st info v).map (·.targets.isSome) = hs.map (·.targets.isSome) →
      referenceInputs (operands st info v) = referenceInputs hs) :
    params.map (·.held) = hs := by
  have listed := parameter_modes formed (by rw [ctx]; exact agree.types) good ret
  have flags := congrArg (List.map fun p : String × (R.setting src).Ty × Bool => p.2.2) listed
  have modes : (params.map (·.held)).map (·.targets.isSome) = t.params.map (·.2 != .owned) := by
    rw [List.map_map] at flags ⊢
    exact flags.trans agree.modes
  apply reassemble
  · exact modes.trans (passed_modes pass).2.symm
  · unfold ownedInputs
    rw [List.filterMap_map]
    exact owned.trans control.symm
  · by_cases someRef : ∃ p ∈ t.params, p.2 ≠ .owned
    · rw [held_operands good ret]
      apply refs someRef
      rw [← held_operands good ret]
      exact modes.trans (passed_modes pass).2.symm
    · rw [no_reference_inputs modes someRef, no_reference_inputs (passed_modes pass).2 someRef]

theorem passed_ranges (agree : DeclarationAgrees R src t sig ty written d)
    {params : List (RootEntry (R.setting src).toRelSetting)} {bindings : List (String × Held)}
    (names : params.map (fun e => (e.name, e.ty)) = d.ctx.params)
    (pass : passArgs t.params (params.map (·.held)) = .ok bindings) :
    ∀ e ∈ params, e.held.base.isSome = (sig.ranges.lookup e.name).isSome := by
  have keys : params.map (·.name) = t.params.map (·.1) := by
    have both := congrArg (List.map Prod.fst) (names.trans agree.types)
    rw [List.map_map, List.map_map] at both
    exact both.trans agree.params.1
  intro e mem
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.1 mem
  have named := congrArg (fun l : List String => l[i]?) keys.symm
  have modes := congrArg (fun l : List Bool => l[i]?) (passed_modes pass).1
  simp only [List.getElem?_map, at_, Option.map_some] at named modes
  obtain ⟨p, there, eq⟩ := Option.map_eq_some_iff.1 named
  rw [there] at modes
  rw [← eq, agree.ranges p (List.mem_of_getElem? there)]
  exact Option.some.inj modes

private theorem owned_parameters {params : List (RootEntry (R.setting src).toRelSetting)}
    {bindings : List (String × Held)}
    (pass : passArgs t.params (params.map (·.held)) = .ok bindings)
    (refs : ¬ ∃ p ∈ t.params, p.2 ≠ .owned) : ∀ e ∈ params, ∃ w, e.held = .owned w := by
  have empty := no_reference_inputs (t := t) (passed_modes pass).2 refs
  unfold referenceInputs at empty
  have owned : ∀ e ∈ params, ∃ w, e.held = .owned w := by
    intro e he
    have off := List.filter_eq_nil_iff.1 empty e.held (List.mem_map_of_mem he)
    cases eq : e.held with
    | owned w => exact ⟨w, rfl⟩
    | ref => rw [eq] at off; exact (off rfl).elim
    | range => rw [eq] at off; exact (off rfl).elim
  exact owned

/-- Declared calls have no separate value accesses. Only a host with
reference parameters needs a comparison of observed places. -/
theorem host_compared {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {v : SValuation}
    {params : List (RootEntry (R.setting src).toRelSetting)} {bindings : List (String × Held)}
    (declared : CallEdges.Given (R.stateParams src) before info)
    (formed : info.argumentsFormed st = true) (ret : ReturnArgs (R.setting src) st info v params)
    (pass : passArgs t.params (params.map (·.held)) = .ok bindings) (store : Store)
    (checked : (∃ p ∈ t.params, p.2 ≠ .owned) →
      comparedApart (R.setting src) info.sig store params [] = true) (u : SValuation) :
    callCompared (R.setting src) st info u store params = true := by
  have accesses := InPlaceCalls.accesses_none (R := R) (src := src) declared
  by_cases refs : ∃ p ∈ t.params, p.2 ≠ .owned
  · unfold callCompared
    rw [accesses, List.mapM_nil]
    exact checked refs
  have owned := owned_parameters (R := R) (src := src) (t := t) (params := params) pass refs
  apply InPlaceCalls.compared_none accesses
  intro p hp
  rw [← ret.1] at hp
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
  exact (InPlaceCalls.value_passed formed ret owned he).1

/-- Use one covered valuation to recover the parameter entries. Every
other valuation gives those same entries up to the unused root names. -/
theorem host_inputs {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart}
    {received : start.Formed} (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {s : StrandId} {g : Frame SourcePt} {store : Store} {events : List RowEvent}
    {fn : HostFn} {args : List Owned} {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs values : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g q before info after st inputs a1 values)
    (given : ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events
      (.host fn args waits dest writes next) a1 values)
    (five : (SPt.of g.point).phase ≠ 5)
    (agree : DeclarationAgrees R src t sig ty written d) (formed : sig.formed = true)
    {r : StrandReach} {act : ActId} {scope : List (String × String)} {fuel : Nat}
    {trees : List Tree} {mk : SourcePt → List Passed → SourcePt} {u : Store} {acc : List RowEvent}
    {saved : Place} {resume : Option SourcePt} {nm : String → String} {result site : String}
    {value : String → Tree → Option (List (Act (R.setting src)) × String)}
    (ran : execRow r (targetRow mk (R.params src) (R.source src) act scope fuel t trees saved resume) u acc =
      .ok store events (.host fn args waits dest writes next))
    (built : callInfoBy value
      { callee := t.name, decl := d, args := (t.params.map (·.1)).zip trees, way := .target t }
      nm result site = some (before, info))
    (reads : (∃ p ∈ t.params, p.2 ≠ .owned) → ∀ v, values v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      ∀ (i : Nat) n a (x : Held) as y, (t.params.map (·.1))[i]? = some n → trees[i]? = some a →
      value (nm s!"argument {n}") a = some (as, y) → x.targets.isSome = true →
      ∀ start finish pre here post left right, events = acc ++ (pre ++ here ++ post) →
      Walks (Q := SourcePt) r u (withAtoms (R.params src) (R.source src) act scope fuel (trees.take i))
        (.gives start pre left) →
      Walks (Q := SourcePt) r start (withAtom (R.params src) (R.source src) act scope fuel a)
        (.gives finish here x) →
      Walks (Q := SourcePt) r finish (withAtoms (R.params src) (R.source src) act scope fuel (trees.drop (i + 1)))
        (.gives store post right) →
      contentIn (evalAll (R.setting src) v (st.applyAll before)) ((st.applyAll before).canon y) = some x) :
    dest = saved ∧ resume = some next ∧ waits = t.waits ∧ fn = t.name ∧
    (∃ names, t.kind = .host fn names false) ∧
    info.callee = t.name ∧ info.contract = d.contract ∧ info.ctx = d.ctx ∧ info.resultTy = ty ∧
    StoresFold a1 ∧ StoreTyped (R.setting src) (st.applyAll before) a1 ∧
    ∃ params targets, HostPassed (R.setting src) sig args writes params targets ∧
      (∃ more, events = acc ++ more ∧ Walks (Q := SourcePt) r u
        (withAtoms (R.params src) (R.source src) act scope fuel trees) (.gives store more (params.map (·.held)))) ∧
      writes = ((R.setting src).rowWrites info.callee).flatMap (fun w => selectedBy params w.1) ∧
      ((¬ ∃ p ∈ t.params, p.2 ≠ .owned) → info.refs = [] ∧ ∀ e ∈ params, ∃ w, e.held = .owned w) ∧
      (((∃ p ∈ t.params, p.2 ≠ .owned) → comparedApart (R.setting src) info.sig a1.store params [] = true) →
        ∀ u, callCompared (R.setting src) (st.applyAll before) info u a1.store params = true) ∧
      ∀ v, values v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
        ReturnArgs (R.setting src) (st.applyAll before) info v params := by
  obtain ⟨declared, owed⟩ := InPlaceCalls.continuation_given h.accepts h.reads at_.into five
  have transfer := EntryRows.owed_transfer h.reads owed at_.state
  obtain ⟨wf, folds, v, hv, cov⟩ := transfer_covers covered R src h.accepts h.reads h.laws h.sound
    (post := []) (by rw [List.append_nil]; exact transfer) at_.state (traced_run at_.traced) at_.taken
  have each := given.2.2.2.2.2
  obtain ⟨params, ret, callee, owned, places⟩ := each v hv cov
  obtain ⟨destination, resumed, waits_, kind, hs, bindings, more, pass, control, order, walk, _⟩ := target_inputs ran
  have shape : info.callee = t.name ∧ info.contract = d.contract ∧ info.ctx = d.ctx ∧
      info.resultTy = d.resultTy := by
    unfold callInfoBy at built
    obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 built
    cases eq
    exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨same, contract, ctx, type⟩ := shape
  have good := EntryRows.owed_formed h.accepts owed at_.state
  have actual : ∀ v, values v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      (∃ p ∈ t.params, p.2 ≠ .owned) →
      (operands (st.applyAll before) info v).map (·.targets.isSome) = hs.map (·.targets.isSome) →
      referenceInputs (operands (st.applyAll before) info v) = referenceInputs hs := by
    intro val valid cover refs modes
    refine target_operands agree walk pass good ctx ?_ built modes ?_
    · rfl
    · intro i n a x as y name tree evaluated ref start finish pre here post split_ left one right
      exact reads refs val valid cover i n a x as y name tree evaluated ref start finish pre here post _ _
        (order.trans (congrArg (fun es => acc ++ es) split_)) left one right
  have held := operands_of_references agree formed pass ctx good ret owned control (actual v hv cov)
  have passedArgs : passArgs t.params (params.map (·.held)) = .ok bindings := by rw [held]; exact pass
  have ranges := passed_ranges agree (ret.1.trans (by rw [ctx])) passedArgs
  obtain ⟨targets, passed⟩ := host_passed agree formed same ctx good
    ret ranges owned places.1
  refine ⟨destination, resumed, waits_, callee.trans same, kind, same, contract, ctx, type.trans agree.result.1,
    folds, InPlaceCalls.covered_typed h.laws wf (InPlaceCalls.arguments_rooted good) cov,
    params, targets, passed, ⟨more, order, by rw [held]; exact walk⟩, places.1, ?_,
    host_compared (R := R) (src := src) (t := t) declared good ret passedArgs a1.store, ?_⟩
  · intro none_
    have owned_ := owned_parameters (R := R) (src := src) (t := t) (params := params) passedArgs none_
    exact ⟨InPlaceCalls.refs_none good ret owned_, owned_⟩
  intro u hu cover
  obtain ⟨other, args_, _, owned_, _⟩ := each u hu cover
  have otherHeld := operands_of_references agree formed pass ctx good args_ owned_ control (actual u hu cover)
  exact InPlaceCalls.args_alike args_ ret.1 (held.trans otherHeld.symm)

end Kernel.DescribeProof.HostCalls

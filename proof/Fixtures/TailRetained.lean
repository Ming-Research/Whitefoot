import Fixtures.EntryStartTesting
import Fixtures.EventReads
import Whitefoot.PremiseFormsProof
import Whitefoot.SafetyProof.EntryRetained

/-!
# An entry's handle across a self-tail call

`main` lends a number it may write, and its caller keeps the handle of a
frozen object in another binding. `f` writes the number, then calls itself in
its last statement while it owns a box. The step at that call starts the next
activation and leaves the release of the box and the end of the old activation
owed [FN-10, STOR-3], and some execution is at such a machine
(`owes_after_transfer`).

Every event up to each machine writes the caller's storage under `main`'s
`writes` entry alone (`writes_bounded`), and the handle keeps its object alive
there (`handle_kept`). Neither takes a condition on races, on the order of the
handles' ends or on how the object is shared.
-/

namespace OwnFixture.TailRetained

open Kernel OwnFixture
open OwnFixture.EntryArguments (passes lent formed_of_check)
open OwnFixture.EntryStartTesting (frozenCells)

/-! ## The program and its start -/

/-- `main(r: &u64)` passes `r` to `f`. -/
def main : Body T :=
  { params := [("r", "u64", .ref)], row := [rowWrites "r"],
    nodes := [
      nd [.call 1 [.own (lit (bool true)), .ref (via "r")] [via "r"] [] false] [1],
      nd [.scopeExit [["r"]]] [2],
      nd [retStatus 0] []] }

/-- `f(more: bool, r: &u64)` binds a box, writes `r` and calls itself once. -/
def callee : Body T :=
  { params := [("more", "bool", .own), ("r", "u64", .ref)],
    locals := [("kept", "Box<u64>", .own)], row := [rowWrites "r"],
    nodes := [
      nd [.branch (B "more")] [1, 4],
      nd [.init "kept" (.leaf (lit (boxed (u 2))))] [2],
      nd [.assign (via "r") (.leaf (lit (u 7))), .scopeExit []] [3],
      nd [.call 1 [.own (lit (bool false)), .ref (via "r")] [via "r"] [] true,
        .scopeExit [["kept"], ["more", "r"]]] [],
      nd [.scopeExit [["more", "r"]]] [5],
      nd [retUnit] []] }

def lowered : Lowered :=
  { prog := [main, callee],
    ins := [(0, lit% (analyzeBody cells (fun _ _ => false) main).pass.ins),
      (1, lit% (analyzeBody cells (fun _ _ => false) callee).pass.ins)] }

/-- The caller lends `n` and keeps the one handle of the frozen object. -/
def start : EntryStart :=
  { args := passes "r" (lent "n"), caller := [("n", u 1), ("h", .handle ([], 0))],
    objects := [⟨.frozen, 1, u 5, releaseWalk frozenCells "u64"⟩] }

theorem start_formed : start.Formed := formed_of_check (by decide +kernel)

def code : Started Lowered := ⟨lowered, start, start_formed⟩

/-- The types of the caller's bindings and of the object. -/
def types : NodeMap Pt T where
  node := some
  caller x := if x == "n" then some "u64" else if x == "h" then some "Shared" else none
  object i := if i == 0 then some "u64" else none

/-! ## The entry receives what its parameters ask -/

theorem param_of {x : String} {t : T} {mode : BindMode} (mem : (x, t, mode) ∈ [("r", ("u64" : T), BindMode.ref)]) :
    x = "r" ∧ t = "u64" ∧ mode = .ref := by
  simpa using mem

theorem arg_of {v : Held} (mem : ("r", v) ∈ start.args) : v = .ref (lent "n") := by
  have all : start.args.all (fun a => a.1 != "r" || decide (a.2 = .ref (lent "n"))) = true := by
    decide +kernel
  have here := List.all_eq_true.mp all _ mem
  simpa using here

theorem caller_of {x : String} {v : Owned} (mem : (x, v) ∈ [("n", u 1), ("h", .handle ([], 0))]) :
    (x = "n" ∧ v = u 1) ∨ (x = "h" ∧ v = .handle ([], 0)) := by
  simpa using mem

theorem started_of {l : List (ObjId × ObjKind × T)}
    (all : l.all (fun p => decide (p = (([], 0), .frozen, "u64"))) = true) {o : ObjId} {w : ObjKind × T}
    (mem : (o, w) ∈ l) : StartedWith (P := Pt) code types o w := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (of_decide_eq_true (List.all_eq_true.mp all _ mem))
  exact ⟨0, _, rfl, rfl, rfl, rfl⟩

theorem received : EntryRealized (P := Pt) code frozenCells lowered.prog types where
  frozen := by
    intro b body x t h z param arg sel inside
    obtain rfl := Option.some.inj body
    obtain ⟨rfl, rfl, _⟩ := param_of param
    obtain rfl := arg_of arg
    obtain rfl := Option.some.inj sel
    cases inside
  typed := by
    intro x t h
    have h : (if x == "n" then some "u64" else if x == "h" then some "Shared" else none) = some t := h
    split at h
    · rename_i eq
      obtain rfl := beq_iff_eq.mp eq
      exact ⟨_, List.mem_cons_self⟩
    · split at h
      · rename_i eq
        obtain rfl := beq_iff_eq.mp eq
        exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self⟩
      · cases h
  caller := by
    intro x v mem
    rcases caller_of mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨"u64", by decide +kernel, by decide +kernel⟩
    · exact ⟨"Shared", by decide +kernel, by decide +kernel⟩
  named := by
    intro x v mem
    rcases caller_of mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
  objects := by
    intro i x get
    have get : start.objects[i]? = some x := get
    match i, get with
    | 0, get =>
      cases get
      exact ⟨"u64", rfl, by decide +kernel, rfl⟩
    | i + 1, get => simp [start] at get
  heldByCaller := by
    intro x t v type mem o w held
    rcases caller_of mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have named : types.caller "n" = some "u64" := by decide +kernel
      obtain rfl : "u64" = t := Option.some.inj (named.symm.trans type)
      exact started_of (by decide +kernel) held
    · have named : types.caller "h" = some "Shared" := by decide +kernel
      obtain rfl : "Shared" = t := Option.some.inj (named.symm.trans type)
      exact started_of (by decide +kernel) held
  heldByObjects := by
    intro i t x type get o v held
    have get : start.objects[i]? = some x := get
    match i, type, get with
    | 0, type, get =>
      cases get
      obtain rfl : "u64" = t := Option.some.inj type
      exact started_of (by decide +kernel) held
    | i + 1, _, get => simp [start] at get
  heldByArgs := by
    intro o w held
    exact started_of (l := handlesPassed frozenCells lowered.prog 0 start.args) (by decide +kernel) held
  args := by
    intro b body
    obtain rfl := Option.some.inj body
    refine ⟨⟨by decide +kernel, by decide +kernel, ?_, ⟨?_, ?_, ?_, ?_⟩, by decide +kernel⟩, ?_, ?_, ?_⟩
    · intro x t param v arg
      obtain ⟨rfl, rfl, _⟩ := param_of param
      obtain rfl := arg_of arg
      exact ⟨_, rfl, by decide +kernel⟩
    · intro x t param
      exact absurd (param_of param).2.2 (by decide)
    · intro x t param v arg
      obtain ⟨rfl, rfl, _⟩ := param_of param
      obtain rfl := arg_of arg
      exact ⟨Or.inl ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, rfl⟩
    · intro x t param v arg
      obtain ⟨rfl, rfl, _⟩ := param_of param
      obtain rfl := arg_of arg
      decide +kernel
    · intro x t param _ q ks arg
      obtain ⟨rfl, rfl, _⟩ := param_of param
      obtain ⟨rfl, _⟩ := Held.ref.inj (arg_of arg)
      exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
    · rintro q ⟨x, _, e, get, key⟩
      have plain : start.args.all (fun a => decide (a.2.selectors = [])) = true := by decide +kernel
      rcases Machine.start_root?_some get with held | ⟨_, _, _, eq, _⟩
      · rcases held.binding rfl with ⟨_, arg⟩ | ⟨_, _, rfl, _⟩
        · rw [of_decide_eq_true (List.all_eq_true.mp plain _ arg)] at key
          cases key
        · cases key
      · cases eq
    all_goals
      intro q mem x eq
      have all : (writeEntryPlaces (startWith lowered start).store main start.act).all
          (fun q => decide (q = lent "n")) = true := by decide +kernel
      have here := of_decide_eq_true (List.all_eq_true.mp all q mem)
      rw [here] at eq
      cases eq

/-! ## Its rows realize it under every environment -/

/-- The fixtures' cells with a frozen handle type stay lawful [TYPE-12]. -/
theorem frozenCells_lawful : LawfulCells frozenCells := by
  have h := cells_lawful
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- The states the rows read are those the analysis gives over these cells. -/
theorem states_agree {fn : Nat} {b : Body T} (body : lowered.prog[fn]? = some b) :
    lowered.insOf fn b = (analyzeBody frozenCells (lowered.pr fn) b).pass.ins := by
  have all : lowered.prog.zipIdx.all (fun x =>
      decide (lowered.insOf x.2 x.1 = (analyzeBody frozenCells (lowered.pr x.2) x.1).pass.ins)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all (b, fn) (List.mk_mem_zipIdx_iff_getElem?.mpr body))

/-- The test at each machine: `realizedTest` of this code, that the object of
each stored handle lives, and that a frozen one holds a value of its type. -/
def nodeTest (m : Machine Pt) : Bool :=
  envFree code m && m.record && realizedAt code frozenCells lowered.prog lowered.pr types Sym.own lowered.insOf m &&
    statementObjectsLiveB m && storedHandlesLiveB m && HandleTypes.wordsThereB frozenCells lowered.prog types m &&
    Probe.InOrderRuns.handlesFit code frozenCells lowered.prog types m

theorem nodeTest_parts {m : Machine Pt} (h : nodeTest m = true) :
    (envFree code m = true ∧ m.record = true ∧
      realizedAt code frozenCells lowered.prog lowered.pr types Sym.own lowered.insOf m = true) ∧
    statementObjectsLiveB m = true ∧ storedHandlesLiveB m = true ∧
      HandleTypes.wordsThereB frozenCells lowered.prog types m = true ∧
      Probe.InOrderRuns.handlesFit code frozenCells lowered.prog types m = true := by
  simp only [nodeTest, Bool.and_eq_true] at h
  exact ⟨⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2⟩, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem walked :
    walk code ({} : Env).unordered nodeTest (Created.next code frozenCells lowered.prog types) typedEnd 40
      (Created.start code frozenCells lowered.prog types) (Machine.start code) = true := by
  decide +kernel

/-- No node shares a value, so no step creates an object. -/
theorem creations (env : Env) : CreationsWalkTheirType code env frozenCells lowered.prog types := by
  intro m s st f store evs k w v d n _ hx
  obtain ⟨b, node, x, src, t, hb, hn, he, _⟩ :=
    (own_execRow_finishes st.reach (lowering_walkAt lowered rfl f.point f.act) hx).1 k w v d n rfl
  have none_ : lowered.prog.all (fun b => b.nodes.all fun n =>
      match n.evs.getLast? with
      | some (.share _ _ _) => false
      | _ => true) = true := by decide +kernel
  have here := List.all_eq_true.mp (List.all_eq_true.mp none_ b (List.mem_of_getElem? hb)) node
    (List.mem_of_getElem? hn)
  simp [he] at here

private theorem static_ok : staticPremises frozenCells lowered.pr lowered.prog = true := by
  decide +kernel

private theorem no_rebound : noReboundHolders frozenCells lowered.pr lowered.prog = true := by
  decide +kernel

theorem realizes (env : Env) :
    RealizesProgram code env frozenCells lowered.pr lowered.prog types (fun _ _ => Sym.own) := by
  refine realizes_of_walk (node := nodeTest) (ins := lowered.insOf)
    static_ok rfl received creations frozenCells_lawful no_rebound
    (fun _ _ body => states_agree body) walked (fun _ test => (nodeTest_parts test).1) ?_ env
  -- The program asks for no separation, so no answer needs a ground.
  intro m _ _ _ _ _ _ fn j _ p q yes
  change false = true at yes
  cases yes

def run (env : Env) : Kernel.Realized (Started Lowered) Pt T :=
  ⟨code, env, frozenCells, lowered.pr, lowered.prog, types, fun _ _ => Sym.own⟩

theorem reached {env : Env} {m : Machine Pt} (reach : Reaches code env (Machine.start code) m) :
    (run env).run.Reached m :=
  SeqRun.reached_of_premises (R := (run env).run) (Realized.run_premises
    (Realized.memberFree_of_walk (R := run env) walked (fun _ test => (nodeTest_parts test).1.1)
      fun _ _ _ _ _ _ => rfl) <|
    (runPremises_of_walk realizes (fun _ _ body => states_agree body) walked (fun _ test => (nodeTest_parts test).1)
      (fun _ test => (nodeTest_parts test).2.1) typedEnd_ok typedEnd_raceFree (fun _ _ _ => rfl) (by decide +kernel)
      (fun _ _ test => Probe.InOrderRuns.fit_of_handles (nodeTest_parts test).2.2.2.2)
      (fun _ _ test path => HandleTypes.words_tested path (nodeTest_parts test).2.2.2.1) env m reach))

/-! ## The storage of the caller, and the handle it keeps -/

/-- Every event of an execution, those after the self-tail call included,
writes the caller's storage only at `n`. -/
theorem writes_bounded {env : Env} {m : Machine Pt} (reach : Reaches code env (Machine.start code) m) :
    ∀ e ∈ stepEvents (Machine.start code) m, FrozenBorrow.CallerWritesUnder (startWrites main start) e :=
  FrozenBorrow.run_writes (S := (run env).run) (reached reach) rfl (by intro none_; cases none_)

/-- The handle's place is under none of them. -/
theorem route : FrozenBorrow.EntryChain start (startWrites main start)
    [⟨⟨.binding ([], 0) "h", []⟩, ([], 0)⟩] ([], 0) := by
  refine .caller (v := .handle ([], 0)) (List.mem_cons_of_mem _ List.mem_cons_self) rfl ?_
  intro w mem
  have apart : (startWrites main start).all (fun w => !w.covers ⟨.binding ([], 0) "h", []⟩) = true := by
    decide +kernel
  have here := List.all_eq_true.mp apart w mem
  simpa using here

/-- So the handle is in place at every machine an execution passes before its
end, and keeps the frozen object alive for the entry. -/
theorem handle_kept {env : Env} {m : Machine Pt} (reach : Reaches code env (Machine.start code) m)
    (live : m.ended = none) : FrozenBorrow.Order.Keeps m [] ([], 0) := by
  have test := walk_live_node walked (fun _ test => (nodeTest_parts test).1.1) (reaches_unordered reach) live
  exact ⟨_, FrozenBorrow.EntryChain.retaining (c := code) route reach (writes_bounded reach)
    (storedHandlesLive_of_storedHandlesLiveB (nodeTest_parts test).2.2.1) fun _ _ => Iff.rfl⟩

/-- Whether a strand starts `f` again and still owes the end of the activation
the self-tail call replaced, after the caller's `n` was written. -/
def owes (m : Machine Pt) : Bool :=
  m.ended.isNone && m.store.root? (lent "n").root == some (.owned (u 7)) &&
    m.strands.any fun st => st.frames.any (fun f => f.point == (1, 0)) &&
      st.pending.any fun
        | .drop _ => true
        | _ => false

/-- An execution is at such a machine, and the handle is in place there. -/
theorem owes_after_transfer : ∃ m, Reaches code ({} : Env).unordered (Machine.start code) m ∧
    owes m = true ∧ FrozenBorrow.Order.Keeps m [] ([], 0) := by
  have found : anyWithin code ({} : Env).unordered owes 8 (Machine.start code) = true := by
    decide +kernel
  obtain ⟨m, reach, test⟩ := anyWithin_reaches found
  refine ⟨m, reach, test, handle_kept reach ?_⟩
  simp only [owes, Bool.and_eq_true] at test
  exact Option.isNone_iff_eq_none.mp test.1.1

/-- info: 'OwnFixture.TailRetained.owes_after_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms owes_after_transfer

end OwnFixture.TailRetained

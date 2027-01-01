module

public import Whitefoot.DescribeProof.Expressions.ResolutionWalk
public import Whitefoot.DescribeProof.Forms.BeginApart
public import Whitefoot.OwnProofs.ExitSeparate
public import Whitefoot.OwnProofs.RowSelection
public import Whitefoot.DescribeProof.Forms.AtomicPhases
public import Whitefoot.DescribeProof.Forms.Plain
public import Whitefoot.DescribeProof.Forms.Walks
public import Whitefoot.OwnProofs.StrandLocal

/-!
# The handle reads of a successful begin (#2225)

The header names one object or several. Its row reads the handles in
turn, then writes the bindings. Recover each handle's walk with the
instructions before it, and the writes after all of them.
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof

section Rows

variable {P : Type}

/-- No access of the row's operands writes. -/
def Unwritten : Row P → Prop
  | .read _ k => ∀ h, Unwritten (k h)
  | .consume _ k _ => ∀ h, Unwritten (k h)
  | .outside _ | .finish _ => True
  | .write .. | .claim .. => False

theorem unwritten_row : OperandRelation (fun (r : Row P) (_ : Row P) => Unwritten r) where
  outside := fun _ => trivial
  read := fun _ {_ _} h => h
  consume := fun _ {_ _} _ h => h

/-- A row whose operands do not write has written nothing on the way to any of
its instructions. -/
theorem prefix_unwritten {r : StrandReach} {start row : Row P} {s u : Store} {es : List RowEvent}
    (path : RowPrefix r start s row u es) (first : Unwritten start) :
    Unwritten row ∧ ∀ a ∈ RowEvent.accesses es, a.kind ≠ .write := by
  induction path with
  | entry => exact ⟨first, fun _ mem => by cases mem⟩
  | @step before v prior a added next last path move ih =>
    obtain ⟨here, old⟩ := ih
    have now : Unwritten next ∧ a.kind ≠ .write := by
      cases move with
      | read eq _ _ => exact ⟨here _, by rw [eq]; exact fun h => by cases h⟩
      | consume eq _ _ _ => exact ⟨here _, by rw [eq]; exact fun h => by cases h⟩
      | write => exact here.elim
      | claim => exact here.elim
    refine ⟨now.1, fun b mem => ?_⟩
    rw [RowEvent.accesses_append, move.one_access] at mem
    rcases List.mem_append.mp mem with mem | mem
    · exact old b mem
    · rw [List.mem_singleton.mp mem]
      exact now.2

/-- Every completed run of the row makes the access. -/
def Makes (a : Access) (row : Row P) : Prop :=
  ∀ (r : StrandReach) (s : Store) (acc : List RowEvent) (t : Store) (evs : List RowEvent) (ctl : Control P),
    r.redirect = [] → execRow r row s acc = .ok t evs ctl → a ∈ RowEvent.accesses evs

private theorem makes_row (a : Access) : OperandRelation (fun (r : Row P) (_ : Row P) => Makes a r) where
  outside := by
    intro why r s acc t evs ctl _ ran
    cases ran
  read := by
    intro p k l h r s acc t evs ctl plain ran
    simp only [execRow] at ran
    split at ran
    · exact h _ r _ _ _ _ _ plain ran
    · cases ran
  consume := by
    intro p k l mark h r s acc t evs ctl plain ran
    simp only [execRow] at ran
    split at ran
    · exact h _ r _ _ _ _ _ plain ran
    · cases ran

private theorem writeAll_makes {rest : Row P} {w : Place × Held} :
    ∀ {ws : List (Place × Held)}, w ∈ ws → Makes { kind := .write, place := w.1 } (writeAll ws rest)
  | [], mem => by cases mem
  | (p, v) :: ws, mem => by
    intro r s acc t evs ctl plain ran
    have same : p.redirectBy r.redirect = p := by rw [plain]; rfl
    simp only [writeAll, execRow, same] at ran
    split at ran
    · rcases List.mem_cons.mp mem with here | mem
      · obtain ⟨more, eq⟩ := own_execRow_extends r _ _ _ _ _ _ ran
        rw [here, eq, RowEvent.accesses_append, RowEvent.accesses_append]
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        unfold RowEvent.ofWrite
        split <;> simp [RowEvent.accesses]
      · exact writeAll_makes mem r _ _ _ _ _ plain ran
    · cases ran

variable {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)} {fuel : Nat}

private theorem handles_make {a : Access} : ∀ {ps : List Tree} {k : List ObjId → Row P},
    (∀ os : List ObjId, os.length = ps.length → Makes a (k os)) → Makes a (withHandles prm src act scope fuel ps k)
  | [], _, h => h [] rfl
  | p :: ps, k, h => by
    rw [withHandles]
    refine ((makes_row a).operands prm src act scope fuel).2.1 _ _ (fun _ => .outside "") fun q =>
      (makes_row a).read _ (l := fun _ => .outside "") fun held => ?_
    try dsimp only
    split
    · exact handles_make fun os len => h (_ :: os) (congrArg Nat.succ len)
    · exact (makes_row a).outside _

/-- Each handle of a completed row has a walk of its own, which the row
comes to from its start and which gives a place. -/
private theorem handles_ran {r : StrandReach} {ctl : Control P} {t : Store} {evs : List RowEvent} :
    ∀ {ps : List Tree} {k : List ObjId → Row P} {s : Store} {acc : List RowEvent},
      execRow r (withHandles prm src act scope fuel ps k) s acc = .ok t evs ctl → ∀ p ∈ ps,
      ∃ (next : KeyedPlace → Row P) (v : Store) (lead : List RowEvent) (u : Store) (es : List RowEvent)
        (place : KeyedPlace),
        RowPrefix r (withHandles prm src act scope fuel ps k) s (withPlace prm src act scope fuel p next) v lead ∧
        FormsProof.Passes (P := P) r v (withPlace prm src act scope fuel p) (.gives u es place) ∧
        (∀ a ∈ RowEvent.accesses (lead ++ es), a.kind ≠ .write) ∧ ∃ more, evs = acc ++ (lead ++ es) ++ more
  | [], _, _, _, _, p, mem => by cases mem
  | q :: ps, k, s, acc, ran, p, mem => by
    obtain ⟨fin, walk, passes⟩ := ends_place (P := P) (r := r) prm src act scope fuel q s
    rw [withHandles] at ran ⊢
    cases fin with
    | stops why =>
      simp only [Walks] at walk
      rw [walk] at ran
      cases ran
    | gives u es place =>
      have passes : ∀ k, RowPrefix r (withPlace prm src act scope fuel q k) s (k place) u es := passes
      have quiet : ∀ a ∈ RowEvent.accesses es, a.kind ≠ .write :=
        (prefix_unwritten (passes fun _ => .outside "")
          ((unwritten_row.operands prm src act scope fuel).2.1 _ _ (fun _ => .outside "") fun _ => trivial)).2
      simp only [Walks] at walk
      rw [walk] at ran
      simp only [execRow] at ran
      split at ran
      · rename_i held defined got
        split at ran
        · rename_i o
          rcases List.mem_cons.mp mem with rfl | tail
          · obtain ⟨more, eq⟩ := own_execRow_extends r _ _ _ _ _ _ ran
            refine ⟨_, s, [], u, es, place, .entry, passes, ?_,
              [.access { kind := .read, place := place.place.redirectBy r.redirect } none] ++ more, ?_⟩
            · rw [List.nil_append]
              exact quiet
            · rw [eq, List.nil_append, List.append_assoc (acc ++ es)]
          · obtain ⟨next, v, lead, u', es', place', path, passes', apart, more, eq⟩ := handles_ran ran p tail
            refine ⟨next, v, _, u', es', place',
              prefix_after (prefix_after (passes _) (prefix_one (.read rfl defined got))) path, passes', ?_, more, ?_⟩
            · intro a mem
              simp only [RowEvent.accesses_append, List.mem_append] at mem
              rcases mem with ((mem | mem) | mem) | mem
              · exact quiet a mem
              · have mem : a ∈ [({ kind := .read, place := place.place.redirectBy r.redirect } : Access)] := mem
                rw [List.mem_singleton.mp mem]
                exact fun h => by cases h
              · exact apart a (by rw [RowEvent.accesses_append]; exact List.mem_append_left _ mem)
              · exact apart a (by rw [RowEvent.accesses_append]; exact List.mem_append_right _ mem)
            · rw [eq]
              simp only [List.append_assoc]
        · cases ran
      · cases ran

end Rows

/-- What the row of a begin did for each handle its header names, and
that it wrote each of the header's bindings. -/
theorem found_target {prm : RowParams} {src : Source} {fn : SourceFn} {pt : SourcePt}
    {act : ActId} {s0 : Tree} {r : StrandReach} {s t : Store}
    {evs : List RowEvent} {o : ObjId} {hd : Atomic} {next : SourcePt}
    (plain : r.redirect = []) (caller : pt.caller = none) (fn_ : src.fn? pt.fn = some fn)
    (stands : stmtAt fn.body pt.pos = some s0) (first : pt.phase = 0) (kind : s0.stmt.prod = "atomic_stmt")
    (ran : execRow r (sourceRowOf prm src posInfo pt act) s [] = .ok t evs (.atomicBegin o hd next)) :
    (∀ z ∈ atomicTargets s0.stmt,
      { kind := .write, place := Place.binding act (binderName z.1 (pt.pos ++ [0])) } ∈ RowEvent.accesses evs) ∧
    ∀ z ∈ atomicTargets s0.stmt, ∃ k v lead u es place,
      RowPrefix r (sourceRowOf prm src posInfo pt act) s
        (withPlace prm src act (scopeAt fn pt.pos) (s0.stmt.tokens.length * 4 + 8) z.2 k) v lead ∧
      FormsProof.Passes (P := SourcePt) r v
        (withPlace prm src act (scopeAt fn pt.pos) (s0.stmt.tokens.length * 4 + 8) z.2) (.gives u es place) ∧
      ∀ a ∈ RowEvent.accesses (lead ++ es), a ∈ RowEvent.accesses evs ∧ a.kind ≠ .write := by
  have shape : ∃ k : List ObjId → Row SourcePt, sourceRowOf prm src posInfo pt act =
        withHandles prm src act (scopeAt fn pt.pos) (s0.stmt.tokens.length * 4 + 8)
          ((atomicTargets s0.stmt).map (·.2)) k ∧
      ∀ os : List ObjId, os.length = ((atomicTargets s0.stmt).map (·.2)).length → ∀ z ∈ atomicTargets s0.stmt,
        Makes { kind := .write, place := Place.binding act (binderName z.1 (pt.pos ++ [0])) } (k os) := by
    obtain ⟨pi, info, stmt, scope, fuels, _⟩ := position_info stands
    have stage : listStage? prm src pt.fn s0.stmt pt.phase = none := by simp [listStage?, kind]
    simp only [sourceRowOf, sourceRowWith, caller, fn_, info, stmt, scope, stage, Opening.whole_atomic kind] at ran ⊢
    simp only [stmtRow, first, Formed.early0, stmt, kind, scope, fuels, ↓reduceIte] at ran ⊢
    cases choice : atomicChoice prm src pt (atomicTargets s0.stmt).length with
    | error why =>
      rw [choice] at ran
      cases ran
    | ok chosen =>
      obtain ⟨i, readOnly⟩ := chosen
      rw [choice] at ran
      cases entered : enterWith fn.body pt.pos 0 with
      | none =>
        rw [entered] at ran
        cases ran
      | some entry =>
        refine ⟨_, rfl, ?_⟩
        intro os len z hz
        split
        · rw [List.length_map] at len
          obtain ⟨j, _, pair⟩ := zip_of_left len.symm hz
          exact writeAll_makes (w := (Place.binding act (binderName z.1 (pt.pos ++ [0])), .ref ⟨.state j, []⟩))
            (List.mem_map.mpr ⟨(z, j), pair, rfl⟩)
        · exact (makes_row _).outside _
  obtain ⟨k, row, makes⟩ := shape
  rw [row] at ran ⊢
  refine ⟨fun z hz => handles_make (fun os len => makes os len z hz) r _ _ _ _ _ plain ran, fun z hz => ?_⟩
  obtain ⟨next, v, lead, u, es, place, path, passes, apart, more, eq⟩ :=
    handles_ran ran z.2 (List.mem_map.mpr ⟨z, hz, rfl⟩)
  refine ⟨next, v, lead, u, es, place, path, passes, fun a mem => ⟨?_, apart a mem⟩⟩
  rw [eq, List.nil_append, RowEvent.accesses_append]
  exact List.mem_append_left _ mem

open StrandLocal

/-- Carry the matched prefix through the final writes and the subsequent
wait. Only the begin machine must have executed a row. The later store may
differ from the waiting machine's at the bindings just written and at the
reserved names, since the prefix reads none of them. -/
theorem resolution_done {D Ty : Type} [Code D SourcePt] [DecidableEq Ty]
    (d : RowDone D SourcePt Ty) (attempts : d.R.RowsAttemptTheirNode)
    (headers : d.R.HeadersMatchTheirStatements)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (states : readOnlyStatesKept d.R.tc d.R.pr d.R.prog = true)
    {n : String} {p : RPlace Ty} {guard : AtomicHead Ty} (only : d.node.evs = [.atomicBegin n p guard])
    {m : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {callers : List (Frame SourcePt)}
    {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : SourcePt}
    {now : Prop} {K : Machine SourcePt → Prop} (reach : d.R.ReachedOver now K m) (agreed : d.R.AgreedRun m)
    (live : m.ended = none) (hs : m.strand? s = some st)
    (hp : st.pending = []) (hm : st.mode = .atomic o hd seen next) (hf : st.frames = d.f :: callers)
    (localAct : d.f.readAct = d.f.act) (plain : d.st.reach.redirect = []) (unheld : d.st.reach.holding = [])
    (ordinary : ∀ a ∈ RowEvent.accesses d.events, a.place.root.isFrozen = false)
    {W : (KeyedPlace → Row SourcePt) → Row SourcePt} {k : KeyedPlace → Row SourcePt}
    {v u : Store} {lead es : List RowEvent} {place : KeyedPlace}
    (start : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store (W k) v lead)
    (passes : FormsProof.Passes d.st.reach v W (.gives u es place))
    (inside : ∀ a ∈ RowEvent.accesses (lead ++ es), a ∈ RowEvent.accesses d.events ∧ a.kind ≠ .write)
    {binders : List String}
    (written : ∀ a ∈ RowEvent.accesses d.events, a.kind = .write → ∃ b ∈ binders, a.place = Place.binding d.f.act b)
    (made : ∀ b ∈ binders, { kind := .write, place := Place.binding d.f.act b } ∈ RowEvent.accesses d.events)
    (since : SameOn (Readable d.R.order.home (d.R.order.home d.f.act.1) []) d.store m.store)
    (within : ReadsOpen (W fun _ => .outside "end of handle resolution")) (store : StorePlain d.m.store)
    {t : Store} (cut : ∀ q : Place, Readable d.R.order.home (d.R.order.home d.f.act.1) [] q.root →
      (∀ b ∈ binders, q.root ≠ .binding d.f.act b) → q.Open → ∀ v, t.get? q = some v → m.store.get? q = some v) :
    HandleReads m d.f.readAct t (W fun _ => .outside "end of handle resolution") := by
  have reads : ∀ a ∈ RowEvent.accesses (lead ++ es), a.kind = .read := fun a mem =>
    (begin_kinds d.toRowRun only (inside a mem).1).resolve_right (inside a mem).2
  have begun : ∀ b ∈ binders, b ∈ (Ev.atomicBegin n p guard).begun := by
    intro b hb
    obtain ⟨x, eq⟩ := SelectionKept.access_of d.toRowRun (made b hb)
    obtain ⟨⟨y, hy, dest, _⟩, _⟩ := RowShares.begin_write d.toRowContext.toInput only x
      (by rw [eq]; exact fun h => by cases h)
    rw [eq] at dest
    rw [show b = y from (Root.binding.inj (congrArg Place.root dest)).2]
    exact hy
  let Z := fun r => Readable d.R.order.home (d.R.order.home d.f.act.1) [] r ∧ ∀ b ∈ binders, r ≠ Root.binding d.f.act b
  have row := d.result
  rw [d.starts] at row
  have kept : SameOn Z d.m.store d.store := by
    refine (ExitSeparate.row_apart (Z := Z) row ?_).1
    intro a mem nonread
    obtain ⟨b, hb, dest⟩ := written a mem ((begin_kinds d.toRowRun only mem).resolve_left nonread)
    rw [dest]
    exact fun h => h.2 b hb rfl
  have later : SameOn Z d.store m.store :=
    ⟨fun r h => since.root r h.1, fun act y h => since.act act y h.1⟩
  let part := RowPart.ofPrefix d.reached attempts d.running d.point d.body d.toRowWhole.atNode d.state
    (prefix_after start (passes k))
  have near : ∀ a ∈ RowEvent.accesses (lead ++ es), Z a.place.root := fun a mem =>
    ⟨begin_readable d.toRowRun only (inside a mem).1 (reads a mem) unheld
        (ordinary a (inside a mem).1),
      fun b hb => begin_apart d named only (begun b hb) (inside a mem).1 (reads a mem)⟩
  -- the reads of the handles before this one leave the store as it was
  have entered : v = d.m.store := (resolution_prefix part headers named states only start fun a mem =>
    reads a (by rw [RowEvent.accesses_append]; exact List.mem_append_left _ mem)).1
  have opened := (prefix_open (passes fun _ => .outside "end of handle resolution") plain within
    (by rw [entered]; exact store) fun a mem =>
      reads a (by rw [RowEvent.accesses_append]; exact List.mem_append_right _ mem)).2.2
  refine resolution_walk part headers named states only reach agreed live hs hp hm hf rfl localAct localAct
    plain start passes reads fun a mem h got => ?_
  have here := near a (by rw [RowEvent.accesses_append]; exact List.mem_append_right _ mem)
  exact ((kept.trans later).get? a.place.path here).symm.trans (cut a.place here.1 here.2 (opened a mem) h got)

end Kernel.DescribeProof

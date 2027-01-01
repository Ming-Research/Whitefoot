module

public import Whitefoot.ReferenceTransfers

/-! # Which operation can supply a binding on this edge? -/

@[expose] public section


namespace Kernel.ReferenceSelection

def rebound (m n : M) (holder : Root) : Bool :=
  (stepEvents m n).any fun e => match e.kind with
    | .refBind root _ _ => root == holder
    | _ => false

def writtenOn (m n : M) (holder : Root) (h : Held) : Bool :=
  (stepEvents m n).any fun e => match e.kind with
    | .refBind root ts support => root == holder && h.targets == some ts && h.support == support
    | _ => false

/-- Recompute the whole formation from the executing node, including
the old whole path of the source of a projection. Only the new offsets
are read from this store by binds. The event rules out preparation,
cleanup and other steps merely facing the same source position. -/
def formation (c : SiteCode) (m n : M) (s : StepSource) (L : Ledger)
    (act : ActId) (r : String) (via : Option Root := none) : Option (RPlace String) := do
  let f ← rowFrame? m s
  guard (f.act == act && n.ended.isNone && (c.siteAt f.point).isNone &&
    rebound m n (.binding act r))
  let w ← flowOf c.base.params c.base.source f.point
  let node := w.nodeAt f.point
  let t ← (w.reads.stepAt w.names node).forms.lookup r
  guard (((t.base?.bind (through? w.reads.f node.1)).map fun name =>
    Root.binding (owner f name) name) == via)
  let b := w.binds node m.store f (L.now w.reads f.act) r
  let whole ← b.whole
  guard (whole.current.isNone && ((L.step c m s n).refs act r).any fun e =>
    e.target.formed == some node.1 && e.whole == some whole && e.values == b.values)
  capture L act whole

/-- The step enters an atomic block and `r` is one of the variables its
statement names. The ledger saves the opened objects on this step alone
(`Ledger.entered`), after the row that waited has bound the variables. -/
def entering (c : SiteCode) (m n : M) (s : StepSource) (act : ActId) (r : String) : Bool :=
  match s with
  | .strand id =>
    match m.strand? id, n.strand? id with
    | some before, some after =>
      match before.mode, after.mode, before.frames with
      | .atomic _ _ _ _, .run, f :: _ =>
        act == f.readAct && ((flowOf c.base.params c.base.source f.point).bind fun w =>
          stmtAt w.reads.f.body f.point.pos).any fun t =>
            (atomicBindings t.stmt f.point.pos).any fun b => b.2 == r
      | _, _, _ => false
    | _, _ => false
  | _ => false

/-- The pre-step holder can change only on a member birth, a delivery
or a new binding. For preservation even a change to the subscript's
variable cannot justify re-evaluating the original expression. A return
writes the binding by the stored places and the record by the recorded target.
`returnedEdge` proves both for the members that the checks admit. -/
inductive RowChange (c : SiteCode) (m n : M) (s : StepSource) (L : Ledger)
    (before : Request → Prop) : Request → Prop
  | kept (old : Request) (home : Homes) (prior : before old)
      (unbound : rebound m n old.holder = false)
      (read : n.store.root? old.holder = m.store.root? old.holder)
      (root : KeepsRoot m.store n.store old.home home old.path.root) :
      RowChange c m n s L before ⟨old.holder, home, old.path, old.bases⟩
  | argument (act : ActId) (r : String) (home : Homes)
      (fresh : act ∉ m.store.acts) (live : act ∈ n.store.acts)
      (call : firstAmong (n.members.drop m.members.length) act = false)
      (arg : Argument n.store ⟨.binding act r, home, ⟨.refParam r, []⟩, []⟩) :
      RowChange c m n s L before ⟨.binding act r, home, ⟨.refParam r, []⟩, []⟩
  | entered (act : ActId) (r : String) (home : Homes) (o : ObjId)
      (entry : entering c m n s act r = true)
      (opening : home.opened (referentName r) = some ⟨.state o, []⟩)
      (read : n.store.root? (.binding act r) = some (.ref ⟨.state o, []⟩)) :
      RowChange c m n s L before ⟨.binding act r, home, ⟨.state (referentName r), []⟩, []⟩
  | copied (old : Request) (act : ActId) (r : String) (home : Homes)
      (prior : before old) (fresh : act ∉ m.store.acts)
      (child : firstAmong (n.members.drop m.members.length) act = true)
      (source : (rowFrame? m s).any (fun f => old.holder == .binding (owner f r) r) = true)
      (read : n.store.root? (.binding act r) = m.store.root? old.holder)
      (root : KeepsRoot m.store n.store old.home home old.path.root) :
      RowChange c m n s L before ⟨.binding act r, home, old.path, old.bases⟩
  | returned (f : Frame SourcePt) (v : MemberAt) (r : String) (home dest : Homes)
      (p : RPlace String) (ds : List Place)
      (row : rowFrame? m s = some f) (role : f.point.caller = some (.member v))
      (phase : f.point.phase = memberReturnPhase) (due : (L.owed f.act).isSome = true)
      (writes : v.delivers f.act m.store r = true) (sent : L.sends v f.act r = true)
      (prior : before ⟨.binding f.act r, home, p, ds⟩)
      (back : ReturnRow c f.point v f.act m.store n.store r L p)
      (root : KeepsRoot m.store n.store home dest p.root) :
      RowChange c m n s L before ⟨.binding (v.owner f.act r) r, dest, p, ds⟩
  | form (act : ActId) (r base : String) (home : Homes)
      (ss : List (StepR String)) (h : Held) (ds : List Place)
      (formed : formation c m n s L act r = some ⟨.binding base, ss⟩)
      (baseOwner : (rowFrame? m s).any (fun f => owner f base == home.act base) = true)
      (event : writtenOn m n (.binding act r) h = true)
      (ops : Operands m.store (.ref (Place.binding (home.act base) base)) ss h ds)
      (written : n.store.root? (.binding act r) = some h) :
      RowChange c m n s L before ⟨.binding act r, home, ⟨.binding base, ss⟩, ds⟩
  | project (old : Request) (act : ActId) (r : String) (home : Homes)
      (ss : List (StepR String)) (h result : Held) (ds : List Place)
      (formed : formation c m n s L act r (some old.holder) = some (old.path.extend ss))
      (prior : before old) (read : m.store.root? old.holder = some h)
      (event : writtenOn m n (.binding act r) result = true)
      (ops : Operands m.store h ss result ds)
      (written : n.store.root? (.binding act r) = some result)
      (root : KeepsRoot m.store n.store old.home home old.path.root) :
      RowChange c m n s L before ⟨.binding act r, home, old.path.extend ss, old.bases ++ ds⟩

theorem RowChange.change {c : SiteCode} {m n : M} {s : StepSource} {L : Ledger}
    {before : Request → Prop} {d : Request} (row : RowChange c m n s L before d) :
    Change m.store n.store before d := by
  cases row with
  | kept old home prior _ read root => exact .transfer old _ home prior read root
  | argument _ _ _ _ _ _ arg => exact .argument arg
  | entered _ _ _ _ _ opening read => exact .opened _ _ _ _ opening read
  | copied old _ _ home prior _ _ _ read root => exact .transfer old _ home prior read root
  | returned _ _ _ _ _ _ _ _ _ _ _ writes sent prior back root => exact back.change writes sent prior root
  | form _ _ _ _ _ _ _ _ _ _ ops written => exact .form _ _ _ _ _ _ ops written
  | project old _ _ _ _ _ _ _ _ prior read _ ops written root =>
    exact .project old _ _ _ _ _ _ prior read ops written root

end Kernel.ReferenceSelection

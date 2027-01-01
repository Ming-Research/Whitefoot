module

public import Whitefoot.DescribeProof.Expressions.Arguments
public import Whitefoot.DescribeProof.ClauseReads.InPlace
public import Whitefoot.DescribeProof.Expressions.OwnNames
public import Whitefoot.DescribeProof.Expressions.OperandTrees
public import Whitefoot.DescribeProof.Forms.Simple
public import Whitefoot.DescribeProof.Transfers
public import Whitefoot.DescribeProof.Expressions.MovedTarget
public import Whitefoot.SourceRowsProof.Operands

/-!
# A row that evaluates a call's arguments first (part L8, #2154)

The row of a call or a start begins with its arguments, and what is after them
is a function of their values. Nothing is taken from the store before the first
argument, so the row and the arrival of its acts walk the same store. Either
each argument has a value, and the acts before the call are taken to an arrival
with the row's store (`arguments_done`), or an argument stops the row, for a
reason of an operation's only where an act of that argument is an undefined site
of the edge.

`Captured.passes` is of a row that ends right after its arguments, as that of a
call into a body or of a start does: the values it passes are what the names of
the call stand for.
-/

@[expose] public section


namespace Kernel.DescribeProof.Arguments

open StateProof

/-! ## The arguments are typed atoms -/

section Typed

open RootTypes

variable {σ : StateSetting} {source : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {fn : SourceFn} {q : SPos}

/-- Each argument that a call the reading types writes is an atom, and the
reading types it. -/
theorem call_typed (reads : StateReading source prm sp bound) (hf : fn ∈ source.fns) {pt : SourcePt} {tree : Tree}
    {rd : ActReads σ} {fuel : Nat} {written : Tree → Tree}
    (listed : (tree, rd, fuel, q, written) ∈ rowReads prm sp source fn pt) {e : Tree} {ck : List Tree}
    (kids : e.kids = [.node "call" ck]) (mem : (q, written e) ∈ typedExprs fn) :
    ∀ n ∈ (callArgs ck).map (·.2), n.prod = "atom" ∧ (q, written (atomExpr n)) ∈ typedExprs fn := by
  obtain ⟨m, atoms, back, _, _⟩ := reading_written reads hf listed
  rw [back] at mem
  have is : e.prod = "expr" := (written_prod atoms e).symm.trans (typed_prod _ mem)
  obtain ⟨ks, rfl⟩ := node_of is (by decide)
  have kids : ks = [.node "call" ck] := kids
  subst kids
  have node : m.written (.node "expr" [.node "call" ck]) = .node "expr" [.node "call" (ck.map m.written)] := by
    rw [written_node (by decide) (by decide), List.map_cons, List.map_nil, written_node (by decide) (by decide)]
  rw [node] at mem
  intro n hn
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hn
  obtain ⟨atom, typed⟩ := operands_typed reads hf mem (m.written x.2) (by
    show m.written x.2 ∈ (callArgs (ck.map m.written)).map (·.2)
    rw [args_back atoms, List.map_map]
    exact List.mem_map.2 ⟨x, hx, rfl⟩)
  refine ⟨(written_prod atoms x.2).symm.trans atom, ?_⟩
  rw [back, written_expr]
  exact typed

theorem call_origins {R : Reader} {src : SourceProgram} {f : Frame SourcePt} {rd : ActReads (R.setting src)}
    {written : Tree → Tree} {e : Tree} {ck : List Tree} (origin : RowOrigin R src f fn rd q written e)
    (kids : e.kids = [.node "call" ck]) : ∀ n ∈ (callArgs ck).map (·.2), RowOrigin R src f fn rd q written n :=
  fun n hn => origin_operands origin n (by rw [operandsOf, kids]; exact hn)

end Typed

/-! ## A place passed by reference existed when borrowed -/

section Presence

def Needed (r : StrandReach) (u : Store) (evs : List RowEvent) (c : Control SourcePt)
    (p : Place) (row : Row SourcePt) : Prop :=
  ∀ s acc, execRow r row s acc = .ok u evs c → s.borrowedThere p = true

private theorem needed_operands (r : StrandReach) (u : Store) (evs : List RowEvent) (c : Control SourcePt)
    (p : Place) : OperandRelation (P' := SourcePt) (fun row _ => Needed r u evs c p row) where
  outside := by intro _ _ _ ran; cases ran
  read := by
    intro q k l rest s acc ran
    simp only [execRow] at ran
    split at ran
    · exact rest _ _ _ ran
    · cases ran
  consume := by
    intro q k l mark rest s acc ran
    simp only [execRow] at ran
    split at ran
    · have later := rest _ _ _ ran
      exact (PlacesRemain.refl s).take (p := q.redirectBy r.redirect) (by assumption) p later
    · cases ran

/-- The rest of the arguments only read and consume. A target present when the
arguments are passed was thus present at the end of its own walk. -/
theorem arguments_present {σ : StateSetting} {act : ActId} {E : Prop} {K : Walking σ SourcePt act E}
    {r : StrandReach} {prm : RowParams} {source : Source} {names : List (String × String)} {fuel : Nat}
    {u : Store} {evs : List RowEvent} {c : Control SourcePt}
    (walks : ∀ {s W t events x}, K.Ends (α := Held) s W (.gives t events x) → Walks r s W (.gives t events x))
    (as : List (String × Tree)) {initial : Store} {acc : List RowEvent} {fin : List (String × Held) → Row SourcePt}
    (ran : execRow r (withArgs prm source act names fuel as fin) initial acc = .ok u evs c)
    (present : ∀ args t acc, execRow r (fin args) t acc = .ok u evs c →
        ∀ x p keys, (x, Held.ref p keys) ∈ args → t.borrowedThere p = true) :
    OperandsPresent K prm source names fuel (as.map (·.2)) initial := by
  induction as generalizing initial acc fin with
  | nil => trivial
  | cons a as ih =>
    have first : ∀ x t events, K.Ends initial (withAtom prm source act names fuel a.2) (.gives t events x) →
        execRow r (withArgs prm source act names fuel as fun args => fin ((a.1, x) :: args))
          t (acc ++ events) = .ok u evs c := by
      intro x t events took
      have eq := walks took (fun x => withArgs prm source act names fuel as fun args => fin ((a.1, x) :: args)) acc
      exact eq.symm.trans ran
    constructor
    · intro _ t events p keys took
      let k := fun hs : List Held => fin ((a.1, Held.ref p keys) :: (as.map (·.1)).zip hs)
      have needed : Needed r u evs c p (withAtoms prm source act names fuel (as.map (·.2)) k) :=
        (needed_operands r u evs c p).atoms prm source act names fuel (as.map (·.2)) k k
          (fun hs t' acc' h => present ((a.1, .ref p keys) :: (as.map (·.1)).zip hs)
            t' acc' h a.1 p keys List.mem_cons_self)
      exact needed t (acc ++ events) (first _ _ _ took)
    · intro t events x took
      exact ih (fin := fun args => fin ((a.1, x) :: args)) (first _ _ _ took) fun args t' acc' h y p keys mem =>
        present ((a.1, x) :: args) t' acc' h y p keys (List.mem_cons_of_mem _ mem)

end Presence

/-! ## The arguments of a row -/

section Row

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed} {w : Witness R}
  {permits : HostPermits} {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
  {prior : List (Machine SourcePt)} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree} {st0 : State (R.setting src)} {inputs : SValuation → Prop}
  {h : RunsAt w permits src env start received m} {tries : AttemptsMatch w src env start received}
  {ready : Ready m s f} {found : m.strand? s = some strand} {plain : strand.reach.redirect = []}
  {writes : WritesTake R src env start m prior}

/-- The names after argument evaluation stand for the values passed. An update
can read its first operand where the written argument moves it. -/
structure Captured (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) (st0 : State (R.setting src))
    (inputs : SValuation → Prop) (rd : ActReads (R.setting src)) (as : List (String × Tree))
    (ps : List (Part (R.setting src))) (b : ArrivalAt (R.setting src)) (out : SValuation → Prop)
    (args : List (String × Held)) : Prop where
  along : FormsProof.Along R src m prior s f st0 inputs (ps.flatMap (·.2.1)) b out
  entry : b.entry = (R.reading src m prior s f).entry
  took : b.took = (R.reading src m prior s f).took
  place : b.place = (R.reading src m prior s f).place
  stands : ∀ v, out v → CoversUnder (R.setting src) (st0.applyAll (ps.flatMap (·.2.1))) b v →
    ∃ hs, args = (as.map (·.1)).zip hs ∧ ∃ ns,
      OperandsStand rd (st0.applyAll (ps.flatMap (·.2.1))) v ns (ps.map (·.2.2.1)) hs

/-- What is after the arguments of a row, from the arrival `b` their acts are
taken to: the row has `b`'s store there, the records `own` and the values
`args`, and the names of the arguments stand for these. -/
structure Done (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) (strand : Strand SourcePt) (st0 : State (R.setting src))
    (inputs : SValuation → Prop) (rd : ActReads (R.setting src)) (fuel : Nat) (as : List (String × Tree))
    (ps : List (Part (R.setting src))) (b : ArrivalAt (R.setting src)) (out : SValuation → Prop)
    (own : List RowEvent) (args : List (String × Held)) : Prop where
  along : FormsProof.Along R src m prior s f st0 inputs (ps.flatMap (·.2.1)) b out
  walk : Walks (Q := SourcePt) strand.reach m.store
    (withArgs (R.params src) (R.source src) f.readAct rd.names fuel as) (.gives b.store own args)
  valid : ValidAs m s f.readAct own (st0.applyAll (ps.flatMap (·.2.1))) b
  entry : b.entry = (R.reading src m prior s f).entry
  took : b.took = (R.reading src m prior s f).took
  place : b.place = (R.reading src m prior s f).place
  stands : ∀ v, out v → CoversUnder (R.setting src) (st0.applyAll (ps.flatMap (·.2.1))) b v →
    ∃ hs, args = (as.map (·.1)).zip hs ∧
      OperandsStand rd (st0.applyAll (ps.flatMap (·.2.1))) v (as.map (·.2)) (ps.map (·.2.2.1)) hs

/-- A row that begins with a call's arguments does what is after them, or stops
at one: for a reason of an operation's only where the edge has an undefined
site there. -/
theorem arguments_done {K : Walking (R.setting src) SourcePt f.readAct True}
    (ordinary : (R.code src).preparationNames f.point = none)
    (is : K = rowWalking h tries ready found plain writes True)
    (given : OperandPremises env start received m prior s f K fn rd q written)
    (atoms : ∀ n, AtomsTo K fn rd q written n) {fuel fuel' : Nat} {as : List (String × Tree)}
    {ps : List (Part (R.setting src))} (made : PartsOf rd fuel' (as.map (·.2)) (ps.map fun p => (p.2.1, p.2.2.1)))
    (typed : ∀ n ∈ as.map (·.2), n.prod = "atom" ∧ (q, written (atomExpr n)) ∈ typedExprs fn)
    (origins : ∀ n ∈ as.map (·.2), RowOrigin R src f fn rd q written n)
    (along : FormsProof.Along R src m prior s f st0 inputs [] (R.reading src m prior s f) inputs)
    (edge : FormsProof.OnEdge R src f st0 (ps.flatMap (·.2.1))) {fin : List (String × Held) → Row SourcePt}
    (row : Code.rowAt (R.code src) f.point f.act =
      withArgs (R.params src) (R.source src) f.readAct rd.names fuel as fin)
    (present : OperandsPresent K (R.params src) (R.source src) rd.names fuel (as.map (·.2)) m.store)
    {Post : Store → List RowEvent → Control SourcePt → Prop}
    (rest : ∀ b out own args, Done R src m prior s f strand st0 inputs rd fuel as ps b out own args →
      FormsProof.Does strand.reach Post (R.SiteReached src) (fin args) b.store own) :
    FormsProof.Does strand.reach Post (R.SiteReached src) (Code.rowAt (R.code src) f.point f.act) m.store [] := by
  subst is
  have acts : (ps.map fun p => (p.2.1, p.2.2.1)).flatMap (·.1) = ps.flatMap (·.2.1) := by
    rw [List.flatMap_map]
  have rootless : Formed.Rootless (ps.flatMap (·.2.1)) := by
    rw [← acts]
    exact made.rootless
  have edge' := edge
  obtain ⟨after, transfer⟩ := edge
  have on : EdgeOf R src m prior s f (ps.flatMap (·.2.1) ++ []) st0 (R.reading src m prior s f) inputs :=
    ⟨⟨st0, _, [], after, inputs, by simpa using transfer, rfl, .point _ _ along.state along.stands, .nil _ _ _⟩,
      fun _ _ _ _ => .inl rfl⟩
  obtain ⟨tree, n, listed⟩ := given.reads
  have placed : NamesPlaced rd.names f.readAct st0 (R.reading src m prior s f) inputs := fun _ _ _ x r scope =>
    FormsProof.reading_place (on.on.named h.accepts h.reads h.laws given.fn_ listed scope).2
  have valid : ValidAs m s f.readAct [] st0 (R.reading src m prior s f) :=
    (FormsProof.Stood.start (R := R) (src := src) (m := m) (s := s) (f := f) (st0 := st0) (strand := strand)
      (prior := prior) h.validity).valid
  have stands : RowAt R src m s f strand True
      (withArgs (R.params src) (R.source src) f.readAct rd.names fuel as fin) [] st0 (R.reading src m prior s f) := by
    refine ⟨⟨m.store, ?_, FormsProof.keepsComplete_refl _, fun _ => rfl⟩, valid.validWith, ordinary⟩
    rw [row]
    exact .entry
  have walked := arguments_evaluated given atoms (fuel := fuel) (later := []) (k := fin) made typed origins on placed stands present
  rw [row]
  cases walked with
  | stops why walk undefined =>
    have walk : Walks strand.reach m.store
      (withArgs (R.params src) (R.source src) f.readAct rd.names fuel as) (.stops why) := walk
    refine FormsProof.does_walk walk (fun _ _ _ eq => by cases eq) fun why' eq owner => ?_
    exact (FormsProof.walked along rootless edge' (fun ne => absurd rfl ne) undefined).2 why' eq owner
  | gives own x y b out walk taken left value _ _ =>
    have walk : Walks strand.reach m.store
      (withArgs (R.params src) (R.source src) f.readAct rd.names fuel as) (.gives b.store own x) := walk
    have left : ValidOn m s f.readAct [] own st0 (R.reading src m prior s f) (st0.applyAll (ps.flatMap (·.2.1))) b :=
      left
    obtain ⟨_, _, some_⟩ := transfer_covers given.covered R src h.accepts h.reads h.laws h.sound transfer along.state
      (FormsProof.standing_run along.stands) taken
    obtain ⟨_, entry, took, _⟩ := FormsProof.acts_back taken some_
    have place := FormsProof.places_stay taken rootless some_
    refine FormsProof.does_walk walk (fun t' events x' eq => ?_) fun _ eq => by cases eq
    cases eq
    exact rest b out own x ⟨along.step taken fun _ => place, walk, left.2.1 valid, entry, took, place, value⟩

/-! ## A row that ends right after its arguments -/

theorem zip_name {α β γ : Type} (g : α → β) {xs : List α} {hs : List γ} {x : α} {y : γ} (mem : (x, y) ∈ xs.zip hs) :
    (g x, y) ∈ (xs.map g).zip hs := by
  rw [List.zip_map_left]
  exact List.mem_map.2 ⟨(x, y), mem, rfl⟩

/-- Where each value is of the kind its parameter asks, the values the row has
for the arguments are those the call's names stand for in the frame it returns
to. -/
theorem Captured.passes_at (laws : StateLaws (R.setting src)) {info : CallInfo (R.setting src)}
    {as : List (String × Tree)} {ps : List (Part (R.setting src))} {b : ArrivalAt (R.setting src)}
    {out : SValuation → Prop} {args : List (String × Held)}
    (done : Captured R src m prior s f st0 inputs rd as ps b out args)
    {value : String → Tree → Option (List (Act (R.setting src)) × String)} {nm : String → String}
    (made : Made value nm info.ctx.params as ps)
    (values : info.values = ps.filterMap fun p => if p.2.2.2 then none else some (p.1, p.2.2.1))
    (refs : info.refs = ps.filterMap fun p => if p.2.2.2 then some (p.1, p.2.2.1) else none)
    (formed : info.argumentsFormed (st0.applyAll (ps.flatMap (·.2.1))) = true)
    (kinds : ∀ hs : List Held, hs.length = ps.length → args = (ps.map (·.1)).zip hs →
      ∀ p (h : Held), (p, h) ∈ ps.zip hs → h.targets.isSome = p.2.2.2) :
    ∀ v, out v → CoversUnder (R.setting src) (st0.applyAll (ps.flatMap (·.2.1))) b v →
      ∃ params, ReturnArgs (R.setting src) (st0.applyAll (ps.flatMap (·.2.1))) info v params ∧
        ∀ e ∈ params, (e.name, e.held) ∈ args := by
  intro v holds covers
  obtain ⟨hs, rfl, _, stands⟩ := done.stands v holds covers
  obtain ⟨len, each⟩ := stands_each stands
  rw [← made.names] at ⊢
  refine return_args laws values refs formed (by rw [len, List.length_map]) (fun p h mem => ?_) fun p h mem => ?_
  · exact each p.2.2.1 h (zip_name (fun p : Part (R.setting src) => p.2.2.1) mem)
  · exact kinds hs (by rw [len, List.length_map]) (by rw [made.names]) p h mem

theorem Captured.passes (laws : StateLaws (R.setting src)) {info : CallInfo (R.setting src)}
    {as : List (String × Tree)} {ps : List (Part (R.setting src))} {b : ArrivalAt (R.setting src)}
    {out : SValuation → Prop} {args : List (String × Held)}
    (done : Captured R src m prior s f st0 inputs rd as ps b out args)
    {value : String → Tree → Option (List (Act (R.setting src)) × String)} {nm : String → String}
    (made : Made value nm info.ctx.params as ps)
    (values : info.values = ps.filterMap fun p => if p.2.2.2 then none else some (p.1, p.2.2.1))
    (refs : info.refs = ps.filterMap fun p => if p.2.2.2 then some (p.1, p.2.2.1) else none)
    (formed : info.argumentsFormed (st0.applyAll (ps.flatMap (·.2.1))) = true) {borrowed : List String}
    (flags : ∀ p ∈ ps, p.2.2.2 = borrowed.contains p.1)
    (kinds : ∀ b ∈ args, b.2.targets.isSome = borrowed.contains b.1) :
    ∀ v, out v → CoversUnder (R.setting src) (st0.applyAll (ps.flatMap (·.2.1))) b v →
      ∃ params, ReturnArgs (R.setting src) (st0.applyAll (ps.flatMap (·.2.1))) info v params ∧
        ∀ e ∈ params, (e.name, e.held) ∈ args := by
  refine done.passes_at laws made values refs formed fun hs _ given p h mem => ?_
  rw [flags p (List.of_mem_zip mem).1]
  exact kinds (p.1, h) (by rw [given]; exact zip_name (fun p : Part (R.setting src) => p.1) mem)

/-! ## Operations performed by the calling row -/

theorem atoms_continue {Q : Type} {prm : RowParams} {source : Source} {act : ActId}
    {scope : List (String × String)} {fuel : Nat} {ns : List Tree} {k l : List Held → Row Q}
    (same : ∀ hs : List Held, hs.length = ns.length → k hs = l hs) :
    withAtoms prm source act scope fuel ns k = withAtoms prm source act scope fuel ns l := by
  induction ns generalizing k l with
  | nil => exact same [] rfl
  | cons n ns ih =>
    simp only [withAtoms]
    apply congrArg (withAtom (Q := Q) prm source act scope fuel n)
    funext h
    apply ih
    intro hs len
    exact same (h :: hs) (congrArg Nat.succ len)

/-- The caller may name operands by a formal. The same walk gives the
continuation the values under the target's names, in order [FN-5]. -/
theorem withArgs_ordinal {Q : Type} {prm : RowParams} {source : Source} {act : ActId}
    {scope : List (String × String)} {fuel : Nat} {formal actual : List (String × Tree)}
    {k : List (String × Held) → Row Q} (same : formal.map Prod.snd = actual.map Prod.snd) :
    withArgs prm source act scope fuel actual k =
      withArgs prm source act scope fuel formal fun args => k ((actual.map Prod.fst).zip (args.map Prod.snd)) := by
  unfold withArgs
  rw [← same]
  apply atoms_continue
  intro hs len
  have size : hs.length = (formal.map Prod.fst).length := by rw [len, List.length_map, List.length_map]
  exact congrArg (fun vs => k ((actual.map Prod.fst).zip vs)) (List.map_snd_zip (Nat.le_of_eq size)).symm

theorem update_ordinal {Q : Type} {prm : RowParams} {source : Source} {act : ActId}
    {scope : List (String × String)} {fuel : Nat} {formal actual : List (String × Tree)}
    {place : Tree} {moves : Bool} {k : Place → Held → List (String × Held) → Row Q}
    (same : formal.map Prod.snd = actual.map Prod.snd) :
    (takeUpdated prm source act scope fuel place moves fun q y =>
      withArgs prm source act scope fuel actual (k q y)) =
    (takeUpdated prm source act scope fuel place moves fun q y =>
      withArgs prm source act scope fuel formal fun args => k q y ((actual.map Prod.fst).zip (args.map Prod.snd))) := by
  apply congrArg (takeUpdated prm source act scope fuel place moves)
  funext q y
  exact withArgs_ordinal same

/-- A declared operation visits every operand. Removing the names after the
argument walk gives the very list the operation takes [OP-17]. -/
theorem operation_arguments {σ : StateSetting} {dc : DeclaredCall σ} {ck : List Tree}
    {prm : RowParams} {source : Source} {e : Tree} (kids : e.kids = [.node "call" ck])
    (resolved : resolveCall prm source (.node "call" ck) = .operation dc.callee)
    (operands : InPlaceOperands dc ck) {Q : Type} (act : ActId) (scope : List (String × String))
    (fuel : Nat) (k : Held → Row Q) :
    withExpr prm source act scope fuel e k =
      withArgs prm source act scope fuel dc.args (fun args =>
        operated prm dc.callee (callTargs ck) (args.map (·.2)) k) := by
  simp only [withExpr, kids, resolved, withArgs, ← operands.operands]
  apply atoms_continue
  intro hs len
  have size : hs.length = (dc.args.map (·.1)).length := by rw [len, List.length_map, List.length_map]
  rw [List.map_snd_zip (Nat.le_of_eq size)] <;> rfl

/-- A row that computes an operation uses the values by position. Membership
by name suffices exactly when the names are distinct and in the same order. -/
theorem ordered_values {ρ : RelSetting} {params : List (RootEntry ρ)} {args : List (String × Held)}
    (names : params.map (·.name) = args.map (·.1)) (once : (params.map (·.name)).Nodup)
    (passed : ∀ e ∈ params, (e.name, e.held) ∈ args) : params.map (·.held) = args.map (·.2) := by
  induction params generalizing args with
  | nil => cases args <;> cases names <;> rfl
  | cons e es ih =>
    cases args with
    | nil => cases names
    | cons a rest =>
      obtain ⟨head, tail⟩ := List.cons.inj names
      change e.name = a.1 at head
      have distinct : ((a :: rest).map (·.1)).Nodup := names ▸ once
      obtain ⟨fresh, more⟩ := List.nodup_cons.1 once
      have first : (e.name, a.2) ∈ a :: rest := by rw [head]; exact List.mem_cons_self
      have same := value_once distinct (passed e List.mem_cons_self) first
      rw [List.map_cons, List.map_cons, same]
      refine congrArg (a.2 :: ·) (ih tail more ?_)
      intro x hx
      rcases List.mem_cons.1 (passed x (List.mem_cons_of_mem _ hx)) with eq | mem
      · exact absurd (List.mem_map.2 ⟨x, hx, (congrArg Prod.fst eq).trans head.symm⟩) fresh
      · exact mem

/-- When the row applies an operation in place, the same operand list works
for every valuation of the arrival after the arguments. -/
theorem Done.operands (laws : StateLaws (R.setting src)) {info : CallInfo (R.setting src)}
    {dc : DeclaredCall (R.setting src)} {ck : List Tree} {ps : List (Part (R.setting src))} {b : ArrivalAt (R.setting src)}
    {out : SValuation → Prop} {args : List (String × Held)} {fuel : Nat} {own : List RowEvent}
    (done : Done R src m prior s f strand st0 inputs rd fuel dc.args ps b out own args)
    {value : String → Tree → Option (List (Act (R.setting src)) × String)} {nm : String → String}
    (made : Made value nm info.ctx.params dc.args ps)
    (values : info.values = ps.filterMap fun p => if p.2.2.2 then none else some (p.1, p.2.2.1))
    (refs : info.refs = ps.filterMap fun p => if p.2.2.2 then some (p.1, p.2.2.1) else none)
    (formed : info.argumentsFormed (st0.applyAll (ps.flatMap (·.2.1))) = true)
    (ctx : info.ctx = dc.decl.ctx) (operands : InPlaceOperands dc ck)
    {ws : List Owned} (owned : ownedAll (args.map (·.2)) = some ws) :
    ∀ v, out v → CoversUnder (R.setting src) (st0.applyAll (ps.flatMap (·.2.1))) b v →
      ∃ params, ReturnArgs (R.setting src) (st0.applyAll (ps.flatMap (·.2.1))) info v params ∧
        params.map (·.held) = ws.map Held.owned := by
  have captured : Captured R src m prior s f st0 inputs rd dc.args ps b out args := by
    refine ⟨done.along, done.entry, done.took, done.place, ?_⟩
    intro v holds covers
    obtain ⟨hs, eq, stands⟩ := done.stands v holds covers
    exact ⟨hs, eq, _, stands⟩
  have flags : ∀ p ∈ ps, p.2.2.2 = false := by
    intro p hp
    obtain ⟨ty, mem, is⟩ := made.kind p hp
    rw [ctx] at mem
    rw [is, show (R.setting src).referent ty = none from operands.values _ mem]
    rfl
  have kinds : ∀ a ∈ args, a.2.targets.isSome = false := by
    intro a ha
    obtain ⟨w, hw⟩ := ownedAll_values owned (List.mem_map.2 ⟨a, ha, rfl⟩)
    rw [hw]
    rfl
  intro v holds covers
  obtain ⟨params, ret, passed⟩ :=
    captured.passes laws made values refs formed (borrowed := []) flags kinds v holds covers
  refine ⟨params, ret, Eq.trans (ordered_values ?_ (List.nodup_cons.1 ret.2.1).2 passed) (ownedAll_eq owned)⟩
  obtain ⟨hs, eq, stands⟩ := done.stands v holds covers
  have len : (dc.args.map (·.1)).length = hs.length := by
    rw [← made.names, (stands_each stands).1, List.length_map, List.length_map]
  rw [eq, List.map_fst_zip (Nat.le_of_eq len), operands.order, ← ctx, ← ret.1, List.map_map]
  rfl

end Row

end Kernel.DescribeProof.Arguments

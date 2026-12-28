import Whitefoot.DescribeProof.Forms.AtomicParameters
import Whitefoot.DescribeProof.Forms.ParameterStates
import Whitefoot.DescribeProof.Forms.WaitingEdge

/-!
# The handle prefix at a waiting frame (part L8, #2123)

The walk uses the inputs of the original row. Its read events leave
reference validity unchanged at the guard machine, and the last
symbolic read preserves the roots to which validity applies.
-/

namespace Kernel.FormsProof

open DescribeProof StateProof StateProof.Extend StateProof.Growing

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {s : StrandId} {f : Frame SourcePt}
  {made m : Machine SourcePt} {earlier prior : List (Machine SourcePt)}
  {strand st : Strand SourcePt} {fn : SourceFn} {tree : Tree} {state : State (R.setting src)}
  {original inputs : SValuation → Prop} {callers : List (Frame SourcePt)}
  {o : ObjId} {hd : Atomic} {next : SourcePt}

theorem waiting_read (h : DescribePremises w permits src env start received)
    (expressions : ExpressionsTake R src env start m prior)
    (H : Here R src made earlier s f strand fn tree state original)
    (live : m.ended = none) {seen : List (Held × Nat)}
    (found : m.strand? s = some st) (idle : st.pending = [])
    (mode : st.mode = .atomic o hd seen next) (frames : st.frames = f :: callers)
    (kind : tree.stmt.prod = "atomic_stmt") {x : String} {p : Tree}
    (single : atomicTargets tree.stmt = [(x, p)])
    {acts : List (Act (R.setting src))} {q : PlaceAt} {name root : String}
    (gives : placeActs (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
      name (tree.stmt.tokens.length * 4 + 8) p = some (acts, q))
    (root_ : q.root = some root) (direct : q.through = none)
    (along : Along R src m prior s f state inputs [] (R.reading src m prior s f) inputs)
    (edge : OnEdge R src f state (acts ++ [.read name root q.path]))
    {events : List RowEvent} {place : KeyedPlace} (reads : ∀ e ∈ events, e.IsRead)
    (walk : Walks (Q := SourcePt) st.reach m.store
      (withPlace (R.params src) (R.source src) f.readAct (scopeAt fn f.point.pos)
        (tree.stmt.tokens.length * 4 + 8) p) (.gives m.store events place))
    (exists_ : m.store.placeExists place.place = true)
    (handle : m.store.get? place.place = some (.owned (.handle o))) :
    let done := acts ++ [Act.read (σ := R.setting src) name root q.path]
    ∃ a out, Along R src m prior s f state inputs done a out ∧ a.store = m.store ∧
      (state.applyAll done).formalsRooted = true ∧ ValidAs m s f.readAct [] (state.applyAll done) a := by
  intro done
  obtain ⟨after, transfer⟩ := id edge
  have all := H.formed _ transfer
  rw [actsFormed_append, Bool.and_eq_true] at all
  have formed := all.1
  rw [actsFormed_append, Bool.and_eq_true] at formed
  have initial := wellFormed_iff.1 H.wellFormed
  have well := RootTypes.applyAll_wf h.laws initial formed.1
  have one := formed.2
  simp only [State.actsFormed, Bool.and_true] at one
  have known := states_referents h.laws (acceptedCodeFormed R src h.accepts h.reads)
    (Formed.accepted_wellFormed R src h.accepts h.reads h.laws) _ _ H.state
  have inside := single_handle_walked h.reads H.mem H.stands kind single
  obtain ⟨a, out, reached, store, valid⟩ := handle_taken expressions h.laws h.validity
    live found idle mode frames H.fn_ (tree := tree.stmt) (rd := actReads (R.params src) (R.stateParams src)
      (R.source src) fn f.point) (fuel := tree.stmt.tokens.length * 4 + 8)
    (by rw [rowReads, H.stands]; exact List.mem_cons_self) (x := x)
    (by rw [single]; exact List.mem_cons_self) inside gives root_ direct along edge well.wellFormed
    (FormalsNamed.acts h.laws initial formed.1 known) one walk exists_ handle
  have params := ParameterRoots.at_point h.accepts h.reads h.laws H.state H.mem
    (DescribeProof.KnownReferents.of_fn H.named H.caller)
  have eaten : Formed.Eating done := Formed.eating_append
    ((Formed.walks_eat _ _).place name p _ gives) (Formed.eating_one rfl)
  have rooted := operands_rooted h.laws initial all.1 eaten (params.rooted initial)
  refine ⟨a, out, reached, store, rooted, ?_⟩
  have before := (Stood.start (m := m) (prior := prior) (s := s) (f := f) (st0 := state)
    (strand := st) h.validity).valid
  have same := (validAs_reads reads).mp (valid.2 before)
  simp only [Act.formedIn, Bool.and_eq_true] at one
  have quiet := (readPlace_wf h.laws well (root := root) (fresh_name one.1.1)
    (subscripts_has (capturePath_subscripts one.1.2))).quiet
  intro r mem
  apply same r
  rw [← quiet.roots]
  rw [show done = acts ++ [.read name root q.path] from rfl, State.applyAll_append] at mem
  exact mem

end Kernel.FormsProof

module

public import Whitefoot.ReadProgram.Released
public import Whitefoot.DescribeProof.Operations

/-! # A decoded operation cannot have gained a type argument -/

@[expose] public section


namespace Kernel.ReadProgram.Laws

private theorem cuts (cs : List Char) :
    (splitAtSpaces cs).length = cs.count ' ' + 1 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [splitAtSpaces,List.count_cons]
    cases h : splitAtSpaces cs with
    | nil => rw [h] at ih; simp at ih
    | cons w ws =>
      rw [h] at ih
      by_cases eq : c = ' ' <;> simp [eq] at * <;> omega

private theorem separators (w : String) (xs : List String) :
    xs.length ≤ (rowKeyOf w xs).toList.count ' ' ∧
    ((rowKeyOf w xs).toList.count ' ' ≤ xs.length →
      ∀ x ∈ w :: xs, ' ' ∉ x.toList) := by
  induction xs generalizing w with
  | nil =>
    simp only [rowKeyOf,String.intercalate_singleton,List.length_nil,Nat.zero_le,true_and]
    intro le x mem
    have eq : x = w := by simpa using mem
    subst x
    exact List.count_eq_zero.mp (by omega)
  | cons a xs ih =>
    obtain ⟨bound,clear⟩ := ih a
    unfold rowKeyOf at *
    rw [String.intercalate_cons_cons,String.toList_append,String.toList_append,
      List.count_append,List.count_append,List.length_cons]
    rw [show " ".toList.count ' ' = 1 from rfl]
    constructor
    · omega
    · intro le x mem
      rcases List.mem_cons.mp mem with rfl | mem
      · apply List.count_eq_zero.mp; omega
      · exact clear (by omega) x mem

private theorem decode (name : String) (xs : List String) (plain : ' ' ∉ name.toList) :
    (rowKeyParts (rowKeyOf name xs)).1 = name ∧
      (rowKeyParts (rowKeyOf name xs)).2.length = (rowKeyOf name xs).toList.count ' ' := by
  have head : ∃ tail, splitAtSpaces (rowKeyOf name xs).toList = name.toList :: tail := by
    cases xs with
    | nil => exact ⟨[],by simpa [rowKeyOf] using splitWord _ [] plain (xs := []) rfl⟩
    | cons a xs =>
      unfold rowKeyOf
      rw [String.intercalate_cons_cons,String.toList_append,String.toList_append,List.append_assoc]
      cases h : splitAtSpaces (" ".intercalate (a :: xs)).toList with
      | nil => have size := cuts (" ".intercalate (a :: xs)).toList; rw [h] at size; simp at size
      | cons w ws =>
        refine ⟨w :: ws,splitWord _ _ plain ?_⟩
        change splitAtSpaces (' ' :: (" ".intercalate (a :: xs)).toList) = _
        rw [splitAtSpaces,h]; rfl
  obtain ⟨tail,h⟩ := head
  have size := cuts (rowKeyOf name xs).toList
  rw [h] at size
  simp [rowKeyParts,h,show tail.length = _ from Nat.succ.inj size]

private theorem selectedArity {op : Op} {ts args : List Ty} {inv : Inventory} {row : ScalarRow} {t : Ty}
    (pos : op.arity.2 ≠ 0) (sel : op.select? inv [] args ts = some (row,t)) : args.length ≤ op.arity.2 := by
  cases op <;> try exact (pos rfl).elim
  all_goals
    rcases args with _ | ⟨x,_ | ⟨y,ys⟩⟩
    · simp [Op.arity]
    · simp [Op.arity]
    first
    | exact absurd sel (by change none ≠ some _; simp)
    | cases ys with
      | nil => simp [Op.arity]
      | cons => exact absurd sel (by change none ≠ some _; simp)

variable (r : Parallel) (derives : State r.input.chapterSetting → Obligation → Bool)

/-- A written operation has a transfer with the same key, and OP-7
checked as many written arguments as the expansion prints. -/
def KeySite (name : String) (args : List String) : Prop :=
  (∃ ks, operationKinds name ks = true ∧ args.length = ks.length) ∧
  ∃ pt st pre post dst xs ty,
    (pt,some st,pre ++ Act.row dst (rowKeyOf name args) xs ty :: post) ∈ r.symbolic.transfers derives

theorem keyAt (accepted : stateRejections r.params r.built.source r.symbolic derives = [])
    {name : String} {args : List String} {op : Op}
    (family : OpFamily.ofSpelling? name = some (.op op)) (site : KeySite r derives name args) :
    rowKeyParts (rowKeyOf name args) = (name,args) := by
  obtain ⟨⟨ks,kinds,size⟩,pt,st,pre,post,dst,xs,ty,transfer⟩ := site
  have arity : args.length = op.arity.2 := by
    rw [size]
    simp [operationKinds,family] at kinds
    exact kinds.2
  by_cases zero : op.arity.2 = 0
  · have eq := List.eq_nil_of_length_eq_zero (arity.trans zero)
    subst args
    exact numericKey family (by simp)
  have plain : ' ' ∉ name.toList := by
    have words : OpFamily.all.all (fun f => !f.spelling.toList.contains ' ') = true := by decide +kernel
    have h := List.all_eq_true.mp words _ (List.mem_of_find?_eq_some family)
    have eq : (OpFamily.op op).spelling = name := by have hh := List.find?_some family; exact eq_of_beq hh
    simpa [eq] using h
  obtain ⟨first,count⟩ := decode name args plain
  simp only [stateRejections,List.append_eq_nil_iff] at accepted
  have j : judgeRowAct r.params derives (st.applyAll pre) (rowKeyOf name args) xs = [] :=
    DescribeProof.act_judged accepted.1.1.1.1.1.1.1.1 transfer rfl
  unfold judgeRowAct at j
  split at j
  · contradiction
  · rename_i read
    change (readOccurrence MT.ownedTy? (st.applyAll pre) (rowKeyOf name args) xs).map
      (fun o => RowReading.occurrence r.input.inv [] (withIntervals (st.applyAll pre) xs o)) = some .always at read
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp read
    cases eq
  · rename_i inv bounds occ read
    split at j
    · contradiction
    rename_i row t sel
    obtain ⟨raw,rawRead,rfl⟩ := enriched r.built r.outer r.code.base.params r.input read
    obtain ⟨fam,types,_⟩ := readOccurrence_spec rawRead
    rw [first,family] at fam
    have eq : op = raw.op := by cases fam; rfl
    have bnd : bounds = [] := by
      change (readOccurrence MT.ownedTy? (st.applyAll pre) (rowKeyOf name args) xs).map
        (fun o => RowReading.occurrence r.input.inv [] (withIntervals (st.applyAll pre) xs o)) = some _ at read
      rw [rawRead] at read
      cases read; rfl
    subst bounds
    have limit : raw.targs.length ≤ op.arity.2 := by
      rw [eq] at zero ⊢
      unfold withIntervals at sel
      split at sel <;> exact selectedArity zero sel
    rw [DomainAtom.mapM_length types,count,← arity] at limit
    simp [rowKeyParts,splitWords name args ((separators name args).2 limit), List.map_map, Function.comp_def]

theorem StateReading.rowKeys {g : Given} {program : SourceProgram}
    (read : readParallel g program = .ok r)
    (accepted : stateRejections r.params r.built.source r.symbolic derives = [])
    (sites : ∀ f ∈ r.built.source.fns, ∀ p ∈ typedExprs f, ∀ ck name,
      p.2.kids = [.node "call" ck] →
      resolveCall r.code.base.params r.built.source (.node "call" ck) = .operation name →
      KeySite r derives name (callTargs ck)) :
    ∀ f ∈ r.built.source.fns, ∀ p ∈ typedExprs f, ∀ ck name, p.2.kids = [.node "call" ck] →
      resolveCall r.code.base.params r.built.source (.node "call" ck) = .operation name →
      rowKeyParts (rowKeyOf name (callTargs ck)) = (name, callTargs ck) := by
  intro f hf p hp ck name kids call
  have site := sites f hf p hp ck name kids call
  obtain ⟨tc,eq⟩ := releases read
  rw [eq] at call
  unfold resolveCall at call
  split at call
  · rename_i c _
    obtain ⟨_, family⟩ := rowSpelling r.built r.outer (selectedOf r.built)
      (calleePath (c.tokens.length * 4 + 8) c) name call
    exact keyAt r derives accepted family site
  · cases call

end Kernel.ReadProgram.Laws

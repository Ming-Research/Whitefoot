module

public import Whitefoot.Modules.Selection
public import Whitefoot.ReadProgram.SlotReading
public import Whitefoot.ReadProgram.Equations
public import Whitefoot.ReadProgram.BorrowProjection
public import Whitefoot.ReadProgram.Released

@[expose] public section


namespace Kernel.ReadProgram.Laws
open ReadBodies
variable (r : Parallel)
local notation "I" => r.input
local notation "σ" => r.input.chapterSetting
local notation "p" => r.code.base.params
local notation "src" => r.built.source

def indexedStep (s : Tree) := (startOf s).bind ((selectedOf r.built).steps.lookup ·)

private theorem ordinaryStep (tc : TypeCells Ty) (bt : BodyTypes Ty) (t : Ty) (s : Tree) :
    (stepRead tc bt t s).key = none := by
  unfold stepRead
  repeat' first | rfl | split

private theorem typedStepKinds {tc : TypeCells Ty} {bt : BodyTypes Ty} {pos : SPos}
    {t : Ty} {s : Tree} {v : StepRead} (hit : typedStep tc bt pos t s = some v) :
    v.key = none ∨ v = { key := v.key } := by
  unfold typedStep at hit
  repeat' first
    | contradiction
    | (cases hit; exact Or.inl (ordinaryStep ..))
    | (cases hit; exact Or.inr rfl)
    | split at hit

private theorem placeStepKinds {tc : TypeCells Ty} {bt : BodyTypes Ty} {pos : SPos}
    {place s : Tree} {v : StepRead} (mem : (s, some v) ∈ placeReads tc bt pos place) :
    v.key = none ∨ v = { key := v.key } := by
  unfold placeReads at mem
  obtain ⟨⟨i, step⟩, _, eq⟩ := List.mem_map.mp mem
  dsimp only at eq
  split at eq
  · split at eq
    · cases eq
      exact Or.inl rfl
    · cases eq
      exact Or.inl (ordinaryStep ..)
  · have hit := (Prod.mk.inj eq).2
    obtain ⟨t, _, found⟩ := Option.bind_eq_some_iff.mp hit
    exact typedStepKinds found

private theorem indexedStepKinds {s : Tree} {v : StepRead} (hit : indexedStep r s = some v) :
    v.key = none ∨ v = { key := v.key } := by
  unfold indexedStep at hit
  obtain ⟨i, _, lookup⟩ := Option.bind_eq_some_iff.mp hit
  have mem := Modules.Selection.lookup_mem lookup
  simp only [selectedOf] at mem
  obtain ⟨item, found, eq⟩ := List.mem_filterMap.mp mem
  rcases item with ⟨tree, _ | w⟩ | arm <;> try contradiction
  obtain ⟨_, _, pair⟩ := Option.map_eq_some_iff.mp eq
  cases pair
  obtain ⟨f, _, occ⟩ := List.mem_flatMap.mp found
  obtain ⟨pos, _, occ⟩ := List.mem_flatMap.mp occ
  obtain ⟨stmt, _, occ⟩ := List.mem_flatMap.mp occ
  rcases List.mem_append.mp occ with steps | arms
  · obtain ⟨item, path, same⟩ := List.mem_map.mp steps
    cases same
    obtain ⟨place, _, step⟩ := List.mem_flatMap.mp path
    split at step
    · exact placeStepKinds step
    · obtain ⟨_, _, bad⟩ := List.mem_map.mp step
      cases bad
  · obtain ⟨_, _, bad⟩ := List.mem_map.mp arms
    cases bad

/-- A numerical subscript and a key offset cannot be installed together,
even if several source occurrences are looked up at the same offset. -/
theorem subscript_unkeyed {s : Tree} {sub : Subscript}
    (cell : (indexedStep r s).bind StepRead.subscript = some sub) :
    (indexedStep r s).bind StepRead.key = none := by
  obtain ⟨v, hit, slot⟩ := Option.bind_eq_some_iff.mp cell
  rw [hit, Option.bind_some]
  rcases indexedStepKinds r hit with no | onlyKey
  · exact no
  · have absent : v.subscript = none := congrArg StepRead.subscript onlyKey
    rw [slot] at absent
    cases absent

#print axioms subscript_unkeyed

theorem stepCells {g : Given} {program : SourceProgram} (read : readParallel g program = .ok r)
    (s : Tree) :
    (p).step src s = (indexedStep r s).bind StepRead.step ∧
    (p).subscript src s = (indexedStep r s).bind StepRead.subscript ∧
    (p).measure src s = (indexedStep r s).bind StepRead.measure := by
  obtain ⟨tc,h⟩ := releases read
  rw [h]
  exact ⟨rfl,rfl,rfl⟩

theorem installedFrozen {g : Given} {program : SourceProgram} (read : readParallel g program = .ok r)
    {s : Tree} {dot name : Tok} {t : Ty} {bt : BodyTypes Ty}
    (atStep : indexedStep r s = some (stepRead (I).cells bt t s))
    (shape : s.kids = [.leaf dot, .leaf name]) :
    (p).frozenInner src s = frozenProjection (I).cells t name.text := by
  have installed : (p).frozenInner src s = (indexedStep r s).any StepRead.frozenInner := by
    obtain ⟨tc,h⟩ := releases read
    rw [h]
    rfl
  rw [installed, atStep]
  simp [stepRead, shape]

#print axioms installedFrozen

/-- The type before a bracket comes from the prefix, and the offset table
has the answer computed at that type. Runs use no independent slot. -/
theorem bracket {g : Given} {program : SourceProgram} (read : readParallel g program = .ok r)
    (laws : SlotBounds r.input) {s : Tree} {t : Ty} {bt : BodyTypes Ty}
    (atStep : indexedStep r s = some (stepRead (I).cells bt t s))
    (elem : (I).cells.segmented t = false → (I).cells.elem t ≠ none →
      ∃ el, (I).element (.owned t) = some el)
    (shape : ∃ a n ks rest, s.kids = .leaf a :: .node n ks :: rest) :
    SubscriptSelects p src σ (.owned t) s := by
  intro sub got
  rw [(stepCells r read s).2.1,atStep,Option.bind_some] at got
  obtain ⟨a,n,ks,rest,h⟩ := shape
  simp only [stepRead,h] at got
  have choose : ∀ u : Ty, ((I).cells.segmented u && !hasNode s.kids "range_tail") = false →
      ((if ((I).cells.elem u).isSome || (I).cells.segmented u then
         some ((I).cells.subscript u) else none) = some sub) →
      ((I).cells.segmented u = false → (I).cells.elem u ≠ none →
        ∃ el, (I).element (.owned u) = some el) →
      (if hasNode s.kids "range_tail" = true then
        ∃ tc, (σ).rangeCells = some tc ∧ tc.subscript (.owned u) = sub
       else SlotSelects σ (.owned u) sub) := by
    intro u allowed cell typed
    split at cell <;> try contradiction
    rename_i available
    cases cell
    split
    · exact ⟨(I).cells.overModes,rfl,rfl⟩
    · rename_i single
      have plain : (I).cells.segmented u = false := by simpa [single] using allowed
      have someEl : (I).cells.elem u ≠ none := by
        intro no; simp [no,plain] at available
      obtain ⟨el,e⟩ := typed plain someEl
      exact laws.slotSelects e plain
  split at got
  · cases got
  · split at got
    · cases got
    · rename_i ok
      exact choose t (by simpa [h] using ok) got elem


theorem keyCell {g : Given} {program : SourceProgram} (read : readParallel g program = .ok r)
    (s : Tree) : (p).key src s = (indexedStep r s).bind StepRead.key := by
  obtain ⟨tc,h⟩ := releases read
  rw [h]; rfl

/-- A key classification observed by the execution row recovers the
whole step record required by PrefixCell.map at the same token. -/
theorem installedKey {g : Given} {program : SourceProgram} (read : readParallel g program = .ok r)
    {s : Tree} {k : KeyOffset} (key : (p).key src s = some k) :
    indexedStep r s = some { key := some k } := by
  rw [keyCell r read] at key
  obtain ⟨v, hit, value⟩ := Option.bind_eq_some_iff.mp key
  rcases indexedStepKinds r hit with no | onlyKey
  · rw [no] at value
    cases value
  · rw [value] at onlyKey
    exact hit.trans (congrArg some onlyKey)

#print axioms installedKey

/-- Storage words satisfy their declared bounds. Only needed at a word
measure, never for a descriptor, a constant or a run. -/
def AdmittedWord (t : Ty) (c : MeasureCell) : Prop :=
  ∀ w, (I).typed w (.owned t) = true →
    c.admits (measuresOf (I).inv t) (constCapacityOf t) w = true

/-- The prefix has ordinary storage or a key set. This is a static
fact about the instantiated type, independent of all stored values. -/
def WordLayout (t : Ty) : Prop :=
  (∃ id ts cs fs, t = .named id ts cs fs) ∧ L3.rowHandle (I).inv t = false ∧
    (I).cells.keyed t = false ∧
    ((I).cells.elem t = none → (I).cells.keySet t = true ∧
      ((I).cells.variants t).isEmpty = true ∧ constCapacityOf t = none)

theorem WordLayout.admitted {t : Ty} {m : String} {c : MeasureCell}
    (layout : WordLayout r t) (cell : (I).measureCell (.owned t) m = some c) : AdmittedWord r t c := by
  intro w typed
  obtain ⟨⟨id,ts,cs,fs,rfl⟩,no,keyed,keys⟩ := layout
  obtain ⟨hp,tag,ps,rfl⟩ := ChapterInput.named_aggregate typed no
  have fit := ChapterInput.proper_of_typed typed
  have mem := List.mem_of_find?_eq_some (show (measuresOf (I).inv (.named id ts cs fs)).find?
    (·.name == m) = some c from cell)
  unfold ChapterInput.proper at fit
  cases elem : (I).cells.elem (.named id ts cs fs) with
  | some el =>
    simp only [elem] at fit
    have held := (Bool.and_eq_true_iff.mp fit).2
    split at held
    · rw [keyed,Bool.false_and] at held; contradiction
    · have desc := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp held).1).2
      have all := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp desc).1).2
      exact List.all_eq_true.mp all c mem
    · contradiction
  | none =>
    obtain ⟨set,empty,cap⟩ := keys elem
    simp only [elem,set,empty,ite_true] at fit
    rw [cap]
    exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp fit).2 c mem

theorem measureAnswer {t : Ty} {m : String} {how : MeasureRead}
    (answer : measureOf I t m = some how)
    (words : ∀ path, how = .word path → WordLayout r t) :
    (I).field (.owned t) m = none ∧ MeasureSelects σ (.owned t) m how := by
  unfold measureOf at answer
  split at answer
  · contradiction
  rename_i no
  refine ⟨Option.not_isSome_iff_eq_none.mp no,?_⟩
  split at answer
  · split at answer <;> cases answer; trivial
  by_cases ready : (I).measureReady t = true
  case neg => simp [ready] at answer
  rw [ite_eq_left ready] at answer
  obtain ⟨c,cell,h⟩ := Option.bind_eq_some_iff.mp answer
  have present : (σ).hasMeasure (.owned t) m = true := by
    change (((I).measureCell (.owned t) m).isSome && (I).measureReady t) = true
    rw [cell, ready]; rfl
  have measured (w : Owned) : (σ).measure (.owned t) m w =
      (c.read (measuresOf (I).inv t) (constCapacityOf t) ((I).measurePage t) w).map Int.ofNat := by
    change ((I).measureNat (.owned t) m w).map Int.ofNat = _
    simp [ChapterInput.measureNat,cell]
  -- An array's length and a window's constant capacity are the constant of the
  -- type and a word of the value.
  by_cases fixed : c = .lenConstant ∨ c = .capConstant
  · rcases fixed with rfl | rfl
    all_goals
      obtain ⟨n,cap,eq⟩ := Option.map_eq_some_iff.mp h
      subst eq
      refine ⟨by simp,present,fun w typed => ?_⟩
      have ok := (words _ rfl).admitted r cell w typed
      simp only [MeasureCell.admits,MeasureCell.part,Option.all_some] at ok
      obtain ⟨k,word,bound⟩ := (Option.any_eq_true _ _).mp ok
      have size : n = k := by simpa [MeasureCell.bounded,cap] using bound
      refine ⟨k,Owned.at_of_wordAt word,?_⟩
      rw [measured]
      simp [MeasureCell.read,cap,size]
  cases c <;> (first
    | exact absurd (.inl rfl) fixed
    | exact absurd (.inr rfl) fixed
    | simp only [MeasureCell.part,Option.map_some] at h) <;> try contradiction
  all_goals cases h
  all_goals try trivial
  all_goals
    refine ⟨by simp,present,?_⟩
    intro w typed
    have ok := (words _ rfl).admitted r cell w typed
    simp only [MeasureCell.admits,MeasureCell.part,Option.all_some] at ok
    obtain ⟨n,word,bound⟩ := (Option.any_eq_true _ _).mp ok
    refine ⟨n,Owned.at_of_wordAt word,?_⟩
    rw [measured]
    simp [MeasureCell.read,MeasureCell.part,Owned.wordAt_number word,eq_of_beq bound]

end Kernel.ReadProgram.Laws

namespace Kernel.ReadProgram.Laws
open ReadBodies
variable (r : Parallel)
local notation "I" => r.input
local notation "σ" => r.input.chapterSetting
local notation "p" => r.code.base.params
local notation "src" => r.built.source

private theorem bodyCells {bt : BodyTypes Ty} {fn : String} (h : r.built.types fn = some bt)
    (t : Ty) (x v : String) :
    bt.field t x = ((I).field (.owned t) x).map Prod.fst ∧
    bt.measure t x = measureOf I t x ∧
    bt.variant t v = (((I).tagged (.owned t)).bind fun vs =>
      (indexIn v (vs.map (·.name))).bind fun k =>
        (vs[k]?).map fun d => (k,d.fields.map (·.name))) := by
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_,_,_⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp h
  unfold BodyTypes.ofRecords at read
  obtain ⟨⟨_,_,_⟩, _, h⟩ := Option.bind_eq_some_iff.mp read
  dsimp only at h
  split at h <;> cases h
  exact ⟨rfl,rfl,rfl⟩

private theorem payloadCell {bt : BodyTypes Ty} {fn : String} (h : r.built.types fn = some bt)
    (t : Ty) (v x : String)
    (stored : ∀ k i, bt.payload t v x = some (k,i) →
      ∃ us u, ((I).cells.variants t)[k]? = some us ∧ us[i]? = some u ∧ (partMode u).isSome = true) :
    (bt.payload t v x).map Prod.snd = ((I).payloadField (.owned t) v x).map Prod.fst := by
  unfold BodyTypes.payload at stored ⊢
  rw [(bodyCells r h t x v).2.2] at stored ⊢
  simp only [ChapterInput.payloadField]
  cases tag : (I).tagged (.owned t) with
  | none => rfl
  | some vs =>
    simp only [Option.bind_some]
    cases idx : indexIn v (vs.map (·.name)) with
    | none => rfl
    | some k =>
      simp only [Option.bind_some]
      cases decl : vs[k]? with
      | none => rfl
      | some d =>
        simp only [Option.bind_some,Option.map_some]
        cases field : indexIn x (d.fields.map (·.name)) with
        | none => rfl
        | some i =>
          obtain ⟨us,u,sel,get,ok⟩ := stored k i (by simp [tag,idx,decl,field])
          obtain ⟨m,mode⟩ := Option.isSome_iff_exists.mp ok
          simp [sel,get,mode]

/-- Facts at the original prefix before the step table is indexed. -/
inductive PrefixCell (t : Ty) (s : Tree) : Prop
  | field (a x : Tok) (shape : s.kids = [.leaf a,.leaf x])
      {bt : BodyTypes Ty} {fn : String} (body : r.built.types fn = some bt)
      (cell : indexedStep r s = some (stepRead (I).cells bt t s))
      (words : ∀ path, measureOf I t x.text = some (.word path) → WordLayout r t)
  | payload (a v d x : Tok) (shape : s.kids = [.leaf a,.leaf v,.leaf d,.leaf x])
      {bt : BodyTypes Ty} {fn : String} (body : r.built.types fn = some bt)
      (cell : indexedStep r s = some (stepRead (I).cells bt t s))
      (stored : ∀ k i, bt.payload t v.text x.text = some (k,i) →
        ∃ us u, ((I).cells.variants t)[k]? = some us ∧ us[i]? = some u ∧ (partMode u).isSome = true)
  | slot (bt : BodyTypes Ty) (shape : ∃ a n ks rest, s.kids = .leaf a :: .node n ks :: rest)
      (cell : indexedStep r s = some (stepRead (I).cells bt t s))
      (elem : (I).cells.segmented t = false → (I).cells.elem t ≠ none →
        ∃ el, (I).element (.owned t) = some el)
  | map (k : KeyOffset) (shape : ∃ a n ks rest, s.kids = .leaf a :: .node n ks :: rest)
      (cell : indexedStep r s = some { key := some k })
      (keyed : (I).cells.keyed t = true) (entry : ∃ e, (I).cells.elem t = some e)

theorem mapPrefixOfKey {g : Given} {program : SourceProgram} (read : readParallel g program = .ok r)
    {t : Ty} {s : Tree} {k : KeyOffset}
    (shape : ∃ a n ks rest, s.kids = .leaf a :: .node n ks :: rest)
    (key : (p).key src s = some k) (keyed : (I).cells.keyed t = true)
    (entry : ∃ e, (I).cells.elem t = some e) : PrefixCell r t s :=
  .map k shape (installedKey r read key) keyed entry

theorem prefixSelects {g : Given} {program : SourceProgram} (read : readParallel g program = .ok r)
    (laws : SlotBounds r.input) {t : Ty} {s : Tree} (cell : PrefixCell r t s) (last : Bool) :
    StepSelects p src σ (.owned t) last s := by
  obtain ⟨step,_,measure⟩ := stepCells r read s
  cases cell with
  | field a x shape body found words =>
    obtain ⟨field,meas,_⟩ := bodyCells r body t x.text ""
    simp only [StepSelects,shape,step,measure,found,Option.bind_some,stepRead,field,meas]
    cases last with
    | false => exact fun _ h => h
    | true =>
      cases h : measureOf I t x.text with
      | none => exact fun _ e => e
      | some how =>
        exact measureAnswer r h (fun path eq => words path (h.trans (congrArg some eq)))
  | payload a v d x shape body found stored =>
    have eq := payloadCell r body t v.text x.text stored
    simp only [StepSelects,shape,step,found,Option.bind_some,stepRead]
    erw [eq]
    exact fun _ h => h
  | slot bt shape found elem =>
    have sub := bracket r read laws found elem shape
    obtain ⟨a,n,ks,rest,h⟩ := shape
    simp only [StepSelects,h]
    refine ⟨sub,fun _ e => ?_⟩
    rw [keyCell r read,found,Option.bind_some] at e
    simp only [stepRead,h] at e
    split at e <;> first | contradiction | split at e <;> contradiction
  | map k shape found keyed entry =>
    obtain ⟨a,n,ks,rest,h⟩ := shape
    obtain ⟨el,elem⟩ := entry
    simp only [StepSelects,h]
    have noSlot : (p).subscript src s = none :=
      (stepCells r read s).2.1.trans (by rw [found]; rfl)
    refine ⟨fun _ e => by rw [noSlot] at e; contradiction, fun _ _ => ⟨?_,?_,noSlot⟩⟩
    · change (if (I).cells.keyed t then ((I).cells.elem t).map MT.owned else none).isSome = true
      rw [keyed,ite_eq_left rfl,elem]; rfl
    · change (I).element (.owned t) = none
      simp [ChapterInput.element,keyed]

/- Prefix types read in sequence. A page count consumes two tokens,
a page index consumes two steps. After a range the reader sees a run
while StepsSelect still uses the original storage for its element. -/
mutual
inductive Prefixes : MT → List Tree → Prop
  | done (t) : Prefixes t []
  | last {t s} (ordinary : pageStep σ (.owned t) s = false)
      (cell : PrefixCell r t s) : Prefixes (.owned t) [s]
  | range {t s rest} (ordinary : pageStep σ (.owned t) s = false)
      (cell : PrefixCell r t s) (tail : hasNode s.kids "range_tail" = true)
      (next : SliceRun t rest) : Prefixes (.owned t) (s :: rest)
  | part {t s rest k u} (ordinary : pageStep σ (.owned t) s = false)
      (cell : PrefixCell r t s) (tail : hasNode s.kids "range_tail" = false)
      (kind : wildStep s = some k) (transition : reachTy σ (.owned t) k = some u)
      (next : Prefixes u rest) : Prefixes (.owned t) (s :: rest)
  | page {t s rest} (page : pageStep σ (.owned t) s = true)
      (absent : (I).field (.owned t) "pages" = none)
      (empty : (indexedStep r s).bind StepRead.step = none)
      (next : PageCells t rest) : Prefixes (.owned t) (s :: rest)
inductive SliceRun : Ty → List Tree → Prop
  | done (t) : SliceRun t []
  | len {t s a x} (shape : s.kids = [.leaf a,.leaf x]) (len : x.text = "len")
      (absent : (I).field (.owned t) "len" = none)
      (cell : indexedStep r s = some { measure := some .elements }) : SliceRun t [s]
  | range {t s a n ks more rest} (shape : s.kids = .leaf a :: .node n ks :: more)
      (empty : (indexedStep r s).bind StepRead.subscript = none)
      (unkeyed : (indexedStep r s).bind StepRead.key = none)
      (tail : hasNode s.kids "range_tail" = true)
      (next : SliceRun t rest) : SliceRun t (s :: rest)
  | element {t s a n ks more rest u} (shape : s.kids = .leaf a :: .node n ks :: more)
      (empty : (indexedStep r s).bind StepRead.subscript = none)
      (unkeyed : (indexedStep r s).bind StepRead.key = none)
      (tail : hasNode s.kids "range_tail" = false)
      (elem : (I).element (.owned t) = some u)
      (next : Prefixes u rest) : SliceRun t (s :: rest)
inductive PageCells : Ty → List Tree → Prop
  | count {t s a x} (shape : s.kids = [.leaf a,.leaf x]) (len : x.text = "len")
      (empty : indexedStep r s = some {}) : PageCells t [s]
  | sub {t s a n ks more rest} (shape : s.kids = .leaf a :: .node n ks :: more)
      (plain : hasNode s.kids "range_tail" = false)
      (cell : (indexedStep r s).bind StepRead.subscript = some ((I).cells.subscript t))
      (unkeyed : (indexedStep r s).bind StepRead.key = none)
      (next : PageRun t rest) : PageCells t (s :: rest)
inductive PageRun : Ty → List Tree → Prop
  | done (t) : PageRun t []
  | len {t s a x} (shape : s.kids = [.leaf a,.leaf x]) (len : x.text = "len")
      (cell : indexedStep r s = some { measure := some .elements }) : PageRun t [s]
  | range {t s a n ks more rest} (shape : s.kids = .leaf a :: .node n ks :: more)
      (cell : indexedStep r s = some {}) (tail : hasNode s.kids "range_tail" = true)
      (next : PageRun t rest) : PageRun t (s :: rest)
  | element {t s a n ks more rest u} (shape : s.kids = .leaf a :: .node n ks :: more)
      (cell : indexedStep r s = some {}) (tail : hasNode s.kids "range_tail" = false)
      (elem : (I).element (.owned t) = some u)
      (next : Prefixes u rest) : PageRun t (s :: rest)
end

end Kernel.ReadProgram.Laws

namespace Kernel.ReadProgram.Laws
variable {r : Parallel} {g : Given} {program : SourceProgram}
variable (read : readParallel g program = .ok r) (laws : SlotBounds r.input)
local notation "σ" => r.input.chapterSetting
local notation "p" => r.code.base.params
local notation "src" => r.built.source
include read

theorem sliceBracket {s : Tree} {a : Tok} {n : String} {ks more : List Tree}
    (shape : s.kids = .leaf a :: .node n ks :: more)
    (empty : (indexedStep r s).bind StepRead.subscript = none)
    (unkeyed : (indexedStep r s).bind StepRead.key = none) (t : MT) (last : Bool) :
    pageStep σ t s = false ∧ StepSelects p src σ t last s := by
  constructor
  · simp only [pageStep,wildStep,shape]
    split <;> rfl
  simp only [StepSelects,shape]
  exact ⟨fun _ h => by rw [(stepCells r read s).2.1,empty] at h; contradiction,
    fun _ h => by rw [keyCell r read s,unkeyed] at h; contradiction⟩

mutual
theorem prefixesSelect (laws : SlotBounds r.input) {t : MT} {xs : List Tree} (h : Prefixes r t xs) :
    StepsSelect p src σ t xs := by
  cases h with
  | done => exact True.intro
  | last plain cell =>
    erw [StepsSelect,ite_eq_right (by simp [plain])]
    exact ⟨prefixSelects r read laws cell _,fun _ => True.intro,fun _ ne => (ne rfl).elim⟩
  | range plain cell tail next =>
    erw [StepsSelect,ite_eq_right (by simp [plain])]
    exact ⟨prefixSelects r read laws cell _,fun _ => sliceRunSelect laws next,
      fun e => (Bool.false_ne_true (e.symm.trans tail)).elim⟩
  | part plain cell tail kind transition next =>
    erw [StepsSelect,ite_eq_right (by simp [plain])]
    refine ⟨prefixSelects r read laws cell _,fun e => (Bool.false_ne_true (tail.symm.trans e)).elim,?_⟩
    intro _ _ k eq
    cases Option.some.inj (kind.symm.trans eq)
    exact ⟨_,transition,prefixesSelect laws next⟩
  | page page absent empty next =>
    erw [StepsSelect,ite_eq_left page]
    exact ⟨absent,(stepCells r read _).1.trans empty,pageCellsSelect laws next⟩
termination_by xs.length
theorem sliceRunSelect (laws : SlotBounds r.input) {t : Ty} {xs : List Tree} (h : SliceRun r t xs) :
    StepsSelect p src σ (.owned t) xs := by
  cases h with
  | done => exact True.intro
  | @len _ s a x shape len absent cell =>
    have plain : pageStep σ (.owned t) s = false := by
      simp only [pageStep,wildStep,shape,len]
      split <;> rfl
    erw [StepsSelect,ite_eq_right (by simp [plain])]
    refine ⟨?_,fun _ => True.intro,fun _ ne => (ne rfl).elim⟩
    simp only [StepSelects,shape,len,(stepCells r read s).2.2,cell,Option.bind_some]
    exact ⟨absent,True.intro⟩
  | range shape empty unkeyed tail next =>
    have plain := (sliceBracket read shape empty unkeyed (.owned t) true).1
    erw [StepsSelect,ite_eq_right (by simp [plain])]
    exact ⟨(sliceBracket read shape empty unkeyed (.owned t) _).2,fun _ => sliceRunSelect laws next,fun e => (Bool.false_ne_true (e.symm.trans tail)).elim⟩
  | element shape empty unkeyed tail elem next =>
    have plain := (sliceBracket read shape empty unkeyed (.owned t) true).1
    erw [StepsSelect,ite_eq_right (by simp [plain])]
    refine ⟨(sliceBracket read shape empty unkeyed (.owned t) _).2,
      fun e => (Bool.false_ne_true (tail.symm.trans e)).elim,?_⟩
    intro _ _ k kind
    simp only [wildStep,shape] at kind
    split at kind <;> cases kind
    refine ⟨_,reachTy_of_path ?_,prefixesSelect laws next⟩
    change (r.input.element (.owned t)).bind (fun u => pathTy σ u []) = _
    rw [elem]; rfl
termination_by xs.length
theorem pageCellsSelect (laws : SlotBounds r.input) {t : Ty} {xs : List Tree} (h : PageCells r t xs) :
    PagesSelect p src σ (.owned t) xs := by
  cases h with
  | count shape len empty =>
    erw [PagesSelect,shape]
    refine ⟨len,rfl,(stepCells r read _).1.trans (by rw [empty]; rfl),?_⟩
    intro how e
    rw [(stepCells r read _).2.2,empty] at e
    cases e
  | sub shape plain cell unkeyed next =>
    erw [PagesSelect,shape]
    rw [shape] at plain
    refine ⟨⟨plain,(keyCell r read _).trans unkeyed⟩,?_,pageRunSelect laws next⟩
    intro sub got
    rw [(stepCells r read _).2.1,cell] at got
    cases got
    exact ⟨_,rfl,rfl⟩
termination_by xs.length
theorem pageRunSelect (laws : SlotBounds r.input) {t : Ty} {xs : List Tree} (h : PageRun r t xs) :
    PageSelects p src σ (.owned t) xs := by
  cases h with
  | done => exact True.intro
  | len shape len cell =>
    erw [PageSelects,shape]
    refine ⟨len,rfl,(stepCells r read _).1.trans (by rw [cell]; rfl),?_⟩
    intro how e
    rw [(stepCells r read _).2.2,cell] at e
    cases e; rfl
  | range shape cell tail next =>
    erw [PageSelects,shape]
    rw [shape] at tail
    exact ⟨⟨(stepCells r read _).2.1.trans (by rw [cell]; rfl),(keyCell r read _).trans (by rw [cell]; rfl)⟩,
      fun _ => pageRunSelect laws next,fun e => (Bool.false_ne_true (e.symm.trans tail)).elim⟩
  | element shape cell tail elem next =>
    erw [PageSelects,shape]
    rw [shape] at tail
    exact ⟨⟨(stepCells r read _).2.1.trans (by rw [cell]; rfl),(keyCell r read _).trans (by rw [cell]; rfl)⟩,
      fun e => (Bool.false_ne_true (tail.symm.trans e)).elim,fun _ => ⟨_,elem,prefixesSelect laws next⟩⟩
termination_by xs.length
end
end Kernel.ReadProgram.Laws

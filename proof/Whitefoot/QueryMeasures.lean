module

public import Whitefoot.QueryBase
public import Whitefoot.DescribeProof.LedBounds

/-! # Length and initialized page count of a translated base -/

@[expose] public section


namespace Kernel.ArrivalValues

variable {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {u : SValuation}
  {T : Type} {b : Body T} {j : Nat} {act : ActId} {val v : Valuation} {tc : TypeCells T}
  {ty : σ.Ty} {path : RPlace T} {t : Term}

/-- The type cells for the source's storage. As in ChapterInput.measureFacts,
the spelling of the base cannot affect the literal supplied by the type. -/
structure LengthCell (σ : StateSetting) (ty : σ.Ty) : Prop where
  fixed : ∀ t, fixedLen σ ty t = fixedLen σ ty (.name "")
  word : ∀ w n, σ.typed w ty = true → w.at? [Layout.len] = some (.int 64 false n) →
    σ.measure ty "len" w = some n

structure PageCell (σ : StateSetting) (ty : σ.Ty) (tc : TypeCells T) (tag : T) : Prop where
  positive : 0 < tc.pageSize tag
  pages : ∀ w (n : Nat), σ.typed w ty = true → w.at? [Layout.len] = some (.int 64 false n) →
    σ.measure ty MeasureCell.pageCount.name w = some (pageCount (tc.pageSize tag) n : Int)

/-- Physical contents of a storage descriptor, independent of how the
relation setting computes measures. -/
structure StorageWord (σ : StateSetting) (ty : σ.Ty) (s : Store) (p : Place) (w : Owned) (n : Nat) : Prop where
  held : s.get? p = some (.owned w)
  typed : σ.typed w ty = true
  len : w.at? [Layout.len] = some (.int 64 false n)

theorem StorageWord.word {s p w n} (h : StorageWord σ ty s p w n) : wordAt s p Layout.len = some n := by
  simp [wordAt, CallFill.below h.held, h.len]

inductive Extent (σ : StateSetting) (ty : σ.Ty) (s : Store) : Sel → Prop
  | storage {p w n} : StorageWord σ ty s p w n → Extent σ ty s (.one p)
  | range (base es) : fixedLen σ ty (.name "") = none → Extent σ ty s (.elems base es)

theorem measured {sel : Sel} (base : PathRead st a t ty sel) {m : String} {n : Nat}
    (measure : ∀ c, Located a.store c sel → c.measure σ.toRelSetting ty m = some n) :
    Operand st a (.measure t m) ∧ evalInt σ.toRelSetting (a.frameOf st) (.measure t m) = some n := by
  obtain ⟨c, read, loc⟩ := base.cursor
  refine ⟨⟨base.operand.now, base.operand.rooted⟩, ?_⟩
  simp only [evalInt, evalVal, read, measure c loc]
  rfl

theorem ownedMeasure {p w n} (base : PathRead st a t ty (.one p)) (word : StorageWord σ ty a.store p w n)
    {m : String} {k : Nat} (value : σ.measure ty m w = some k) :
    Operand st a (.measure t m) ∧ evalInt σ.toRelSetting (a.frameOf st) (.measure t m) = some k := by
  apply measured base
  intro c loc
  have hw := loc.valueAt word.held
  cases loc <;> simp only [Cursor.measure, hw] <;> exact value

theorem lengthValue (laws : StateLaws σ) (cell : LengthCell σ ty)
    {sel : Sel} (base : PathRead st a t ty sel) (extent : Extent σ ty a.store sel)
    (selected : concretize tc v a.store act path = some sel) :
    ∃ n, lenOf tc v a.store act path = some n ∧ Operand st a (lenTerm σ ty t) ∧
      evalInt σ.toRelSetting (a.frameOf st) (lenTerm σ ty t) = some (n : Int) := by
  unfold lenTerm
  rw [cell.fixed]
  cases extent with
  | range base' es variableLen =>
    refine ⟨es.length, by simp [lenOf, selected], ?_⟩
    rw [variableLen]
    apply measured base
    intro c loc
    cases loc
    rfl
  | @storage p w n word =>
    refine ⟨n, by simp [lenOf, selected, word.word], ?_⟩
    have long := cell.word w n word.typed word.len
    cases fixed : fixedLen σ ty (.name "") with
    | none => exact ownedMeasure base word long
    | some l =>
      let f : RelFrame σ.toRelSetting :=
        { entry := a.entry, now := a.store, history := a.history,
          roots := [⟨"", p.root, .owned w, ty⟩] }
      obtain ⟨bits, signed, rfl⟩ := LedAlike.fixed_length laws fixed (f := f) rfl (by decide)
        (by simp [evalVal, f, RelFrame.lookup]) long
      exact ⟨⟨trivial, trivial⟩, rfl⟩

theorem lengthComparison (pt : AtPoint st a u) (formation : Formation b j st a act val)
    {terms : Sym → Option Term} {op : Cmp} {off : Option Term} {k : Nat} (offset : OffsetValue st a off k)
    {base : Base tc b j st path ty} {sel : Sel} (visit : Visit base a act val sel)
    (cell : LengthCell σ ty) (extent : Extent σ ty a.store sel) {o : Obligation}
    (indices : PathOffsets b j st a val v terms base.rest)
    (tr : lenObligation σ op off (placeTerm b j st path terms) = some o)
    {answer : Prop} (transfer : ∀ n : Nat, lenOf tc v a.store act path = some n →
      op.eval k n = true → answer) : Checked st a u o answer := by
  cases off with
  | none => simp [lenObligation] at tr
  | some off =>
    cases hp : placeTerm b j st path terms with
    | none => simp [hp, lenObligation] at tr
    | some pair =>
      obtain ⟨term, ot⟩ := pair
      obtain ⟨rfl, read, selected⟩ := Base.read pt.cover formation visit indices hp
      simp only [hp, lenObligation, Option.some.injEq] at tr
      subst o
      obtain ⟨n, len, value⟩ := lengthValue pt.laws cell read extent selected
      exact comparison pt (offset _ rfl) value (transfer n len)

theorem pageComparison (pt : AtPoint st a u) (formation : Formation b j st a act val)
    {terms : Sym → Option Term} {i : Sym} {off : Option Term} (offset : OffsetValue st a off (v i))
    {base : Base tc b j st path ty} {p w n} (visit : Visit base a act val (.one p))
    {tag : T} (cell : PageCell σ ty tc tag) (word : StorageWord σ ty a.store p w n) {o : Obligation}
    (indices : PathOffsets b j st a val v terms base.rest)
    (tr : pageCountObligation σ off (placeTerm b j st path terms) = some o) :
    Checked st a u o ((Query.ltPageCount tag i path).holds tc v a.store act = true) := by
  cases off with
  | none => simp [pageCountObligation] at tr
  | some off =>
    cases hp : placeTerm b j st path terms with
    | none => simp [hp, pageCountObligation] at tr
    | some pair =>
      obtain ⟨term, ot⟩ := pair
      obtain ⟨rfl, read, selected⟩ := Base.read pt.cover formation visit indices hp
      simp only [hp, pageCountObligation] at tr
      split at tr
      · cases tr
        refine comparison pt (offset _ rfl) (ownedMeasure read word (cell.pages w n word.typed word.len)) ?_
        intro lt
        simpa [Query.holds, selected, Sel.pageBound, cell.positive, word.word, Cmp.eval] using lt
      · cases tr

end Kernel.ArrivalValues

import Whitefoot.DescribeProof.Expressions.RowLists

/-! # Where the operations of a code's lists stand [STATE-3, OP-17] -/

namespace Kernel.DescribeProof.RowBlocks

/-- An operation anywhere in a list the code takes is of an expression the
point's row evaluates, or of a counted binder's step. -/
example {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
    {settled : List (SPt × HeaderInfo)} {sig : EntrySig σ} (entry : sp.entry f = some sig)
    {t : SPt × Into σ SPt} (mem : t ∈ (buildFn prm sp src f settled).table)
    {x : SPt × List (Act σ)} (listed : x ∈ ListedActs.listsOf t.2) :
    Laid (Evaluates prm sp src (PointReads prm sp src f { fn := x.1.fn, pos := x.1.pos, phase := x.1.phase })) x.2 :=
  ((part_lists entry).1 t mem x listed).laid

/-- A list that is an operation alone is no list of blocks where nothing is evaluated. -/
example {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {name r : String}
    {args : List String} {ty : σ.Ty} (no : sp.litTy (.int 64 false 1) = none) :
    ∀ xs, Laid (Evaluates prm sp src fun _ _ => False) xs → Act.row (σ := σ) name r args ty ∉ xs := by
  intro xs laid mem
  induction laid with
  | free h => cases h _ mem
  | row h =>
    rcases h with ⟨_, _, _, _, _, bad, _⟩ | ⟨_, _, _, _, _, lit, _⟩
    · exact bad
    · rw [no] at lit
      cases lit
  | append _ _ ih ih' => exact (List.mem_append.1 mem).elim ih ih'

end Kernel.DescribeProof.RowBlocks

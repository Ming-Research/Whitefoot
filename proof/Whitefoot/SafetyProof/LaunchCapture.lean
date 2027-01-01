module

public import Whitefoot.SafetyProof.LaunchValues

@[expose] public section


namespace Kernel.MemberEntry
open CallProof

variable {Ty : Type}

/-- Recover the value captured by a source binding, including the
selection's own base when there are no element addresses to compare.
A summarized location supplies only the cover checked by locHolds. -/
theorem capturedValue {tc : TypeCells Ty} {val : Valuation} {s : Store} {act : ActId}
    {b : RefCapture Ty} {ts : List Place} {v : Held}
    (targets : v.targets = some ts) (matched : b.matchesRecord tc val s act ts v.support = true) :
    ∃ now sel reads, b.formed = some (now,sel,reads) ∧ v = sel.capture b.selectors ∧
      ∃ l ∈ b.targets, locHolds tc val (formationStore s now act l.known.root) act l ts v.base = true := by
  cases eq : b.formed with
  | none => simp [RefCapture.matchesRecord, eq] at matched
  | some data =>
    obtain ⟨now, sel, reads⟩ := data
    simp only [RefCapture.matchesRecord, eq] at matched
    obtain ⟨both, same⟩ := Bool.and_eq_true_iff.mp matched
    obtain ⟨held, keys⟩ := Bool.and_eq_true_iff.mp both
    refine ⟨now, sel, reads, rfl, ?_, List.any_eq_true.mp held⟩
    clear held
    cases v <;> cases sel <;>
      simp [Held.targets, Held.support, Held.base, Held.selectors, Sel.capture] at targets keys same ⊢ <;>
      grind

variable {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Entries}
  {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}

variable {R : Reader} {w : Witness R} {src : SourceProgram}

/-- Recover the forming row, the begin of an atomic statement or the actual
entry argument from the public result, keeping both original and copied
selections. -/
theorem installedCapture {start : EntryStart} {received : start.Formed}
    {run : RunTo (R.started src start received) env ms p}
    {L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k}
    (values : BirthValues w src start received run L)
    {prior rest : List (String × Held)} {x : String} {v : Held}
    {c : Ctx R.BodyTy} {a : AState R.BodyTy} {place : RPlace R.BodyTy}
    (saved : g.point.refs = prior ++ (x,v)::rest) (last : x ∉ rest.map Prod.fst)
    (use : Uses w src (es[k.index]'L.index).1 c a place x) :
    ∃ root i ts n r bound first state,
      ReadAt (R.started src start received) env ms j st g x v n r ∧
      Copies (R.started src start received) env ms root x v ts i bound n r ∧
      Selected root ts v.support i (ms (j+1)).trace ∧
      (ms (j+1)).store.root? (.binding (y,0) x) = some v ∧
      (∃ d, Selected (.binding (y,0) x) ts v.support d (ms (j+1)).trace) ∧
      ((Formation w src (R.started src start received) env ms bound root v ts i first state ∧
        ∃ now sel reads, ∃ b : RefCapture R.BodyTy, b.name = first.name ∧ b.targets = first.targets ∧
          b.formed = some (now,sel,reads) ∧ v = sel.capture b.selectors ∧
          (ms (j+1)).store.root? (.binding (y,0) x) = some (sel.capture b.selectors)) ∨
       Opening w src (R.started src start received) env ms bound root v ts i first state ∨
       (Parameter w src (R.started src start received) env ms bound root v ts i first state ∧
        ∃ step entry act args t s o prior rest, step ≤ bound ∧
          ParameterSite (R.started src start received) env ms step entry act args t s o ∧
          args = prior ++ (first.name,v)::rest ∧ root = .binding act first.name ∧
          (ms step).store.root? root = some v ∧ lastBind (ms step).trace root = some (i,ts,v.support) ∧
          AtArgument (ms step) t s o act prior first.name v rest ts)) := by
  obtain ⟨root,i,ts,targets,path,old,installed,fresh⟩ := values.reference x v prior rest saved last c a place use
  obtain ⟨n,r,bound,first,state,read,chain,source⟩ := path
  refine ⟨root,i,ts,n,r,bound,first,state,read,chain,old,installed,fresh,?_⟩
  rcases source with form | opened | param
  · left
    refine ⟨form,?_⟩
    obtain ⟨n₀,st₀,fr,ctx,input,evs,_,_,store,rows,ctl,_,_,_,record,e,_,_,_,records⟩ := form
    obtain ⟨matched,left,ev,right,d,b,_,_,_,_,_,slot,name,locs,eq⟩ := records
    rw [eq, ← name] at record
    have hit := matchAt matched record slot
    obtain ⟨now,sel,reads,atSlot,value,_⟩ := capturedValue targets hit
    exact ⟨now,sel,reads,b,name,locs,atSlot,value,installed.trans (congrArg some value)⟩
  · exact .inr (.inl opened)
  · exact .inr (.inr ⟨param,param.received⟩)

/-- A matching operation is consumed by the same edit list as the
physical event. The result retains the selected location, its bound
and the original selection after that event. -/
theorem rangeAtWindow {c ctx : Ctx R.BodyTy} {a mid b : AState R.BodyTy}
    {x : RPlace R.BodyTy} {ty : R.BodyTy} {xl : Loc R.BodyTy} {h : Holder R.BodyTy}
    {change : WindowChange} {root : Root} {i : Nat} {t : History} {e : Event}
    {support : RefSupport} {ts : List Place} {s : Store} {act : ActId} {val : Valuation} {tests}
    (prev : Selected root ts support i t)
    (steps : RowEditEvents.Steps c a b tests)
    (action : ActionMatches w src code env ms j t.size e c a b h tests root ts support)
    (operation : WindowAt w src code env ms j ts support t.size e ctx mid x ty change xl val s act)
    (ok : h.invalid = none) (mem : h ∈ b.holders) :
    Selected root ts support i (t.push e) ∧ tests ≠ [] ∧
    (change = .removes → ctx.body.rowCalls.contains ctx.node = false) ∧
    ∃ l ∈ h.targets, locHolds ctx.tc val s act l ts support.base = true ∧
      windowBounds mid xl l ≠ [] ∧ ∀ q ∈ windowBounds mid xl l, ctx.after q = true := by
  obtain ⟨_, front, back, eq, _, transfer, l, target, held, overlap, deeper⟩ :=
    action.windows _ _ _ _ _ _ _ _ _ operation
  refine ⟨(prev.advance steps ok mem action).2, ?_, ?_, l, target, held, ?_⟩
  · rw [eq]
    exact fun empty => transfer.nonempty (List.append_eq_nil_iff.mp empty).2
  · rintro rfl
    exact Bool.eq_false_iff.mpr fun direct => transfer.noDirect direct ok mem
  · obtain ⟨resolved, _, _, _, rest⟩ := transfer
    exact postBounds ok (rest.survive ok mem).1 resolved target
      (Bool.and_eq_true_iff.mpr ⟨overlap,deeper⟩)

#print axioms capturedValue
#print axioms installedCapture
#print axioms rangeAtWindow

end Kernel.MemberEntry

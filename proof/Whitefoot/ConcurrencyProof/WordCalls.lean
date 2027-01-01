module

public import Whitefoot.ConcurrencyProof.WordInputs
public import Whitefoot.SourceCellHandles
public import Whitefoot.CallProof.MemberLayer

/-! # What remains after locating the operands of decision operations

The creation check persists even if the word has never been read.
Keep it separate from the argument for the origin of a read or claim.
-/

@[expose] public section


namespace Kernel.WordOrigins

open RootChanges

variable {C P Q T : Type} [Code C P] {c : C} {env : Env} {J : Judges Q}
  {V : Views Q} {m last : Machine P} {tc : TypeCells T} {rootTy : Machine P → Root → Option T}

/-- Read the occupied paths at each turn from the creation history. -/
theorem siteHistory {code : Started SiteCode} {last : Machine SourcePt}
    {decl : Machine SourcePt → Root → Option T} {track : Machine SourcePt → CreationList T → Prop}
    {initial : CreationList T} (rows : RowsStayLocalIn code env last)
    (counted : ∀ u v src, StepOn code env last u v src → HandlesCountedIn u)
    (facts : ActualRowHandleFacts code env last)
    (first : CreationTypesAt (Machine.start code) initial)
    (history : CreationHistory code env last track initial)
    (roots : ∀ u v src, StepOn code env last u v src →
      ∀ H, track u H → CreationTypesAt u H → HandleOrigin.RootEvidence tc decl u H) :
    History code env last tc decl := by
  refine ⟨siteCode_handlesNotMade facts, rows, siteCode_guardsNameNoWord code.code, counted, ?_⟩
  intro u v src on
  obtain ⟨H, tracked, types⟩ := history.before first on.before (.step _ _ _ _ on.step on.after)
  exact ⟨H, types, roots _ _ _ on H tracked types⟩

/-- The local facts at the end of one step from a machine with no race. The
handles are counted only at the machines before that end. -/
theorem WordInputs.historyAt {T Q : Type} {code : Started SiteCode} {env : Env} {J : Judges Q}
    {views : SourcePt → SiteView Q} {tc : TypeCells T} (I : WordInputs code env J views tc)
    {m n : Machine SourcePt} {src : StepSource} (past : Reaches code env (Machine.start code) m)
    (free : ¬ Race m.trace) (step : stepAt code env m src = some n) (places : RowsStayLocalIn code env n)
    (counted : ∀ u v s, StepOn code env n u v s → HandlesCountedIn u) :
    ∃ rootTy track initial node, TypeNodes tc J node ∧ Registry code env n tc rootTy track initial ∧
      History code env n tc rootTy ∧ Regions code env J (viewsAt code views n) n tc rootTy ∧
      MembersExport code env n tc track J (viewsAt code views n) node := by
  obtain ⟨rootTy, track, initial, node, nodes, facts⟩ := I.local_
  obtain ⟨R, regions, exports⟩ := facts m n src past free step
  exact ⟨rootTy, track, initial, node, nodes, R,
    siteHistory places counted (I.handles m n src past free step) R.first R.history
      (fun a _ _ on H tracked types =>
        (R.roots a ⟨on.before, .step _ _ _ _ on.step on.after⟩ H tracked types).1),
    regions, exports⟩

/-- Only the launch projection is needed for permission. -/
theorem silentOfTaken {den : Denotes Q} {y : StrandId} {k : MemberKey}
    (start : Reaches c env (Machine.start c) last) (fits : LaunchesFitIn c J V den env last)
    (choice : PermittedChoice J V env) (member : (y,k) ∈ last.members) (taken : k.taken = true) :
    J.reachesWord ((V k.origin k.site).member k.index).calls = false := by
  obtain ⟨b, launch, starts, _⟩ := LaunchAccesses.sharedLaunch start member member taken taken rfl rfl
  obtain ⟨before, present, run, pending, ⟨fs, frames⟩, ⟨evs, row⟩, yes, step, rest⟩ := launch
  have fit := (fits b.before b.starter b.frame fs b.store evs b.entries b.cells b.next
    ⟨before, .step _ _ _ (.strand b.starter.id) step rest⟩
    (List.mem_of_find?_eq_some present) run pending frames row).1
  rw [yes] at fit
  have free := SiteView.unbarred _ J fit (choice _ _ yes) starts.2.2.2.1
  rw [starts.2.1, starts.1]
  exact (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp
    (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp free).1).1).1).2

/-- A one-word cell that a taken member accesses is one it created. Word
calls are not assumed to be told, and no cover of writes is used. -/
theorem wordOriginAt {code : Started SiteCode} {ms : Nat → Machine SourcePt} {p t n : Nat}
    {a : Access} {s : StrandId} {x : ActId} {den : Denotes Q}
    {decl : Machine SourcePt → Root → Option T}
    (run : RunTo code env ms p) (fits : LaunchesFitIn code J V den env (ms p))
    (choice : PermittedChoice J V env) (history : History code env (ms p) tc decl)
    (regions : Regions code env J V (ms p) tc decl)
    (lt : t < p) (made : MadeAt ms t n s x a) : CallProof.WordOriginAt code env ms p t s a := by
  intro j st g xs cs pc y k L _ _ below o root shared
  have reach := run.started (Nat.le_refl p)
  have member : (y, k) ∈ (ms p).members :=
    MemberWords.membersAlong (run.reaches L.begins.lt (Nat.le_refl p)) (run.started L.begins.lt) _ L.begins.listed
  have silent := silentOfTaken reach fits choice member L.begins.taken
  obtain ⟨_, region⟩ := regions y k member silent
  obtain ⟨i, e, event, kind, strand⟩ := CallProof.turn_of_made made
  have seen := event.endpoint run lt
  have owner := (StrandTrace.logged reach).homes i e seen (fun _ h => by rw [kind] at h; cases h)
  have mem : e ∈ (ms p).trace.toList :=
    List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact seen : (ms p).trace.toList[i]? = some e)
  exact (region.access history silent ⟨reach, .refl _⟩ mem kind
    (ov_prefix_trans (strand.symm ▸ below) owner.under) root shared).1

/-- The remaining condition on the store, strands and results.
The object can be dead and the trace need contain no access. -/
def PrivateCreations (J : Judges Q) (V : Views Q) (m : Machine P) : Prop :=
  ∀ y k, (y,k) ∈ m.members → J.reachesWord ((V k.origin k.site).member k.index).calls = false →
    ∀ o, KindIs m o .word → y <+: o.1 → m.privateWord y (.word o) = true

theorem creation_origin {e : Event} {o : ObjId} (reach : Reaches c env (Machine.start c) m)
    (mem : e ∈ m.trace.toList) (kind : e.kind = .create o) : o.1 = e.origin := by
  obtain ⟨i, hit⟩ := List.mem_iff_getElem?.mp mem
  rw [Array.getElem?_toList] at hit
  by_cases early : i < (Machine.start c : Machine P).trace.size
  · obtain ⟨_, org, _, ⟨_, _, _, k | k⟩ | ⟨_, _, _, _, _, k⟩⟩ :=
      Machine.start_event (HandlePlaces.start_mem reach early hit) <;> rw [kind] at k <;> cases k
    exact org.symm
  obtain ⟨_, _, _, on, fresh, seen⟩ := HandlePlaces.locate reach i e (Nat.le_of_not_lt early) hit
  exact created on (StrandTrace.mem_events fresh seen) kind

/-- With the operands located, the check holds once every created cell is
private. The endpoint fixes the views at each cut, for ordered members too. -/
theorem calls_of_private (history : History c env last tc rootTy)
    (regions : Regions c env J V last tc rootTy) (path : PassesThrough c env last m)
    (priv : PrivateCreations J V m) : wordCallsIn J V m = true := by
  refine List.all_eq_true.mpr fun e mem => ?_
  have visible (r : Root) (find : ∀ y k, (y,k) ∈ m.members → y <+: e.origin →
      J.reachesWord ((V k.origin k.site).member k.index).calls = false →
      ∃ o, r = .word o ∧ KindIs m o .word ∧ y <+: o.1) :
      (m.members.all fun (y,k) => !y.isPrefixOf e.origin || m.privateWord y r ||
        J.reachesWord ((V k.origin k.site).member k.index).calls) = true := by
    refine List.all_eq_true.mpr ?_
    rintro ⟨y,k⟩ member
    by_cases pre : y.isPrefixOf e.origin = true
    · cases h : J.reachesWord ((V k.origin k.site).member k.index).calls with
      | true => simp [h]
      | false =>
        obtain ⟨o, rfl, word, under⟩ := find y k member (List.isPrefixOf_iff_prefix.mp pre) h
        simp [priv y k member h o word under]
    · simp [pre]
  cases kind : e.kind with
  | create o =>
    cases test : (m.obj? o).any (·.kind == .word) with
    | false => simp [test]
    | true =>
      obtain ⟨ob, found, eq⟩ := (Option.any_eq_true _ _).mp test
      simp only [test, Bool.not_true, Bool.false_or]
      exact visible _ fun _ _ _ under _ =>
        ⟨o, rfl, ⟨ob, found, eq_of_beq eq⟩, by rw [creation_origin path.1 mem kind]; exact under⟩
  | access a =>
    cases shared : a.shared with
    | false => simp [shared]
    | true =>
      simp only [shared, Bool.not_true, Bool.false_or]
      apply visible
      intro y k member under silent
      obtain ⟨_, region⟩ := regions y k (MemberWords.membersAlong path.2 path.1 _ member) silent
      obtain ⟨o, root⟩ : ∃ o, a.place.root = .word o := by
        cases eq : a.place.root <;> simp [Access.shared, eq] at shared ⊢
      obtain ⟨own, word⟩ := region.access history silent path mem kind under root shared
      rw [root] at own
      exact ⟨o, root, word, List.isPrefixOf_iff_prefix.mp own⟩
  | _ => rfl

#print axioms wordOriginAt
#print axioms calls_of_private

end Kernel.WordOrigins

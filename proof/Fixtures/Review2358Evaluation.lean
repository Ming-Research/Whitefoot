import Whitefoot.SafetyProof.SourceFirst

namespace Probe.Review2358
open Kernel Kernel.MemberEntry

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {permits : HostPermits} {m b : Machine SourcePt} {y : StrandId} {k : MemberKey}
    {w : Witness R}

private theorem fitsOfPut {s t : Store} {p : Place} {v : Held} (put : s.put p (some v) = some t) :
    FitsWrite s p v := by
  cases v with
  | owned => exact StorePut.putPacks put
  | ref | range =>
    change p.path = []
    cases eq : p.path with
    | nil => rfl
    | cons => simp [Store.put, eq] at put

private theorem operandsOfRun {st : Strand SourcePt} {f : Frame SourcePt}
    {row : Row SourcePt} {s t : Store} {acc evs : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow st.reach row s acc = .ok t evs ctl)
    (more : ∀ c, row ≠ .finish c) : CutOperands R src st f s row := by
  cases row with
  | outside => rw [execRow] at ran; cases ran
  | finish => exact (more _ rfl).elim
  | read | consume =>
    rw [execRow] at ran
    split at ran
    · exact ⟨⟨_, by assumption⟩, (Bool.and_eq_true_iff.mp (by assumption : Access.defined _ _ _ = true)).2⟩
    · cases ran
  | write =>
    rw [execRow] at ran
    split at ran
    · exact ⟨by assumption, fitsOfPut (by assumption)⟩
    · cases ran
  | claim =>
    rw [execRow] at ran
    split at ran
    · rename_i old hd get
      refine ⟨(Bool.and_eq_true_iff.mp hd).2, old, get, ?_⟩
      intro v eq
      rw [eq] at ran
      simp only at ran
      split at ran
      · rename_i t put
        exact fitsOfPut put
      · cases ran
    · cases ran

/-- At any installed first cut, evaluating all the non-finish cuts
    amounts exactly to requiring success of the installed row. -/
theorem atCutIff {row : Row SourcePt} (c : FirstCut w src start received env m b y k row) :
    PrefixEvaluation w src start received env m b y k ↔
    ∃ t evs ctl, execRow c.child.reach (Code.rowAt (R.started src start received) c.f.point c.f.act)
      b.store [] = .ok t evs ctl := by
  constructor
  · intro h
    suffices RowReady c.child.reach (Code.rowAt (R.started src start received) c.f.point c.f.act)
        b.store by
      obtain ⟨t, evs, ctl, _, ok⟩ := runReady this
      exact ⟨t, evs, ctl, ok⟩
    intro r s acc path
    have test := h r ⟨c.ms,c.p,c.j,c.run,c.last,c.post,c.st,c.g,c.es,c.cs,c.q,
      c.launch,c.batch,c.layers,c.edge,c.values,c.answer,c.child,c.f,c.lookup,c.frames,s,acc,path⟩
    cases r with
    | finish => trivial
    | outside => exact (test (by intro ctl he; cases he)).elim
    | read =>
      obtain ⟨⟨_,got⟩,allow⟩ := test (by intro ctl he; cases he)
      exact (c.edge.readAt path got allow).1
    | consume =>
      obtain ⟨⟨_,got⟩,allow⟩ := test (by intro ctl he; cases he)
      exact c.edge.consumeAt path got allow
    | write =>
      obtain ⟨ok,fit⟩ := test (by intro ctl he; cases he)
      exact ReadyAt.write ok fit
    | claim =>
      obtain ⟨allow,_,got,fit⟩ := test (by intro ctl he; cases he)
      exact c.edge.claimAt path got allow fit
  · rintro ⟨t,evs,ctl,ok⟩ r d more
    have st := Option.some.inj (c.lookup.symm.trans d.lookup)
    have fr := c.frames
    rw [st, d.frames] at fr
    rw [st, (List.cons.inj fr).1.symm, CutRow.path_runs d.path] at ok
    exact operandsOfRun ok more

/-- The launch data in the final theorem already gives such a cut. -/
theorem installed (prepare : LaunchPreparation w src start received env m b y k)
    (accepted : R.Accepts src) (base : R.TrustedBase permits src env start)
    (names : ReaderNames (R.code src).base.params (R.code src).base.source)
    (past : PrefixInduction.Before (R.started src start received) env (fun u => ¬ Race u.trace ∧ Prior u) m)
    (birth : MemberStart (R.started src start received) env m y k b)
    (proved : (R.judges src).obligations
      ((viewsAt (R.started src start received) (R.views src) m k.origin k.site).member k.index) = .proved) :
    ∃ row, Nonempty (FirstCut w src start received env m b y k row) := by
  obtain ⟨u,s,edge⟩ := (sourceBirth w accepted base names past birth).2.launch
  obtain ⟨ms,p,j,run,last,lt,cut,post⟩ := edge.history
  subst u
  obtain ⟨layers,st,g,es,cs,q,id,L,batch⟩ := edge.indexed ms p j run last lt rfl post
  have values := launchValues w accepted base run L (prepare ms p j run last post st g es cs q L batch layers)
  obtain ⟨child,f,lookup,_,_,_,_,_,frames,_⟩ := edge.entry.ready
  exact ⟨_, ⟨⟨ms,p,j,run,last,post,st,g,es,cs,q,L,batch,layers,by rw [id]; exact edge,
    values,proved,child,f,lookup,frames,b.store,[],.entry⟩⟩⟩

end Probe.Review2358

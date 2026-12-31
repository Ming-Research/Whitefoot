module

public import Whitefoot.ReadyArrivals

/-! # The call or start that creates an activation (part L8) -/

@[expose] public section


namespace Kernel.DescribeProof

variable {C P : Type} [Code C P]

/-- Strand `s` runs the row of its frame `f` at the machine `m`, which leaves
`store`, records `events` and ends in `ctl`. -/
structure RanRow (c : C) (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (callers : List (Frame P))
    (store : Store) (events : List RowEvent) (ctl : Control P) : Prop where
  ready : Ready m s f
  found : m.strand? s = some st
  frames : st.frames = f :: callers
  ran : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store events ctl

/-- The step from `m` to `m'` starts the activation of the frame `g` of the
strand `s`: a call of that strand, or a start of another. The store is the
row's with the arguments bound in the new activation, where each reference among
them is valid. -/
inductive Began (c : C) (m m' : Machine P) : StrandId → Frame P → Prop
  | call {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store}
      {events : List RowEvent} {entry resume : P} {args : List (String × Held)} {dests : List Place}
      (row : RanRow c m s st f callers store events (.call entry args dests resume))
      (stored : m'.store = bindArgs store (f.origin, (m.counts f.origin).acts) args)
      (valid : m.record = true → ∀ x v ts, (x, v) ∈ args → v.targets = some ts →
        refValid m'.trace (.binding (f.origin, (m.counts f.origin).acts) x) = true) :
      Began c m m' s { point := entry, act := (f.origin, (m.counts f.origin).acts), dests, origin := f.origin }
  | start {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store}
      {events : List RowEvent} {entry next : P} {args : List (String × Held)} {dest : Option Place}
      {walk : Option (Owned → List ObjId)}
      (row : RanRow c m s st f callers store events (.start entry args dest next walk))
      (stored : m'.store = bindArgs store (f.origin ++ [(m.counts f.origin).started], 0) args)
      (valid : m.record = true → ∀ x v ts, (x, v) ∈ args → v.targets = some ts →
        refValid m'.trace (.binding (f.origin ++ [(m.counts f.origin).started], 0) x) = true) :
      Began c m m' (f.origin ++ [(m.counts f.origin).started])
        { point := entry, act := (f.origin ++ [(m.counts f.origin).started], 0),
          origin := f.origin ++ [(m.counts f.origin).started] }

end Kernel.DescribeProof

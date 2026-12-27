import Whitefoot.HandlePremises
import Whitefoot.PremiseFormsProof

/-!
# Forms that decide the premises on handles at one machine or step

`handlesNotMadeAt` (`HandlesNotMade`), `creationsListAt`
(`CreationsListHandles`), `viewsTellAt` (`ViewsTellHandles`) and
`launchCoveredAt` (`LaunchValuesCovered`), each over any code and the views
of `SitesOf`. Where a premise speaks of every value, a form judges what the
step has: an accumulated operation fails the first, and the second reads a
word's walk at the value the word is created with.
`Fixtures/HandlePremises.lean` runs them.
-/

namespace Kernel

variable {C P Q : Type} [Code C P]

/-- `Control.deliversNoHandle` decided. -/
def Control.deliversNoHandleB (env : Env) (m : Machine P) (o : StrandId) : Control P → Bool
  | .input _ _ => (env.inputs.inputValue o (m.counts o).inputs).handleList.isEmpty
  | .host _ _ false _ writes _ =>
    (env.inputs.hostOutcome o (m.counts o).hostCalls).handleList.isEmpty &&
      (writes.zip (env.inputs.hostWrites o (m.counts o).hostCalls)).all fun w => w.2.handleList.isEmpty
  | _ => true

/-- `Family.MakesNoHandle` of a mark; an operation fails it. -/
def Family.makesNoHandleB : Family → Bool
  | .op _ _ => false
  | .mark constant => constant.handles.isEmpty

/-- `HandlesNotMade` at the steps the strands of one machine may take. -/
def handlesNotMadeAt (c : C) (env : Env) (m : Machine P) : Bool :=
  m.strands.all fun st =>
    match st.mode with
    | .run =>
      match st.pending, st.frames with
      | [], f :: _ =>
        match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
        | .ok s' _ ctl =>
          let after := storeHandles s' ++ ctl.handles
          (after.all fun o => after.count o ≤ (storeHandles m.store).count o) &&
            ctl.deliversNoHandleB env m f.origin && ctl.cells.all (·.family.makesNoHandleB)
        | .stuck _ => true
      | _, _ => true
    | .joining _ cells _ => cells.all (·.family.makesNoHandleB)
    | .host k _ writes _ none =>
      (env.inputs.hostOutcome st.origin k).handleList.isEmpty &&
        (writes.zip (env.inputs.hostWrites st.origin k)).all fun w => w.2.handleList.isEmpty
    | _ => true

/-- `CreationsListHandles` of the objects of the start and at the steps the
strands of one machine may take, the walk listing the handles in the value's
own order. A word's walk is read at its initial value, which holds no handle. -/
def creationsListAt (c : C) (m : Machine P) : Bool :=
  ((Code.entryStart (P := P) c).objects.all fun x =>
    match x.kind with
    | .shared => true
    | .frozen => x.walk x.value == x.value.handles && !(Machine.start c : Machine P).holdsShared (.owned x.value)
    | .word => false) &&
  m.strands.all fun st =>
    match st.mode, st.pending, st.frames with
    | .run, [], f :: _ =>
      match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
      | .ok _ _ (.create .frozen walk v _ _) => walk v == v.handles && !m.holdsShared (.owned v)
      | .ok _ _ (.create .word walk v _ _) => v.handles.isEmpty && (walk v).isEmpty
      | _ => true
    | _, _, _ => true

/-- `CoversWrite` decided. -/
def coversWriteB (S : SitesOf Q) (k : MemberKey) (u : FootAccess Q) (a : Access) : Bool :=
  !u.own && u.use.writes && pathCoversB S k u a.place

/-- Whether no handle of a shared object is at a place that overlaps `p`: the
value `p` holds has none, and none is above `p`. -/
def noSharedOver (m : Machine P) (p : Place) : Bool :=
  !(m.store.get? p).any m.holdsShared &&
    (List.range p.path.length).all fun n =>
      match m.store.get? ⟨p.root, p.path.take n⟩ with
      | some (.owned (.handle o)) => !m.holdsShared (.owned (.handle o))
      | _ => true

/-- `ViewsTellHandles` at the step from `m₀` to `m₁`. -/
def viewsTellAt (J : Judges Q) (S : SitesOf Q) (m₀ m₁ : Machine P) : Bool :=
  m₀.members.all fun (y, k) => !k.taken ||
    (List.range m₁.trace.size).all fun i => decide (i < m₀.trace.size) ||
      match m₁.trace[i]? with
      | some e =>
        match e.kind with
        | .access a =>
          !y.isPrefixOf e.origin || !a.writes || m₁.objectReleaseAt i || ownRootB y a.place.root ||
            ((S.view k.origin k.site).member k.index).accesses.all fun u =>
              !coversWriteB S k u a || !(u.defines || !J.holdsHandle u.place) || noSharedOver m₀ a.place
        | _ => true
      | none => true

/-- `LaunchValuesCovered` at the steps the strands of one machine may take. -/
def launchCoveredAt (c : C) (env : Env) (J : Judges Q) (S : SitesOf Q) (m : Machine P) : Bool :=
  m.strands.all fun st =>
    match st.mode, st.pending, st.frames with
    | .run, [], f :: _ =>
      match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
      | .ok _ evs (.overlap members _ _) =>
        let site := (m.counts f.origin).sites
        !env.overlap f.origin site || (List.range members.length).all fun i =>
          match members[i]? with
          | some (_, args) => args.all fun arg => !m.holdsShared arg.2 ||
              (RowEvent.accesses evs).any fun a =>
                a.kind == .consume && (m.store.get? a.place).any m.holdsShared &&
                  ((S.view f.origin site).member i).accesses.any fun u =>
                    coversWriteB S { origin := f.origin, site, index := i, taken := true } u a &&
                      !u.defines && J.holdsHandle u.place
          | none => true
      | _ => true
    | _, _, _ => true

end Kernel

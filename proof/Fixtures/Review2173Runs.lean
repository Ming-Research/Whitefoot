import Fixtures.Review2173Reading
import Fixtures.EntrySelectors

namespace Review2173
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ProgramReader
local instance runTyEq : DecidableEq Ty := Ty.decEq

def pops := bundle "fn main(v: &u64, w: &Slots<u64, 2>) -> result: u64 reads(v), writes(w.last), writes(w.len) contract {
  requires w^.len == 2_u64;
} {
  let x = take_back(window: w);
  let y = take_back(window: w);
  return v^;
}
"

def keyEntry (trial : EntrySelectors.Trial) := Id.run do
  let a := R stale
  let some b := (a.bodies stale)[0]? | return none
  let args := boundArgs ["entries","keys"]
    [("entries", EntrySelectors.selection trial), ("keys", Held.ref (EntrySelectors.here
      (match trial with | .same => "keys" | _ => "spare")))]
  let s := { EntrySelectors.start trial with args }
  let m := a.startOf stale s
  let places := writeEntryPlaces m.store b s.act
  let placed := b.params.all fun (x,t,_) => (s.args.lookup x).any fun h =>
    startSelects (a.cells stale) [] s EntrySelectors.callerTy (fun _ => Ty.u8) b x t h
  return some (SafetyControls.entryChecked a stale s,placed,places.contains (EntrySelectors.here "keys"))

def library := Id.run do
  let p := libraryOnly
  let a := R p
  let mut m := a.startOf p {}
  for _ in [:8] do
    let some st := m.strand? [] | return none
    let some f := st.frames.head? | return none
    match stepStrand (a.code p) {} m [] with
    | .stop (.stuck why) =>
      let some fn := (a.layout p).supplied f.point | return none
      let some (sig,_,_) := a.declaration p fn | return none
      let ar := arrivalRead (a.setting p) (a.history p) referentBinding none [] f m
      return some (why == whyUnlinked, (a.layout p).entry fn == some f.point,
        SafetyControls.meetsChecked sig [] ar, m.ended.isNone, st.pending.isEmpty,
        match st.mode with | .run => true | _ => false)
    | _ =>
      let some next := stepBy (a.code p) {} m [] | return none
      m := next
  return none

def missing (p : SourceProgram) :=
  let r := project (inputs p none 64) p
  let (_,_,xs) := ParallelRuntime.walkPoints r
  (checksPass (R p) p,xs.map fun (x : SPos × Nat × Option (Nat × Nat × Nat × Bool × Bool) × Bool) =>
    (x, x.2.2.1.map fun (t : Nat × Nat × Nat × Bool × Bool) => r.proves 0 t.1 (.le (.at 0) (.at 0))))
#eval (observations pops, domain pops, (callRejections ((R pops).symbolic pops) ((R pops).derives pops)).length,
    [EntrySelectors.Trial.same,.other,.vacant].map keyEntry, library, [ParallelRuntime.flat,ParallelRuntime.inner].map missing)
end Review2173

namespace Review2173
open Kernel Kernel.ReadProgram ProgramReader
#guard (R pops).readable pops && !checksPass (R pops) pops &&
  (callRejections ((R pops).symbolic pops) ((R pops).derives pops)).length == 2
#guard [EntrySelectors.Trial.same,.other,.vacant].map keyEntry ==
  [some (true,true,true),some (true,true,false),some (true,true,false)]
#guard library == some (true,true,true,true,true,true)
#guard !(targetModes "Shared<u64>").1 && !(targetModes "SharedRead<u64>").1
end Review2173

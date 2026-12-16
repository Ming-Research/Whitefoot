import Whitefoot.Interface.Relations

/-! # PRE-1 entry places and the lifetime of a captured selection -/

namespace MapPlacesProbe
open Kernel

private def act : ActId := ([], 0)
private def object : ObjId := ([], 0)
private def base : Place := ⟨.state object, []⟩
private def entry : Place := ⟨base.root, [Layout.slots, 98]⟩
private def missing : Owned := .agg false 0 .nil

/-- T7 share-pos-map-entries-start-none-one-object, before the first write.
The initial capacity is zero. The guard and the row must each do just one read. -/
private def initial : Store :=
  let zero := Owned.int 64 false 0
  let empty := Owned.agg true 0 (.full zero (.full zero (.full zero (.full (.agg false 0 .nil) .nil))))
  { roots := [(base.root, .owned empty)], acts := [act] }

private def readMissing : Bool :=
  let r : Row Unit := .read entry fun v =>
    if v == .owned missing then .finish (.goto ()) else .outside "expected None"
  match execRow { holding := [object] } r initial [] with
  | .ok s [.access a none] (.goto ()) =>
    a.kind == .read && a.place == entry && s.roots == initial.roots
  | _ => false

#guard readMissing
#guard match evalTest [object] (.read entry fun v => .result (v == .owned missing)) initial [] with
  | .ok (true, [a]) => a.kind == .read && a.place == entry
  | _ => false

private def first := Place.binding act "keys"
private def second := Place.binding act "other"
private def captured (selector : Place) : Held := .range base [entry]

/-- The trace comes from the actual bindings. A write of the same key set
still ends the view selected through it, including a view with no elements. -/
private def stillValid (v : Held) (w : Place) : Bool :=
  let p := Place.binding act "selection"
  let row : Row Unit := .write p v (.write w (.owned .unit) (.finish (.goto ())))
  let st := initial.setRoot w.root (some (.owned .unit))
  match execRow {} row st [] with
  | .ok _ es _ => refValid ((es.map fun e => Event.mk [] e.toEvKind [] false).toArray) p.root
  | _ => false

#guard !(stillValid (captured first) first)
#guard stillValid (captured second) first
#guard stillValid (.ref entry) first
#guard !(stillValid (captured second) second)
#guard stillValid (captured first) second

end MapPlacesProbe

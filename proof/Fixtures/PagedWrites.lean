import Fixtures.LaunchedWrites

/-!
# A write through a page (REF-4, OP-15, EFF-5)

`w.pages[i][j]` selects a page and then a cell. The state's path has the page
selector and its position as two steps, and the paths of chapters 7 and 9 have
one step for both. Chapter 7 also reads the length of `w` at the selection, and
chapter 9 has to contribute it.
-/

namespace Kernel.ReadProgram.Fixtures.PagedWrites
open LaunchedWrites

local instance : DecidableEq Ty := Ty.decEq

def paged : SourceProgram := Declarations.extra "fn fill(cells: &Paged<u8>) -> result: unit writes(cells) contract {
  requires cells^.pages.len > 0_u64;
  requires cells^.pages[0_u64].len > 0_u64;
} {
  set cells^.pages[0_u64][0_u64] = 1_u8;
  return unit;
}"

/-- No page is selected here: the cell of an array in an array. -/
def nested : SourceProgram := Declarations.extra "fn fill(cells: &Array<Array<u8, 2>, 2>) -> result: unit writes(cells) {
  set cells^[0_u64][0_u64] = 1_u8;
  return unit;
}"

/-- Nor here: the selector is the name of a field. -/
def field : SourceProgram := Declarations.extra "struct Book {
  pages: Array<Array<u8, 2>, 2>;
}

fn fill(book: &Book) -> result: unit writes(book) {
  set book^.pages[0_u64][0_u64] = 1_u8;
  return unit;
}"

/-- Whether the program is read whole and chapter 9 contributes each access chapter 7 makes. -/
def accesses (p : SourceProgram) : Option Bool :=
  (readParallel (Review2428.choose p) p).toOption.map fun (r : Parallel) => r.unread.isEmpty &&
    letI := r.built.typeSys
    let pr := fun k j q => (r.calls.functions.fn? ((views r).name k)).any fun f =>
      ((r.calls.nodeStates ((views r).name k) j).withRow f.boundary).pr q
    accessesAgree r.calls.cells pr r.calls.points.bodies.prog r.calls.functions r.calls.nodeStates (views r)

#guard Review2428.faults nested == []
#guard Review2428.faults field == []

#guard accesses paged == some true
#guard accesses nested == some true
#guard accesses field == some true

-- Each program has such a write, and the chapters list it.
#guard (acts paged).any fun xs => xs.any (!·.isEmpty) && xs.all (listed true)
#guard (acts nested).any fun xs => xs.any (!·.isEmpty) && xs.all (listed true)
#guard (acts field).any fun xs => xs.any (!·.isEmpty) && xs.all (listed true)

private def at_ (own known : List RStep) (whole : Bool) : Bool :=
  CodePath.isAt ⟨.refParam "w", own⟩ known whole

-- The page step is the selector and its position, and nothing else.
#guard at_ [.page "i", .index "j"] [.field "pages", .index "0", .index "1"] true
#guard !at_ [.page "i"] [.field "pages", .index "0", .index "1"] true
#guard !at_ [.page "i", .index "j"] [.field "pages", .index "0"] true
#guard at_ [.page "i", .index "j"] [.field "pages", .index "0"] false
#guard !at_ [.page "i", .index "j"] [.field "cells", .index "0", .index "1"] true
#guard !at_ [.page "i", .index "j"] [.field "pages", .measure "len"] false

-- A selection reads the length of each window on its way that has pages.
#guard pagesRead [.field "a", .page "i", .index "j"] == [[.field "a", .measure "len"]]
#guard pagesRead [.field "pages", .index "i"] == []

end Kernel.ReadProgram.Fixtures.PagedWrites

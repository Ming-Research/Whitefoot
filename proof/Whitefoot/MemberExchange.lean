module

public import Whitefoot.MemberRows
public import Whitefoot.RootNames

/-!
# The names of a member's store in the activation that reached its site

`exchange` is used by the statements about members as well as by the proof that a
member's row runs as the site's does (`RowsAlong.lean`).
-/

@[expose] public section

namespace Kernel

namespace MemberAt

variable (w : MemberAt) (own : ActId)

/-- The names a store has as the activation that reached the site: each
binding the member names is exchanged with that activation's of its name. -/
def exchange : Root → Root := swapOwner w.base (w.home own)

end MemberAt

end Kernel

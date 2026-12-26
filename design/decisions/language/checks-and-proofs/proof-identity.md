# Proof identity

When two spellings of a place, a value or a comparison are one for the checker.

### decision exact-reference-path-identity
A place reached through a reference is the place the reference's path names, so a read through it is the read of that root's version along that path.
- replaced: identifying every place by its spelling alone was on main; the owner changed it, because a guard read through a reference variable proved nothing about a call through it once growth or an append loop killed the equalities linking the spellings.
- replaced: a place through a rebound reference identified by its spelling was on main; the owner changed it, because a reference's value is its path, or its paths each under a condition, so a rebound one names its places as any other does.

### decision page-selector-identity
A borrowed page keeps the length it had at its formation, and a direct page selection reads the page's current length.
- rejected: an agent proposed fresh identities for direct page reads, or no equality at formation; the owner rejected it, because a direct page selection reads the current extent each time, with writes to the owner's length killing its facts.
- rejected: an agent proposed identifying borrowed extents across formations; the owner rejected it, because a borrowed page captures its extent at formation and keeps it across a later append.

### decision both-orders-of-a-product-are-one-value
An exact multiplication of the same two values in either order is one value, and no other operation's operands may change places.
- replaced: counting the two orders as two values in the draft was on main; the owner changed it, because a proof may then name either product, and arms that compute one order each still give the step its product.
- rejected: an agent proposed that only a scaled step know the two results equal; the owner rejected it, because the step would hold a fact nobody wrote and arms that compute one order each would still prove nothing.
- rejected: an agent proposed that a scaled step use the product with the multiplicity first; the owner rejected it, because an unrelated multiplication elsewhere could make a proof that names the other product fail.

### decision an-equality-is-one-in-either-order
Two equalities, or two disequalities, that differ only in the order of their sides are one comparison, so a certificate that states both repeats a step and is rejected.
- replaced: counting the two orders as two steps was on main; the overseer changed it for the owner, because `a < b` and `b > a` are one step already, and one fact should not be written twice in either spelling.

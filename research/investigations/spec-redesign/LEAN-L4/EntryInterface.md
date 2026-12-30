# The entry interface

- the entry's arguments are what a caller of its function establishes
  (`EntryRealized`): they fit the declared types, the places its row writes
  are apart from what the other arguments reach and are no named constant's,
  and each object of the start is a shared one with the walk of its state's
  type. [S5-PREMISES/1824.md](../S5-PREMISES/1824.md) says who gives each part.
  `NodeMap.caller` and `NodeMap.object` give the types of the caller's
  bindings and of those objects, which no body declares. Objects of the other
  kinds are left out because this part speaks of none: `controlMatches` lets a
  run create shared objects only, `ExitFacts.accessible` is false of a frozen
  object's root and of a word, and `stackRootTy` types neither. The caller's
  bindings belong to activation 0 and the entry then runs in activation 1, so
  that a reference selects only an older activation's bindings, as after any
  call. A changed order of ages would change what `accessible` and `RootBelow`
  say in merged statements, and a kind of root for the caller's storage would
  change every proof that takes a root by cases;
- the entry returns its results in declaration order. The build interprets
  them [BUILD-1]. Each handle in the results counts toward the
  [terminal balance](../S5-PREMISES/2017.md), including repeated occurrences
  for one object.

import Whitefoot.ConcurrencyLemmas

/-! # The starter's words after the last child (#1639)

The shared statement is `JoinWordsAgree` in `ConcurrencyLemmas.lean`. #1602
corrected the comparison it speaks of, from a word private to the starter in
the isolated machine to a word neither execution has recorded dead
(`MemberRetained`), and made `JoinReplayed.words` hand on each word the replay
of a child leaves as it was. #1639 proves the statement.
-/

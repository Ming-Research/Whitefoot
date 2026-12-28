# Permission

How the checker judges independent accesses and separation certificates, and where the result is used.

### decision one-permission-feeds-lowering-and-reporting
The same overlap permissions feed the lowering table and the parallel report. The command line reports a permitted loop that lowering cannot split and runs it sequentially.
- rejected: an agent proposed a command-line switch that prints the new checker's permission report; the owner rejected it, because each run with it forms the new checker's state and derivation, and the switch to the new checker would change that path again.

### decision members-are-derived-again-alone
The permission judges each overlapped statement or iteration in a sourced state from before the overlapped members, walking that member alone, so no fact of a member before it is ever there.
- rejected: an agent proposed recording the facts each proof used and refusing one that used an earlier member's; the architect rejected it for the owner, because one use left unrecorded grants a wrong permission, and a proof by other facts goes unseen.
- rejected: an agent proposed walking only statements alone and the whole function once more for each loop with an invariant; the architect rejected it for the owner, because the work grows with the loops times the function's length, and one rule has two methods.
- replaced: judging every separation but certificates and invariant-bearing loops' in a state without fact sources was on main; the architect changed it for the owner, because branch conditions gave nothing and an earlier statement's facts proved a later one's obligations.

### decision the-permission-poses-the-separation-obligation
The overlap permission poses a separation certificate's obligation over the two iterations it forms for each counted loop, and judges a certificate without steps by the one derivation alone.
- rejected: an agent proposed that the work checking certificate steps pose the separation obligation; the owner rejected it, because the two iterations with their accesses paired are what the permission forms for every counted loop anyway, so they are formed once.

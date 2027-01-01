module

public import Whitefoot.ExchangeOrigin
public import Whitefoot.DescribeProof.Expressions.ExchangeTaken
public import Whitefoot.DescribeProof.Expressions.ExchangeApart
public import Whitefoot.DescribeProof.Expressions.ExchangeCuts
public import Whitefoot.DescribeProof.Expressions.CallRows

/-! # The exchange site and the two writes' common input [OP-11] -/

@[expose] public section

namespace Kernel.DescribeProof

open StateProof StateProof.Growing StateProof.Extend RootTypes

/-- What the acts say of an operand's value where it is a reference. -/
def Refers {σ : StateSetting} (q : PlaceAt) (later : List (Act σ)) : Says σ Held := fun st c v h =>
  ∀ p ks, h = .ref p ks →
    (c.store.placeExists p = true → q.InUse st later → q.Reads st c v ⟨p, ks⟩) ∧ q.Keys st v ks

/-- Where both operands of the exchange are located: the acts that found the
first are taken to `b`, those that found the second from there to `c`, and
the row stands at the exchange of the two places. -/
structure Located (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) (strand : Strand SourcePt) (l r : PlaceAt)
    (as bs later : List (Act (R.setting src))) (st : State (R.setting src)) (a b c : ArrivalAt (R.setting src))
    (held mid out : SValuation → Prop) (acc es es' : List RowEvent) (p q : Place) (ks ks' : List Place)
    (next : Row SourcePt) : Prop where
  first : ActsTaken (R.setting src) st as a b held mid
  second : ActsTaken (R.setting src) (st.applyAll as) bs b c mid out
  refersFirst : ∀ v, mid v → CoversUnder (R.setting src) (st.applyAll as) b v →
    Refers l (bs ++ later) (st.applyAll as) b v (.ref p ks)
  refersSecond : ∀ v, out v → CoversUnder (R.setting src) ((st.applyAll as).applyAll bs) c v →
    Refers r later ((st.applyAll as).applyAll bs) c v (.ref q ks')
  valid : ValidOn m s f.readAct acc (es ++ es') st a ((st.applyAll as).applyAll bs) c
  edge : EdgeOf R src m prior s f (bs ++ later) (st.applyAll as) b mid
  last : EdgeOf R src m prior s f later ((st.applyAll as).applyAll bs) c out
  stands : RowAt R src m s f strand False (Row.exchange p q next) (acc ++ es ++ es')
    ((st.applyAll as).applyAll bs) c

/-- The row comes to the operand `e` with the records `acc` and the arrival `a`, and
the walk of the operand from there gives `h`. The row may do more than the walk after
its first reads (`Cut`). -/
structure OperandBegins (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (s : StrandId) (f : Frame SourcePt)
    (strand : Strand SourcePt) (names : List (String × String)) (fuel : Nat) (e : Tree) (acc es : List RowEvent)
    (st : State (R.setting src)) (a : ArrivalAt (R.setting src)) (t : Store) (h : Held) : Prop where
  row : ∃ r k, RowAt R src m s f strand False r acc st a ∧
    Cut r (withAtom (R.params src) (R.source src) f.readAct names fuel e k)
  walk : Walks (Q := SourcePt) strand.reach a.store
    (withAtom (R.params src) (R.source src) f.readAct names fuel e) (.gives t es h)

/-- One actual exchange, up to the point where both old values are available.
The two requirements below use the same walks and written operands. -/
structure ExchangeSite (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) where
  s : StrandId
  f : Frame SourcePt
  strand : Strand SourcePt
  ready : Ready m s f
  found : m.strand? s = some strand
  plain : strand.reach.redirect = []
  fn : SourceFn
  lookup : (R.source src).fn? f.point.fn = some fn
  tree : Tree
  rd : ActReads (R.setting src)
  fuel : Nat
  pos : SPos
  written : Tree → Tree
  listed : (tree, rd, fuel, pos, written) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point
  e : Tree
  inside : (pos, written e) ∈ typedExprs fn
  origin : RowOrigin R src f fn rd pos written e
  ck : List Tree
  kids : e.kids = [.node "call" ck]
  swap : resolveCall (R.params src) (R.source src) (.node "call" ck) = .exchange
  n : Option String
  n' : Option String
  left : Tree
  right : Tree
  args : callArgs ck = [(n, left), (n', right)]
  first : Tree
  second : Tree
  arg₁ : referredPlace? left = some first
  arg₂ : referredPlace? right = some second
  firstSingle : rd.descriptorFor first = none
  secondSingle : rd.descriptorFor second = none
  name : String
  ty : (R.setting src).Ty
  unit : rd.litTy .unit = some ty
  as : List (Act (R.setting src))
  bs : List (Act (R.setting src))
  l : PlaceAt
  r : PlaceAt
  i : Act (R.setting src)
  j : Act (R.setting src)
  c : Act (R.setting src)
  d : Act (R.setting src)
  firstActs : placeActs rd (name ++ " operand 0") fuel first = some (as, l)
  secondActs : placeActs rd (name ++ " operand 1") fuel second = some (bs, r)
  ri : l.reading (name ++ " operand 0") = some i
  rj : r.reading (name ++ " operand 1") = some j
  wc : l.writing (name ++ " operand 1") (name ++ " first written") = some c
  wd : r.writing (name ++ " operand 0") (name ++ " second written") = some d
  st : State (R.setting src)
  a : ArrivalAt (R.setting src)
  b : ArrivalAt (R.setting src)
  endWalk : ArrivalAt (R.setting src)
  held : SValuation → Prop
  mid : SValuation → Prop
  out : SValuation → Prop
  acc : List RowEvent
  es : List RowEvent
  es' : List RowEvent
  p : Place
  q : Place
  ks : List Place
  ks' : List Place
  next : Row SourcePt
  row : InRow R src m prior s f acc (as ++ bs ++ [i, j, c, d, .lit name .unit ty]) st a held
  located : Located R src m prior s f strand l r as bs [i, j, c, d, .lit name .unit ty] st a b endWalk
    held mid out acc es es' p q ks ks' next
  firstBegins : OperandBegins R src m s f strand rd.names fuel left acc es st a b.store (.ref p ks)
  secondBegins : OperandBegins R src m s f strand rd.names fuel right (acc ++ es) es' (st.applyAll as) b endWalk.store
    (.ref q ks')
  x : Owned
  y : Owned
  existsP : endWalk.store.placeExists p = true
  existsQ : endWalk.store.placeExists q = true
  px : endWalk.store.get? p = some (.owned x)
  qy : endWalk.store.get? q = some (.owned y)
  safe : p.covers q = true → p = q

/-- The tagged suffix at this occurrence, with the row store supplied
by Located.stands. The arrival retains its own two old values. -/
def ExchangeSite.indirectSite {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (u : ExchangeSite R src m prior)
    {ref : String} (via : u.r.through = some ref) (ty : (R.setting src).Ty)
    (machine : Store)
    (stands : RowPrefix u.strand.reach (Code.rowAt (R.code src) u.f.point u.f.act) m.store
      (.exchange u.p u.q u.next) machine (u.acc ++ u.es ++ u.es'))
    (agrees : KeepsComplete machine u.endWalk.store) : ExchangeOrigin.Site (R.setting src) where
  rd := u.rd
  fuel := u.fuel
  name := u.name
  first := u.first
  second := u.second
  leftActs := u.as
  rightActs := u.bs
  left := u.l
  right := u.r
  i := u.i
  j := u.j
  put := u.c
  ref := ref
  unitTy := u.ty
  leftWalk := u.firstActs
  rightWalk := u.secondActs
  indirect := via
  readLeft := u.ri
  readRight := u.rj
  writeLeft := u.wc
  firstSingle := u.firstSingle
  secondSingle := u.secondSingle
  unit := u.unit
  reach := u.strand.reach
  row := Code.rowAt (R.code src) u.f.point u.f.act
  initial := m.store
  next := u.next
  records := u.acc ++ u.es ++ u.es'
  p := u.p
  q := u.q
  x := u.x
  y := u.y
  ty := ty
  start := (u.st.applyAll u.as).applyAll u.bs
  atReads := u.endWalk
  machine := machine
  stands := stands
  agrees := agrees
  plain := u.plain
  oldLeft := u.px
  oldRight := u.qy

/-- The indirect destination at the cut between writes of this exchange.
The caller supplies the reads and the first write, including its input
valuation. Neither the second write nor its result is assumed. -/
def SecondTargetAt (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ u : ExchangeSite R src m prior,
    let st := (u.st.applyAll u.as).applyAll u.bs
    let read := (st.perform u.i).perform u.j
    ∀ mid out, u.endWalk.store.put u.p (some (.owned u.y)) = some mid →
      ActsTaken (R.setting src) st [u.i, u.j] u.endWalk u.endWalk u.out out →
      Saved read u.endWalk out (u.name ++ " operand 0") (.owned u.x) →
      Saved read u.endWalk out (u.name ++ " operand 1") (.owned u.y) →
      (∀ z, out z → CoversUnder (R.setting src) read u.endWalk z →
        u.l.Is read u.endWalk z u.p ∧ u.r.Is read u.endWalk z u.q) →
      ExchangeThrough R src m prior u.s u.f
        (u.acc ++ u.es ++ u.es' ++ [.access { kind := .read, place := u.p } none,
          .access { kind := .read, place := u.q } none])
        read u.endWalk out u.c u.d u.name u.ty u.p u.q u.r u.y mid

/-- The second-target obligation. -/
def ExchangeSecondTarget : Prop :=
  RunsCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays →
    ReferencesSelect → ReferentsTyped → ReferentsKnown → ReferentsLedAlike →
    EveryDescribed KeepsRootKeys → WrittenPlacesLed → EveryDescribed SecondTargetAt

end Kernel.DescribeProof

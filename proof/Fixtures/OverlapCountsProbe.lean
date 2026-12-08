import Fixtures.OverlapOracle

/-! A probe that reports the oracle's verdict counts and its extended
unsound pairs as an error; removed before the counts are written into the
oracle. -/

open Kernel OwnFixture

#eval show IO Unit from
  throw (IO.userError s!"verdictCounts {verdictCounts}; extended unsound {(oracleVals.map fun v => (unsoundPairs (oraclePlaces ++ extraPlaces) v).length)}; covers {(oracleVals.map fun v => (unsoundCovers (oraclePlaces ++ extraPlaces) v).length)}")

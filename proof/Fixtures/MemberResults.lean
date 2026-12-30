import Fixtures.MemberResultCases

namespace MemberResults

#eval checkRows ["i +checked 1_u64", "i +wrap 1_u64", "i *wrap 2_u64", "i -sat 2_u64",
  "imin(i, 3_u64)", "iand(i, 3_u64)", "imulhi(i, 2_u64)", "reinterpret::<i64, u64>(3_i64)",
  "cvt::<u32, u64>(3_u32)", "cvt.checked::<i64, u64>(3_i64)"]

end MemberResults

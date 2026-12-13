import OHFinite

/- Generated deterministically from the accompanying seed table. -/
namespace OddHeight.Strip
open ColumnTransfer
set_option maxHeartbeats 100000000
set_option maxRecDepth 65536

theorem seedB23_10 : Ready B23 10 3 181 (unpack B23 106829799773304275333829237) :=
  certified B23 10 3 181 106829799773304275333829237 (by decide +kernel)

theorem seedB23_14 : Ready B23 14 3 181 (unpack B23 21617560227834962073952030952545648153) :=
  certified B23 14 3 181 21617560227834962073952030952545648153 (by decide +kernel)

theorem seedB14_10 : Ready B14 10 4 181 (unpack B14 92091903786169857074848885) :=
  certified B14 10 4 181 92091903786169857074848885 (by decide +kernel)

theorem seedB14_14 : Ready B14 14 4 181 (unpack B14 22973335950496524880156872788254668313) :=
  certified B14 14 4 181 22973335950496524880156872788254668313 (by decide +kernel)

end OddHeight.Strip

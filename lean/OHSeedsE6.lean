import OHFinite

/- Generated deterministically from the accompanying seed table. -/
namespace OddHeight.Strip
open ColumnTransfer
set_option maxHeartbeats 100000000
set_option maxRecDepth 65536

theorem directE6 : PD 14 6 := by
  apply DivisiblePD.of_ok (w:=digit 2518975888723144561465978576050426550) (by decide) (by decide)
  apply DivisiblePD.checked
  decide +kernel

end OddHeight.Strip

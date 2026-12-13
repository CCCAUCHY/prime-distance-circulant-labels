import OHFinite

/- Generated deterministically from the accompanying seed table. -/
namespace OddHeight.Strip
open ColumnTransfer
set_option maxHeartbeats 100000000
set_option maxRecDepth 65536

theorem directE28 : PD 66 28 := by
  apply DivisiblePD.of_ok (w:=digit 19145884653868064011048895279057015740708834523579385694881977020285517904138489786426781457997300622229792318236809712053807094245308244179484002430282895844733634109642281923074) (by decide) (by decide)
  apply DivisiblePD.checked
  decide +kernel

end OddHeight.Strip

import OHFinite

/- Generated deterministically from the accompanying seed table. -/
namespace OddHeight.Strip
open ColumnTransfer
set_option maxHeartbeats 100000000
set_option maxRecDepth 65536

theorem directE8 : PD 74 8 := by
  apply DivisiblePD.of_ok (w:=digit 34156873677665030756779226357897324028685905382049801945597424309617697948785383125918417335033738905758796998655950328326904813042818271876926094101618096381081405970079593256476331242061663491645499) (by decide) (by decide)
  apply DivisiblePD.checked
  decide +kernel

end OddHeight.Strip

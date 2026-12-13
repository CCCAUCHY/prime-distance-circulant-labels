import OHFinite

/- Generated deterministically from the accompanying seed table. -/
namespace OddHeight.Strip
open ColumnTransfer
set_option maxHeartbeats 100000000
set_option maxRecDepth 65536

theorem directE14 : PD 74 14 := by
  apply DivisiblePD.of_ok (w:=digit 43867216935346162182816230487194760227991075771114211861657449941981195465740566459242741957831926913035265103630328056037608468015157947300344370973215040968885292687751806647126532434508352767218238) (by decide) (by decide)
  apply DivisiblePD.checked
  decide +kernel

end OddHeight.Strip

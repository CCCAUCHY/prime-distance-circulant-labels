import OHFinite

/- Generated deterministically from the accompanying seed table. -/
namespace OddHeight.Strip
open ColumnTransfer
set_option maxHeartbeats 100000000
set_option maxRecDepth 65536

theorem directE38 : PD 86 38 := by
  apply DivisiblePD.of_ok (w:=digit 27417436899613918738828699911940631036790343302029748239940928146315081847893980659626292428279826115058753412173085866131019929590955986755765340570548603598153165504280454318180939978870415593905329466248564260246332073872331906706) (by decide) (by decide)
  apply DivisiblePD.checked
  decide +kernel

end OddHeight.Strip

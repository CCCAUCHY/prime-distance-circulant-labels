import ESChart

namespace EvenSlope
open ColumnTransfer FourCharts

theorem two_entries {t H d p : ℕ} (ht : 3 ≤ t) (line : Lines H t)
    (cert : Cases d) (bound : 2000*(t+1)<p) (hp : p.Prime) (hd : (p+d).Prime) :
    Entry (2*H) (2*t) ∧ Entry (3*H) (3*t) := by
  obtain ⟨a,b,c,e,f,g⟩ := cert
  have h : H=4*t-1 ∨ H=4*t+1 := line
  constructor
  · rcases h with minus|plus
    · have w := repeat_grow a (t-3)
      rw [show 22+8*(t-3)=2*H by omega] at w
      exact baseA ht line w (by omega) hp hd (by omega) (by omega) (by omega) (by omega)
    · have w := repeat_grow b (t-3)
      rw [show 26+8*(t-3)=2*H by omega] at w
      exact baseA ht line w (by omega) hp hd (by omega) (by omega) (by omega) (by omega)
  · rcases h with minus|plus
    · by_cases ev : t%2=0
      · have w := repeat_grow c ((3*H-21)/8)
        rw [show 21+8*((3*H-21)/8)=3*H by omega] at w
        exact baseB ht line w (by omega) hp hd (by omega) (by omega) (by omega)
      · have w := repeat_grow e ((3*H-25)/8)
        rw [show 25+8*((3*H-25)/8)=3*H by omega] at w
        exact baseB ht line w (by omega) hp hd (by omega) (by omega) (by omega)
    · by_cases ev : t%2=0
      · have w := repeat_grow g ((3*H-27)/8)
        rw [show 27+8*((3*H-27)/8)=3*H by omega] at w
        exact baseB ht line w (by omega) hp hd (by omega) (by omega) (by omega)
      · have w := repeat_grow f ((3*H-23)/8)
        rw [show 23+8*((3*H-23)/8)=3*H by omega] at w
        exact baseB ht line w (by omega) hp hd (by omega) (by omega) (by omega)

end EvenSlope
#print axioms EvenSlope.two_entries

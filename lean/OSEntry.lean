import OSChart

namespace OddSlope
open ColumnTransfer ThreeSlopes

theorem baseA {t H d L p i j k l : ℕ} (ht : 4 ≤ t) (line : Lines H t)
    (seed : Has 2 (2*H) i j k l d L) (cap : L ≤ p) (hp : p.Prime) (hd : (p+d).Prime)
    (left : 6*t-3+i=j+2*H) (last : i=k+3) (right : 2*H+i=l+6*t) :
    Entry (2*H) (2*t) := by
  have pos : i<2*H ∧ j<2*H ∧ k<2*H ∧ l<2*H := by
    obtain ⟨_,_,s⟩ := seed
    exact s.positions
  obtain ⟨hi,hj,hk,hl⟩ := pos
  have t2 : 2 ≤ t := by omega
  have big : 2*t+2 ≤ H := by unfold Lines at line; omega
  refine make_entry seed (by omega) (by omega) cap hp hd
    (fun x => rot (2*H) i (chartA H x)) ?_ ?_ ?_ ?_
  · intro x hx
    exact (rot_spec hi (rangeA hx)).1
  · intro x y hx hy e
    exact injA t2 line hx hy (rot_inj hi (rangeA hx) (rangeA hy) e)
  · intro x y hx hy e
    apply rot_linked (by omega) hi (rangeA hx) (rangeA hy) (Or.inl (by decide))
    rcases e with one|long
    · exact edgeA t2 line hx hy (Or.inl rfl) one
    · exact edgeA t2 line hx hy (Or.inr rfl) long
  · exact ⟨endpointA (by omega) hi hi (by omega),
      endpointA (by omega) hi hj (by omega),
      endpointA (by omega) hi hk (by omega),
      endpointA (by omega) hi hl (by omega)⟩

theorem baseB {t H d L p i j k l : ℕ} (ht : 4 ≤ t) (line : Lines H t)
    (seed : Has 3 (3*H) i j k l d L) (cap : L ≤ p) (hp : p.Prime) (hd : (p+d).Prime)
    (mi : i%3=0) (left : 9*t-1+i=j+3*H) (last : i=k+1) (right : 3*H+i=l+9*t) :
    Entry (3*H) (3*t) := by
  have pos : i<3*H ∧ j<3*H ∧ k<3*H ∧ l<3*H := by
    obtain ⟨_,_,s⟩ := seed
    exact s.positions
  obtain ⟨hi,hj,hk,hl⟩ := pos
  have t2 : 2 ≤ t := by omega
  have big : 2*t+2 ≤ H := by unfold Lines at line; omega
  refine make_entry seed (by omega) (by omega) cap hp hd
    (fun x => rot (3*H) i (chartB H x)) ?_ ?_ ?_ ?_
  · intro x hx
    exact (rot_spec hi (rangeB hx)).1
  · intro x y hx hy e
    exact injB t2 line hx hy (rot_inj hi (rangeB hx) (rangeB hy) e)
  · intro x y hx hy e
    apply rot_linked (by omega) hi (rangeB hx) (rangeB hy) (Or.inr ⟨mi,by omega⟩)
    rcases e with one|long
    · exact edgeB t2 line hx hy (Or.inl rfl) one
    · exact edgeB t2 line hx hy (Or.inr rfl) long
  · exact ⟨endpointB (by omega) hi hi (by omega),
      endpointB (by omega) hi hj (by omega),
      endpointB (by omega) hi hk (by omega),
      endpointB (by omega) hi hl (by omega)⟩

theorem two_entries {t H d p : ℕ} (ht : 4 ≤ t) (line : Lines H t)
    (cert : Cases d) (bound : 2000*(t+1)<p) (hp : p.Prime) (hd : (p+d).Prime) :
    Entry (2*H) (2*t) ∧ Entry (3*H) (3*t) := by
  obtain ⟨a,b,c,e,f,g⟩ := cert
  have h : H=3*t-1 ∨ H=3*t+1 := line
  constructor
  · rcases h with minus|plus
    · have w := repeat_grow a (t-4)
      rw [show 22+6*(t-4)=2*H by omega] at w
      exact baseA ht line w (by omega) hp hd (by omega) (by omega) (by omega)
    · have w := repeat_grow b (t-4)
      rw [show 26+6*(t-4)=2*H by omega] at w
      exact baseA ht line w (by omega) hp hd (by omega) (by omega) (by omega)
  · rcases h with minus|plus
    · by_cases ev : H%2=0
      · have w := repeat_grow e ((H-8)/2)
        rw [show 24+6*((H-8)/2)=3*H by omega] at w
        exact baseB ht line w (by omega) hp hd (by omega) (by omega) (by omega) (by omega)
      · have w := repeat_grow c ((H-7)/2)
        rw [show 21+6*((H-7)/2)=3*H by omega] at w
        exact baseB ht line w (by omega) hp hd (by omega) (by omega) (by omega) (by omega)
    · by_cases ev : H%2=0
      · have w := repeat_grow g ((H-8)/2)
        rw [show 24+6*((H-8)/2)=3*H by omega] at w
        exact baseB ht line w (by omega) hp hd (by omega) (by omega) (by omega) (by omega)
      · have w := repeat_grow f ((H-7)/2)
        rw [show 21+6*((H-7)/2)=3*H by omega] at w
        exact baseB ht line w (by omega) hp hd (by omega) (by omega) (by omega) (by omega)

end OddSlope

#print axioms OddSlope.two_entries

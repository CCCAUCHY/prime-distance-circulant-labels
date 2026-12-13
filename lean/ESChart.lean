import ESGrow
import ESHeight
import ESMaps

namespace EvenSlope
open ColumnTransfer FourCharts

theorem make_entry {c n i j k l d L m p : ℕ} (seed : Has c n i j k l d L)
    (hm : 2 ≤ m) (hn : 2*m ≤ n) (cap : L ≤ p) (hp : p.Prime) (hpd : (p+d).Prime)
    (f : ℕ → ℕ) (rg : ∀ {x}, x<n → f x<n)
    (inj : ∀ {x y}, x<n → y<n → f x=f y → x=y)
    (link : ∀ {x y}, x<n → y<n → Original n m x y → Linked c n (f x) (f y))
    (corners : f 0=i ∧ f (m-1)=j ∧ f (n-1)=k ∧ f (n-m)=l) :
    Entry n m := by
  obtain ⟨P,w,a⟩ := seed
  obtain ⟨r,s,t,u⟩ := corners
  refine ⟨p,fun x => w (f x),hm,hn,hp,?_,?_,?_,?_,?_⟩
  · intro x y hx hy e
    exact inj hx hy (a.inj _ _ (rg hx) (rg hy) e)
  · intro x y hx hy e
    rcases link hx hy e with g|g
    · exact a.edges _ _ (rg hx) (rg hy) g
    · exact (a.edges _ _ (rg hy) (rg hx) g).symm
  · intro x hx _
    exact lt_of_lt_of_le (a.ceil _ (rg hx)) cap
  · rw [s,r,a.first,show p+(w j+d)=p+d+w j by omega]
    exact climb hpd _
  · rw [t,u,a.last,show p+(w l+d)=p+d+w l by omega]
    exact (climb hpd _).symm

theorem baseA {t H d L p i j k l : ℕ} (ht : 3 ≤ t) (line : Lines H t)
    (seed : Has 2 (2*H) i j k l d L) (cap : L ≤ p) (hp : p.Prime) (hd : (p+d).Prime)
    (ev : i%2=0) (left : 8*t-3+i=j+2*H) (last : i=k+3) (right : 2*H+i=l+8*t) :
    Entry (2*H) (2*t) := by
  have pos : i<2*H ∧ j<2*H ∧ k<2*H ∧ l<2*H := by
    obtain ⟨_,_,s⟩ := seed
    exact s.positions
  obtain ⟨hi,hj,hk,hl⟩ := pos
  have big : 7 ≤ H ∧ 2*t ≤ H ∧ H%2=1 := by unfold Lines at line; omega
  refine make_entry seed (by omega) (by omega) cap hp hd (chartA H i) ?_ ?_ ?_ ?_
  · intro x hx
    exact (specA hi hx).1
  · exact fun hx hy => injA big.2.2 hi hx hy
  · intro x y hx hy e
    rcases e with one|long
    · exact Or.inl (stepA big.1 hi ev hx hy one)
    · exact longA big.1 line hi hx hy long
  · unfold chartA
    exact ⟨endpoint hi (by unfold Eq5; omega), endpoint hj (by unfold Eq5; omega),
      endpoint hk (by unfold Eq5; omega), endpoint hl (by unfold Eq5; omega)⟩

theorem baseB {t H d L p i j k l : ℕ} (ht : 3 ≤ t) (line : Lines H t)
    (seed : Has 3 (3*H) i j k l d L) (cap : L ≤ p) (hp : p.Prime) (hd : (p+d).Prime)
    (left : 12*t-4+i=j+3*H) (last : i=k+4) (right : 3*H+i=l+12*t) :
    Entry (3*H) (3*t) := by
  have pos : i<3*H ∧ j<3*H ∧ k<3*H ∧ l<3*H := by
    obtain ⟨_,_,s⟩ := seed
    exact s.positions
  obtain ⟨hi,hj,hk,hl⟩ := pos
  have big : 7 ≤ H ∧ 2*t ≤ H ∧ H%2=1 := by unfold Lines at line; omega
  refine make_entry seed (by omega) (by omega) cap hp hd (chartB H i) ?_ ?_ ?_ ?_
  · intro x hx
    exact (specB hi hx).1
  · exact fun hx hy => injB big.2.2 hi hx hy
  · intro x y hx hy e
    rcases e with one|long
    · exact Or.inl (stepB big.1 hi hx hy one)
    · exact longB big.1 line hi hx hy long
  · unfold chartB
    exact ⟨endpoint hi (by unfold Eq5; omega), endpoint hj (by unfold Eq5; omega),
      endpoint hk (by unfold Eq5; omega), endpoint hl (by unfold Eq5; omega)⟩

end EvenSlope
#print axioms EvenSlope.baseA
#print axioms EvenSlope.baseB

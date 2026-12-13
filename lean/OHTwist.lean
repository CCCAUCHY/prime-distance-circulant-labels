import OHChart
import OHFamilies

namespace OddHeight
open ColumnTransfer Strip

lemma oneLayer {r : Rule} {f : Word} {n x y d : ℕ} (g : OK r n f)
    (w : r.width=1) (hx : x<n) (hy : y<n) (arc : Arc r d 0)
    (step : Jump n x y d) : Good (f x 0) (f y 0) := by
  apply g.edges _ _ _ _ _ _ hx (by omega) hy (by omega) arc
  unfold Move
  simp only [w,Nat.mod_one, and_true]
  exact step

lemma direct4 (h : ℕ) (hh : h%2=1) (hb : 5≤h) : PD (2*h) 4 := by
  obtain ⟨f,g⟩ := hasB14 (2*h) (by omega) (by omega)
  apply DivisiblePD.of_ok (w:=fun x => f x 0) (by decide) (by omega)
  constructor
  · intro i j hi hj e
    exact (g.inj _ 0 _ 0 hi (by decide) hj (by decide) e).1
  · intro i j hi hj step
    rcases step with s|s
    · exact oneLayer g rfl hi hj (.inl ⟨rfl,rfl⟩) s
    · exact oneLayer g rfl hi hj (.inr ⟨rfl,rfl⟩) s

lemma byThree (n k : ℕ) (hn : 10≤n) (hk : 2≤k) (le : 2*k≤n)
    (line : 3*k=n+2 ∨ 3*k+2=n) (ke : k%2=0) : PD n k := by
  obtain ⟨f,g⟩ := hasB23 n hn (by omega)
  have cop : n.gcd 3=1 := by
    rw [Nat.gcd_comm,Nat.gcd_rec]
    rcases (show n%3=1 ∨ n%3=2 by omega) with e|e <;> rw [e] <;> decide
  have sign : Sign n (3*k) 2 := by
    rcases line with e|e
    · left; simp [Nat.ModEq,e]
    · right; simp [Nat.ModEq,e]
  have small (x : ℕ) : 3*x%n<n := Nat.mod_lt _ (by omega)
  apply DivisiblePD.of_ok (w:=fun x => f (3*x%n) 0) hk le
  constructor
  · intro i j hi hj e
    have b := (g.inj _ 0 _ 0 (small i) (by decide) (small j) (by decide) e).1
    exact (Nat.ModEq.cancel_left_of_coprime cop (a:=i) (b:=j) b).eq_of_lt_of_lt hi hj
  · intro i j hi hj step
    rcases step with s|s
    · have v := smallStep (a:=3) (dvd_refl n) s
      rw [Nat.mul_one] at v
      exact oneLayer (d:=3) g rfl (small _) (small _) (.inr ⟨rfl,rfl⟩)
        (unfoldJump (small i) (small j) (show 3<n by omega) v)
    · rcases oriented (dvd_refl n) s (by omega) sign with v|v
      · exact oneLayer g rfl (small _) (small _) (.inl ⟨rfl,rfl⟩) v
      · exact (oneLayer g rfl (small _) (small _) (.inl ⟨rfl,rfl⟩) v).symm

lemma twistStep {H x y c b : ℕ} (pos : 0<H) (hy : y<6*H)
    (e : Jump (6*H) x y (1+b*H)) :
    Move (R c) H 1 b (x%H) (x/H) (y%H) (y/H) := by
  have hx' := Nat.mod_lt x pos
  have hy' := Nat.mod_lt y pos
  have layer : y/H<6 := (Nat.div_lt_iff_lt_mul pos).mpr hy
  have left := expand x H
  have right := expand y H
  unfold Jump at e
  by_cases row : x%H+1<H
  · obtain ⟨p,q⟩ := wrap_digits (a:=x/H+b) (z:=y/H) (h:=6) row hy'
      (by rw [Nat.add_mul]; omega)
    left
    change x%H+1=y%H ∧ y/H=(x/H+b)%6
    exact ⟨p,by rcases q with q|q <;> rw [q] <;> simp [Nat.mod_eq_of_lt layer]⟩
  · have carry : x%H+1=H := by omega
    obtain ⟨p,q⟩ := wrap_digits (a:=x/H+b+1) (z:=y/H) (h:=6) (show 0<H from pos) hy'
      (by rw [Nat.add_mul,Nat.add_mul,one_mul]; omega)
    right
    change x%H+1=y%H+H ∧ y/H=(x/H+b+1)%6
    exact ⟨by omega,by rcases q with q|q <;> rw [q] <;> simp [Nat.mod_eq_of_lt layer]⟩

lemma twisted (H k c : ℕ) (pos : 7≤H)
    (line : k=H+1 ∧ c=1 ∨ k+1=H ∧ c=5) (strip : Has (R c) H) : PD (6*H) k := by
  obtain ⟨f,g⟩ := strip
  have hp : 0<H := by omega
  have lo (i : ℕ) : i%H<H := Nat.mod_lt _ hp
  have up (i : ℕ) (hi : i<6*H) : i/H<(R c).width := (Nat.div_lt_iff_lt_mul hp).mpr hi
  apply DivisiblePD.of_ok (w:=fun x => f (x%H) (x/H)) (by omega) (by omega)
  constructor
  · intro i j hi hj e
    obtain ⟨r,b⟩ := g.inj _ _ _ _ (lo i) (up _ hi) (lo j) (up _ hj) e
    calc
      i = i/H*H+i%H := (expand _ _).symm
      _ = j/H*H+j%H := by rw [r,b]
      _ = j := expand _ _
  · intro i j hi hj e
    rcases e with s|s
    · exact g.edges _ _ _ _ _ _ (lo i) (up _ hi) (lo j) (up _ hj) (.inl ⟨rfl,rfl⟩)
        (twistStep hp hj (by simpa [R] using s))
    · rcases line with ⟨l,rfl⟩|⟨l,rfl⟩
      · exact g.edges _ _ _ _ 1 1 (lo i) (up _ hi) (lo j) (up _ hj) (.inr ⟨rfl,rfl⟩)
          (twistStep hp hj (by rw [one_mul];unfold Jump at *;omega))
      · exact (g.edges _ _ _ _ 1 5 (lo j) (up _ hj) (lo i) (up _ hi) (.inr ⟨rfl,rfl⟩)
          (twistStep hp hi (by unfold Jump at *;omega))).symm

theorem bySix (H k h : ℕ) (pos : 7≤H) (odd : H%2=1) (size : h=3*H)
    (line : k=H+1 ∨ k+1=H) : PD (2*h) k := by
  rw [show 2*h=6*H by omega]
  rcases line with e|e
  · exact twisted H k 1 pos (.inl ⟨e,rfl⟩) (hasRPlus _ pos odd)
  · exact twisted H k 5 pos (.inr ⟨e,rfl⟩) (hasRMinus _ pos odd)

end OddHeight
#print axioms OddHeight.direct4
#print axioms OddHeight.byThree
#print axioms OddHeight.bySix

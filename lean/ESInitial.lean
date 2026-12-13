import ESParam

namespace EvenSlope
open ColumnTransfer FourCharts

-- At q=2 no height step is needed. The marked vertices and the
-- growing upper bound on labels can both be forgotten.
theorem on_base {c n i j k l d L m : ℕ} (seed : Has c n i j k l d L)
    (hm : 2 ≤ m) (hn : 2*m ≤ n)
    (f : ℕ → ℕ) (rg : ∀ {x}, x<n → f x<n)
    (inj : ∀ {x y}, x<n → y<n → f x=f y → x=y)
    (link : ∀ {x y}, x<n → y<n → Original n m x y → Linked c n (f x) (f y)) :
    PD n m := by
  obtain ⟨_,w,a⟩ := seed
  let _ : NeZero n := ⟨by omega⟩
  refine ⟨fun x => (w (f x.val) : ℤ),?_,?_⟩
  · intro x y e
    change (w (f x.val) : ℤ) = (w (f y.val) : ℤ) at e
    have hx := ZMod.val_lt x
    have hy := ZMod.val_lt y
    exact ZMod.val_injective _ (inj hx hy (a.inj _ _ (rg hx) (rg hy) (by omega)))
  · intro x s hs
    have e := mod_step x s (by omega)
    have hx := ZMod.val_lt x
    have hy := ZMod.val_lt (x+(s:ZMod n))
    have orig : Original n m x.val (x+(s:ZMod n)).val := by
      unfold Original Jump
      unfold Jump at e
      omega
    rcases link hx hy orig with b|b
    · exact (a.edges _ _ (rg hx) (rg hy) b).symm
    · exact a.edges _ _ (rg hy) (rg hx) b

theorem unshifted {t h : ℕ} (ht : 3 ≤ t) (line : Lines h t) :
    PD (2*h) (2*t) ∧ PD (3*h) (3*t) := by
  have big : 7 ≤ h ∧ 2*t ≤ h ∧ h%2=1 := by unfold Lines at line; omega
  have two {n i j k l : ℕ} (a : Has 2 n i j k l 6 1000) (b : ℕ) (size : n+8*b=2*h) :
      PD (2*h) (2*t) := by
    have w := repeat_grow a b
    rw [size] at w
    refine on_base w (by omega) (by omega) (chartA h 0) ?_ ?_ ?_
    · intro x hx
      exact (specA (by omega) hx).1
    · exact fun hx hy => injA big.2.2 (by omega) hx hy
    · intro x y hx hy e
      rcases e with one|long
      · exact Or.inl (stepA big.1 (by omega) (by decide) hx hy one)
      · exact longA big.1 line (by omega) hx hy long
  have three {n i j k l : ℕ} (a : Has 3 n i j k l 6 1000) (b : ℕ) (size : n+8*b=3*h) :
      PD (3*h) (3*t) := by
    have w := repeat_grow a b
    rw [size] at w
    refine on_base w (by omega) (by omega) (chartB h 0) ?_ ?_ ?_
    · intro x hx
      exact (specB (by omega) hx).1
    · exact fun hx hy => injB big.2.2 (by omega) hx hy
    · intro x y hx hy e
      rcases e with one|long
      · exact Or.inl (stepB big.1 (by omega) hx hy one)
      · exact longB big.1 line (by omega) hx hy long
  obtain ⟨a,b,c,e,f,g⟩ := set1
  rcases line with minus|plus
  · refine ⟨two a (t-3) (by omega),?_⟩
    by_cases ev : t%2=0
    · exact three c ((3*h-21)/8) (by omega)
    · exact three e ((3*h-25)/8) (by omega)
  · refine ⟨two b (t-3) (by omega),?_⟩
    by_cases ev : t%2=0
    · exact three g ((3*h-27)/8) (by omega)
    · exact three f ((3*h-23)/8) (by omega)

theorem initial (t r h : ℕ) (ht : 2 ≤ t) (hr : 2 ≤ r)
    (target : Target 2 t h) : PD (h*r) (t*r) := by
  by_cases short : t≤2
  · exact million 2 t r h (by decide) ht (by omega) hr target
  have line : Lines h t := target
  have hh : 2*t≤h := by unfold Lines at line; omega
  obtain ⟨a,b⟩ := unshifted (by omega) line
  by_cases even : r%2=0
  · rw [Nat.mul_comm 2 h,Nat.mul_comm 2 t] at a
    have v := transfer h t 2 ((r-2)/2) (by omega) hh (by decide) a
    rw [show 2+2*((r-2)/2)=r by omega] at v
    exact v
  · rw [Nat.mul_comm 3 h,Nat.mul_comm 3 t] at b
    have v := transfer h t 3 ((r-3)/2) (by omega) hh (by decide) b
    rw [show 3+2*((r-3)/2)=r by omega] at v
    exact v

theorem initial_integer (t r h ε : ℤ) (ht : 2 ≤ t) (hr : 2 ≤ r)
    (sign : ε = -1 ∨ ε = 1) (line : h=4*t+ε) :
    ∃ a : ZMod (h*r).toNat → ℤ, Function.Injective a ∧
      ∀ x : ZMod (h*r).toNat, ∀ s : ℤ, s=1 ∨ s=t*r →
        Nat.Prime (a (x+(s:ZMod (h*r).toNat)) - a x).natAbs :=
  integer_of_nat 2 t r h ε (by decide) ht hr sign (by omega)
    (fun _ b c e => initial _ _ _ b c e)

end EvenSlope

#check EvenSlope.initial_integer
#print axioms EvenSlope.initial_integer

import OHChart

namespace OddHeight

variable {a h k x y z : ℕ}

lemma Sign.flip (s : Sign h x z) (pair : x+y ≡ 0 [MOD h]) : Sign h y z := by
  rcases s with s|s
  · right
    rw [Nat.add_comm]
    exact (s.symm.add_right y).trans pair
  · left
    exact Nat.ModEq.add_left_cancel' x (pair.trans s.symm)

lemma Sign.mult (s : Sign h x z) (b : ℕ) : Sign h (x*b) (z*b) := by
  rcases s with s|s
  · exact .inl (s.mul_right b)
  · right
    simpa only [Nat.add_mul,Nat.zero_mul] using s.mul_right b

lemma Sign.replace (s : Sign h x z) (e : x ≡ y [MOD h]) : Sign h y z := by
  rcases s with s|s
  · exact .inl (e.symm.trans s)
  · exact .inr ((e.symm.add_right z).trans s)

lemma Sign.coprime (s : Sign h (a*k) 1) : a.Coprime h := by
  have ha := Nat.gcd_dvd_left a h
  have hb := Nat.gcd_dvd_right a h
  have hc : a.gcd h ∣ a*k := dvd_mul_of_dvd_left ha k
  apply Nat.eq_one_of_dvd_one
  rcases s with s|s
  · exact (s.dvd_iff hb).mp hc
  · exact (Nat.dvd_add_iff_right hc).mpr ((s.dvd_iff hb).mpr (dvd_zero _))

lemma Sign.compare (s : Sign h (a*x) 1) (t : Sign h (a*y) 1) : Sign h x y := by
  have cop := s.coprime.symm
  rcases s with p|m <;> rcases t with q|n
  · exact .inl (Nat.ModEq.cancel_left_of_coprime cop (p.trans q.symm))
  · right
    apply Nat.ModEq.cancel_left_of_coprime cop
    rw [Nat.mul_add,Nat.mul_zero,Nat.add_comm]
    exact (p.add_left _).trans n
  · right
    apply Nat.ModEq.cancel_left_of_coprime cop
    rw [Nat.mul_add,Nat.mul_zero]
    exact (q.add_left _).trans m
  · exact .inl (Nat.ModEq.cancel_left_of_coprime cop
      (Nat.ModEq.add_right_cancel' 1 (m.trans n.symm)))

lemma Sign.below (s : Sign h x y) (hx : x<h) (hy : y<h) : x=y ∨ x+y=h := by
  rcases s with p|m
  · exact .inl (p.eq_of_lt_of_lt hx hy)
  · unfold Nat.ModEq at m
    rw [Nat.zero_mod] at m
    have := fold2 (h:=h) (x:=x+y) (by omega)
    omega

lemma threeFold (h x : ℕ) (b : x≤3*h) :
    x=x%h ∨ x=x%h+h ∨ x=x%h+2*h ∨ x=x%h+3*h := by
  by_cases z : x=3*h
  · simp [z]
  by_cases l : x<h
  · left; rw [Nat.mod_eq_of_lt l]
  · have := fold2 (h:=h) (x:=x-h) (by omega)
    rw [Nat.mod_eq_sub_mod (by omega)]
    omega

lemma Sign.small (s : Sign h x y) (hx : x+y≤3*h) (hy : y<h) :
    x=y ∨ x=y+h ∨ x=y+2*h ∨ x=0 ∧ y=0 ∨ x+y=h ∨ x+y=2*h ∨ x+y=3*h := by
  rcases s with p|m
  · unfold Nat.ModEq at p
    rw [Nat.mod_eq_of_lt hy] at p
    have := threeFold h x (by omega)
    omega
  · unfold Nat.ModEq at m
    rw [Nat.zero_mod] at m
    have := threeFold h (x+y) hx
    omega

lemma inverse (hh : 1<h) (cop : k.Coprime h) :
    ∃ a d : ℕ, 1≤a ∧ h=2*a+d ∧ a*2≤h ∧ Sign h (a*k) 1 := by
  have : NeZero h := ⟨by omega⟩
  let b := ((k:ZMod h)⁻¹).val
  have lb : b<h := ZMod.val_lt _
  have mod : b*k ≡ 1 [MOD h] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    unfold b
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,Nat.cast_one,mul_comm]
    exact ZMod.coe_mul_inv_eq_one k cop
  have pos : 0<b := by
    by_contra! u
    have e := show b=0 by omega
    rw [e,Nat.zero_mul] at mod
    have := mod.eq_of_lt_of_lt (by omega) hh
    omega
  by_cases small : b*2≤h
  · exact ⟨b,h-2*b,by omega,by omega,small,.inl mod⟩
  · have pair : b*k+(h-b)*k ≡ 0 [MOD h] := by
      rw [← Nat.add_mul,show b+(h-b)=h by omega]
      exact (dvd_mul_right h k).modEq_zero_nat
    exact ⟨h-b,h-2*(h-b),by omega,by omega,by omega,
      Sign.flip (Or.inl mod : Sign h (b*k) 1) pair⟩

lemma inverse_d {d t : ℕ} (size : h=2*a+d) (s : Sign h (a*(2*t)) 1) :
    Sign h (d*t) 1 ∧ a.gcd d=1 := by
  constructor
  · apply s.flip
    rw [← Nat.mul_assoc,Nat.mul_comm a 2,← Nat.add_mul,← size]
    exact (dvd_mul_right h t).modEq_zero_nat
  · apply Nat.eq_one_of_dvd_one
    rw [← show a.gcd h=1 from s.coprime]
    apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    rw [size]
    exact Nat.dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2)
      (Nat.gcd_dvd_right _ _)

lemma tripleLine (s : Sign h (a*k) 1) (_hh : 9≤h) (odd : h%2=1)
    (hk : 6≤k) (ke : k%2=0) (lt : k<h) (ha : 4≤a) (eq : 3*a=h+3) :
    k=a-1+1 ∨ k+1=a-1 := by
  have congr : a*k*3 ≡ 3*k [MOD h] := by
    rw [Nat.mul_right_comm,Nat.mul_comm a 3,eq,Nat.add_mul]
    exact Nat.ModEq.trans ((dvd_mul_right h k).modEq_zero_nat.add_right _) (by simp [Nat.ModEq])
  have u := (s.mult 3).replace congr
  rw [Nat.one_mul] at u
  have notLast : k+1≠h := by
    intro last
    have pair : a*k+a ≡ 0 [MOD h] := by
      rw [← Nat.mul_succ,show k.succ=h by omega]
      exact (dvd_mul_left h a).modEq_zero_nat
    have := (s.flip pair).below (by omega) (by omega)
    omega
  have := u.small (by omega) (by omega)
  omega

end OddHeight
#print axioms OddHeight.inverse
#print axioms OddHeight.inverse_d
#print axioms OddHeight.tripleLine

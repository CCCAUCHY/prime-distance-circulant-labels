import OSBounded

namespace OddSlope
open ColumnTransfer

-- The reduction also works with this consequence of DHL[50,2] alone.
theorem using_pair (all : ∀ v : ℕ, 1 ≤ v → v ≤ 85 → Cases (6*v))
    (q t r h : ℕ) (hq : 1 ≤ q) (ht : 2 ≤ t) (hr : 2 ≤ r)
    (target : Target q t h) (gap : PairAbove (2000*(t+1))) : PD (h*r) (t*r) := by
  obtain ⟨p,v,hp,hv,hi,a,b⟩ := gap
  exact via_pair q t r h p (6*v) hq ht hr target (all v hv hi) hp a b

theorem integer_of_nat (q t r h ε : ℤ) (hq : 1 ≤ q) (ht : 2 ≤ t) (hr : 2 ≤ r)
    (sign : ε = -1 ∨ ε = 1) (line : h=(2*q+1)*t+ε)
    (proved : 1 ≤ q.toNat → 2 ≤ t.toNat → 2 ≤ r.toNat →
      Target q.toNat t.toNat h.toNat → PD (h.toNat*r.toNat) (t.toNat*r.toNat)) :
    ∃ a : ZMod (h*r).toNat → ℤ, Function.Injective a ∧
      ∀ x : ZMod (h*r).toNat, ∀ s : ℤ, s=1 ∨ s=t*r →
        Nat.Prime (a (x+(s:ZMod (h*r).toNat)) - a x).natAbs := by
  have t0 : 0 ≤ t := by omega
  have r0 : 0 ≤ r := by omega
  have h0 : 0 ≤ h := by
    have m := mul_le_mul_of_nonneg_right (show 1≤2*q+1 by omega) t0
    rw [one_mul] at m
    omega
  have prod : ((2*q+1)*t).toNat=(2*q.toNat+1)*t.toNat := by
    rw [Int.toNat_mul (by omega) t0,show (2*q+1).toNat=2*q.toNat+1 by omega]
  have e : Target q.toNat t.toNat h.toNat := by unfold Target; omega
  rw [Int.toNat_mul h0 r0]
  obtain ⟨a,inj,g⟩ := proved (by omega) (by omega) (by omega) e
  refine ⟨a,inj,?_⟩
  intro x s hs
  rcases hs with e|e
  · rw [e]
    simpa using g x 1 (Or.inl rfl)
  · rw [e]
    have cast : (↑(t*r) : ZMod (h.toNat*r.toNat)) =
        (↑(t.toNat*r.toNat) : ZMod (h.toNat*r.toNat)) := by
      rw [← Int.toNat_mul t0 r0,← Int.cast_natCast, Int.toNat_of_nonneg (mul_nonneg t0 r0)]
    rw [cast]
    exact g x _ (Or.inr rfl)

theorem million_integer (q t r h ε : ℤ) (hq : 1 ≤ q) (ht : 2 ≤ t) (hi : t ≤ 1000000)
    (hr : 2 ≤ r) (sign : ε = -1 ∨ ε = 1) (line : h=(2*q+1)*t+ε) :
    ∃ a : ZMod (h*r).toNat → ℤ, Function.Injective a ∧
      ∀ x : ZMod (h*r).toNat, ∀ s : ℤ, s=1 ∨ s=t*r →
        Nat.Prime (a (x+(s:ZMod (h*r).toNat)) - a x).natAbs :=
  integer_of_nat q t r h ε hq ht hr sign line
    (fun a b c e => million _ _ _ _ a b (by omega) c e)

end OddSlope
#check OddSlope.million_integer
#print axioms OddSlope.million_integer

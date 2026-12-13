import W3Lift

/- Exact width-three contract. Width extension is intentionally left out. -/
namespace WidthThree

open ColumnTransfer DoubleEven OddHeight

theorem pd (gt : WideForms) {h t : ℕ}
    (ho : h%2=1) (te : t%2=0) (lo : 8 ≤ t) (ha : 2*t+5 ≤ h)
    (cop : Nat.gcd h t=1) (hm : ¬t ∣ h-1) (hp : ¬t ∣ h+1) :
    PD (3*h) (3*t) := by
  have data := w3_data ho te lo ha cop hm hp
  obtain ⟨f,J,c,hj⟩ := data.full_height
  obtain ⟨X,hx⟩ := f.w3_solve gt data c hj
  exact f.w3_realize data c hx

theorem signed (gt : WideForms) {h t : ℕ}
    (ho : h%2=1) (te : t%2=0) (lo : 8 ≤ t) (ha : 2*t+5 ≤ h)
    (cop : Nat.gcd h t=1) (hm : ¬t ∣ h-1) (hp : ¬t ∣ h+1) :
    ∃ F : ZMod (3*h) → ℤ, Function.Injective F ∧
      ∀ x s : ZMod (3*h),
        (s=1 ∨ s= -1 ∨ s=((3*t : ℕ) : ZMod (3*h)) ∨ s= -((3*t : ℕ) : ZMod (3*h))) →
        Nat.Prime (F (x+s)-F x).natAbs :=
  signed_of_pd (pd gt ho te lo ha cop hm hp)

end WidthThree

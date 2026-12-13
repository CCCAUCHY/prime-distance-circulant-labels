import OddSeeds

namespace TwoThree

def Bounded (k d : ℕ) : Prop :=
  let n := 2*k+3
  ∃ a : ZMod n → ℤ, Function.Injective a ∧
    ∀ i : ZMod n, ∀ s : ℕ, s = 1 ∨ s = k →
      let r := (a (i+(s:ZMod n)) - a i).natAbs
      r.Prime ∧ r ≤ d

theorem index_step {n : ℕ} [NeZero n] (hn : 11 ≤ n) (i : ZMod n) (s : ℕ)
    (hs : s = 2 ∨ s = 3) : Step n i.val (i + (s : ZMod n)).val := by
  have hi := ZMod.val_lt i
  rw [ZMod.val_add,ZMod.val_natCast,Nat.mod_eq_of_lt (show s < n by omega)]
  unfold Step
  by_cases h : i.val+s < n
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (show n ≤ i.val+s by omega),
        Nat.mod_eq_of_lt (show i.val+s-n < n by omega)]
    omega

theorem two_three (n : ℕ) (hn : 11 ≤ n) (odd : Odd n) :
    ∃ a : ZMod n → ℤ, Function.Injective a ∧
      ∀ i : ZMod n, ∀ s : ℕ, s = 2 ∨ s = 3 →
        let d := (a (i+(s:ZMod n)) - a i).natAbs
        d.Prime ∧ d ≤ 17 := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨r,hr⟩ := odd
  obtain ⟨w,hw⟩ := covered n hn (by omega)
  refine ⟨fun i => (w i.val : ℤ),?_,?_⟩
  · intro i j e
    change (w i.val : ℤ) = (w j.val : ℤ) at e
    exact ZMod.val_injective n (hw.inj _ _ (ZMod.val_lt i) (ZMod.val_lt j) (by omega))
  · intro i s hs
    have h := ediff (hw.edges _ _ (ZMod.val_lt i) (ZMod.val_lt _) (index_step hn i s hs))
    change Nat.Prime ((w (i+(s:ZMod n)).val : ℤ)-w i.val).natAbs ∧
      ((w (i+(s:ZMod n)).val : ℤ)-w i.val).natAbs ≤ 17
    rw [show ((w (i+(s:ZMod n)).val : ℤ)-w i.val).natAbs =
        ((w i.val:ℤ)-w (i+(s:ZMod n)).val).natAbs by omega]
    exact h

theorem pullback (k n : ℕ) (e : 2*k+3=n) (hn : 11 ≤ n)
    (odd : Odd n) :
    ∃ a : ZMod n → ℤ, Function.Injective a ∧
      ∀ i : ZMod n, ∀ s : ℕ, s = 1 ∨ s = k →
        let d := (a (i+(s:ZMod n)) - a i).natAbs
        d.Prime ∧ d ≤ 17 := by
  obtain ⟨w,hw,good⟩ := two_three n hn odd
  have inv : ((k+2:ℕ) : ZMod n) * 2 = 1 := by
    calc
      _ = (((k+2)*2:ℕ) : ZMod n) := by rw [Nat.cast_mul,Nat.cast_ofNat]
      _ = ((n+1:ℕ) : ZMod n) := by rw [show (k+2)*2=n+1 by omega]
      _ = 1 := by rw [Nat.cast_add,ZMod.natCast_self,zero_add,Nat.cast_one]
  have rel : (2 : ZMod n) * (k:ZMod n) + ((3:ℕ) : ZMod n) = 0 := by
    calc
      _ = ((2*k+3:ℕ) : ZMod n) := by simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      _ = 0 := by rw [e,ZMod.natCast_self]
  refine ⟨fun i => w (2*i),?_,?_⟩
  · intro i j he
    have eq : 2*i = 2*j := hw he
    have eq' := congrArg (fun x : ZMod n => ((k+2:ℕ) : ZMod n) * x) eq
    simpa only [← mul_assoc,inv,one_mul] using eq'
  · intro i s hs
    change Nat.Prime (w (2*(i+(s:ZMod n))) - w (2*i)).natAbs ∧
      (w (2*(i+(s:ZMod n))) - w (2*i)).natAbs ≤ 17
    rcases hs with hh|hh <;> subst s
    · simpa only [mul_add,Nat.cast_one,mul_one,Nat.cast_ofNat]
        using good (2*i) 2 (.inl rfl)
    · have g := good (2*(i+(k:ZMod n))) 3 (.inr rfl)
      have rev : 2*(i+(k:ZMod n)) + ((3:ℕ):ZMod n) = 2*i := by
        rw [mul_add,add_assoc,rel,add_zero]
      rw [rev] at g
      rw [show (w (2*(i+(k:ZMod n))) - w (2*i)).natAbs =
          (w (2*i) - w (2*(i+(k:ZMod n)))).natAbs by omega]
      exact g

theorem upper (k : ℕ) (hk : 4 ≤ k) : Bounded k 17 :=
  pullback k (2*k+3) rfl (by omega) ⟨k+1,by omega⟩

end TwoThree

#print axioms TwoThree.two_three
#print axioms TwoThree.pullback
#print axioms TwoThree.upper

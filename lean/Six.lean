import SixSeeds

namespace Six

theorem covered (n : ℕ) (hn : 15 ≤ n) (ne : n ≠ 18) : ∃ w, Ready n w := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < 27 ∨ n = 30
    · have disj : n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 30 := by omega
      rcases disj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨w15,seed15⟩
      · exact ⟨w16,seed16⟩
      · exact ⟨w17,seed17⟩
      · exact ⟨w19,seed19⟩
      · exact ⟨w20,seed20⟩
      · exact ⟨w21,seed21⟩
      · exact ⟨w22,seed22⟩
      · exact ⟨w23,seed23⟩
      · exact ⟨w24,seed24⟩
      · exact ⟨w25,seed25⟩
      · exact ⟨w26,seed26⟩
      · exact ⟨w30,seed30⟩
    · obtain ⟨w,hw⟩ := ih (n-12) (by omega) (by omega) (by omega)
      have e := extend hw
      rw [Nat.sub_add_cancel (show 12 ≤ n by omega)] at e
      exact ⟨_,e⟩

theorem all_lengths (n : ℕ) (hn : 14 ≤ n) : ∃ w, OK n w := by
  by_cases h : n = 14
  · subst n; exact ⟨w14,seed14⟩
  by_cases e : n = 18
  · subst n; exact ⟨w18,seed18⟩
  obtain ⟨w,hw⟩ := covered n (by omega) e
  exact ⟨w,hw.toOK⟩

theorem index_step {n : ℕ} [NeZero n] (hn : 14 ≤ n) (i : ZMod n) (s : ℕ)
    (hs : s = 1 ∨ s = 6) : Step n i.val (i + (s : ZMod n)).val := by
  have hi := ZMod.val_lt i
  rw [ZMod.val_add,ZMod.val_natCast,Nat.mod_eq_of_lt (show s < n by omega)]
  unfold Step
  by_cases h : i.val+s < n
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (show n ≤ i.val+s by omega),
        Nat.mod_eq_of_lt (show i.val+s-n < n by omega)]
    omega

theorem prime_distance_six (n : ℕ) (hn : 14 ≤ n) :
    ∃ a : ZMod n → ℤ, Function.Injective a ∧
      ∀ i : ZMod n, ∀ s : ℕ, s = 1 ∨ s = 6 →
        let d := (a (i+(s:ZMod n)) - a i).natAbs
        d.Prime ∧ d ≤ 17 := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨w,hw⟩ := all_lengths n hn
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

end Six

#print axioms Six.extend
#print axioms Six.all_lengths
#print axioms Six.prime_distance_six

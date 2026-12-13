import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open Finset

namespace ThreeEntry.Elementary

-- A common multiple of [1,2m] is at least 2^m.
def fac : ℕ → ℕ
  | 0 => 1
  | i+1 => fac i * (i+1)

def ramp (j : ℕ) : ℕ → ℕ
  | 0 => j
  | i+1 => ramp j i * (j+(i+1))

lemma fac_pos (i : ℕ) : 0<fac i := by
  induction i with
  | zero => decide
  | succ i h => exact Nat.mul_pos h (Nat.succ_pos i)

lemma ramp_pos {j : ℕ} (hj : 1≤j) (i : ℕ) : 0<ramp j i := by
  induction i with
  | zero => exact hj
  | succ i h => exact Nat.mul_pos h (show 0<j+(i+1) by omega)

lemma ramp_move (j i : ℕ) : j * ramp (j+1) i = ramp j i * (j+(i+1)) := by
  induction i with
  | zero => rfl
  | succ i h =>
    simp only [ramp]
    rw [← Nat.mul_assoc,h]
    rw [show j+1+(i+1)=j+(i+1+1) by omega]

lemma ramp_dvd {M N : ℕ} (H : ∀ j : ℕ, 1≤j → j≤N → j ∣ M)
    (i j : ℕ) (hj : 1≤j) (hi : j+i≤N) : ramp j i ∣ M * fac i := by
  induction i generalizing j with
  | zero => simpa [fac,ramp] using H j hj hi
  | succ i ih =>
    obtain ⟨r,hr⟩ := ih j hj (by omega)
    obtain ⟨s,hs⟩ := ih (j+1) (by omega) (by omega)
    have eq : j*r=(j+(i+1))*s := by
      apply Nat.mul_left_cancel (ramp_pos hj i)
      calc
        ramp j i * (j*r) = j * (ramp j i * r) := by ac_rfl
        _ = j * (ramp (j+1) i * s) := by rw [← hr,hs]
        _ = _ := by rw [← Nat.mul_assoc, ramp_move,Nat.mul_assoc]
    refine ⟨r-s,?_⟩
    rw [fac,ramp,← Nat.mul_assoc,hr,Nat.mul_assoc,Nat.mul_assoc]
    congr 1
    rw [Nat.mul_sub,← eq,Nat.add_mul,Nat.mul_comm r (i+1)]
    omega

lemma ramp_lower (i j : ℕ) (hj : 1≤j) (hi : i≤j) : 2^i * fac i ≤ ramp j i := by
  induction i with
  | zero => simpa [fac,ramp] using hj
  | succ i ih =>
    rw [ramp,Nat.pow_succ,fac]
    calc
      _ = 2^i * fac i * (2 * (i+1)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul (ih (by omega)) (by omega)

lemma multiple_lower {m M : ℕ} (hm : 1≤m) (pos : 0<M)
    (H : ∀ j : ℕ, 1≤j → j≤m+m → j ∣ M) : 2^m ≤ M := by
  apply Nat.le_of_mul_le_mul_right _ (fac_pos m)
  exact (ramp_lower m m hm (le_refl _)).trans
    (Nat.le_of_dvd (Nat.mul_pos pos (fac_pos m)) (ramp_dvd H m m hm (le_refl _)))

def primes (N : ℕ) := (range (N+1)).filter Nat.Prime

lemma prime_mem {N p : ℕ} (h : p ∈ primes N) : p≤N ∧ p.Prime := by
  obtain ⟨lt,hp⟩ := mem_filter.mp h
  exact ⟨Nat.le_of_lt_succ (mem_range.mp lt),hp⟩

def block (N : ℕ) := ∏ p ∈ primes N, p

lemma block_bounds (N : ℕ) : 1≤block N ∧ block N ≤ N^(primes N).card := by
  constructor
  · have h : (∏ _p ∈ primes N, (1:ℕ)) ≤ block N :=
      prod_le_prod (fun p hp => (prime_mem hp).2.pos)
    simpa using h
  · have h : block N ≤ (∏ _p ∈ primes N, N) :=
      prod_le_prod (fun p hp => (prime_mem hp).1)
    simpa using h

lemma power_multiple (N l x : ℕ) (hx : 1≤x) (h : x≤2^l) (bound : x≤N) :
    x ∣ block N ^ l := by
  induction l generalizing x with
  | zero =>
    have : x=1 := by simp only [Nat.pow_zero] at h; omega
    rw [this]
    exact one_dvd _
  | succ l ih =>
    by_cases one : x=1
    · rw [one]
      exact one_dvd _
    obtain ⟨p,hp,div⟩ := Nat.exists_prime_and_dvd one
    have he := Nat.mul_div_cancel' div
    have le : x/p≤2^l := by
      have b := Nat.mul_le_mul_right (x/p) hp.two_le
      rw [Nat.pow_succ] at h
      omega
    have t : p ∣ block N := by
      have m : p ∈ primes N := mem_filter.mpr ⟨mem_range.mpr
        (Nat.lt_succ_of_le ((Nat.le_of_dvd hx div).trans bound)),hp⟩
      exact dvd_prod_of_mem (fun i => i) m
    have u := ih (x/p) (Nat.div_pos (Nat.le_of_dvd hx div) hp.pos)
      le ((Nat.div_le_self x p).trans bound)
    have c := Nat.mul_dvd_mul t u
    rw [he,Nat.mul_comm (block N)] at c
    rw [Nat.pow_succ]
    exact c

theorem prime_count (k : ℕ) (hk : 1≤k) :
    2^k ≤ 2*(k*k)*(primes (2^k)).card := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
  let N := 2^(l+1)
  have twice : 2^l+2^l = N := by unfold N; rw [Nat.pow_succ]; omega
  have h : 2^(2^l) ≤ block N ^ (l+1) := by
    apply multiple_lower (Nat.pow_pos (by decide)) (Nat.pow_pos (block_bounds N).1)
    intro j hj b
    rw [twice] at b
    exact power_multiple N _ j hj b b
  have t := h.trans (Nat.pow_le_pow_left (block_bounds N).2 (l+1))
  have p : 2^l ≤ ((l+1)*(primes N).card)*(l+1) := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    rw [Nat.pow_mul,Nat.pow_mul]
    exact t
  calc
    2^(l+1) = 2 * 2^l := by rw [Nat.pow_succ,Nat.mul_comm]
    _ ≤ 2 * (((l+1)*(primes N).card)*(l+1)) := Nat.mul_le_mul_left _ p
    _ = _ := by unfold N; simp only [Nat.succ_eq_add_one]; ac_rfl

end ThreeEntry.Elementary

#print axioms ThreeEntry.Elementary.prime_count

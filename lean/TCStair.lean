import TCPrime
import TCFiber

namespace ThreeEntry.Elementary
open Finset

-- Only intervals of increments and their complements are needed.
structure Stair (S : Finset ℕ) (d P : ℕ) (U : ℕ → ℕ) : Prop where
  start : U 0 = 0
  inc : ∀ i j, i<j → j≤d → U i<U j
  inner : ∀ i j, i≤j → j≤d → P+U j-U i ∈ S
  outer : ∀ i j, i≤j → j≤d → (P+U d+U i)-U j ∈ S

lemma Stair.mono {S d P U} (h : Stair S d P U) {i j : ℕ} (a : i≤j) (b : j≤d) :
    U i≤U j := by
  rcases Nat.eq_or_lt_of_le a with rfl|lt
  · exact Nat.le_refl _
  · exact (h.inc _ _ lt b).le

lemma stair_step {S d P U u} (h : Stair (shift S u) d P U) :
    ∃ V, Stair S (d+1) P V := by
  let V := fun i => if i≤d then U i else U d+(u+1)
  have stay {i : ℕ} (hi : i≤d) : V i = U i := ite_eq_left hi
  have top : V (d+1) = U d+(u+1) := ite_eq_right (by omega)
  have base : P∈S := by
    have f := (mem_filter.mp (h.inner 0 0 (by omega) (by omega))).1
    simpa using f
  refine ⟨V,(stay (by omega)).trans h.start,?_,?_,?_⟩
  · intro i j lt hj
    rw [stay (show i≤d by omega)]
    by_cases l : j≤d
    · rw [stay l]
      exact h.inc _ _ lt l
    · rw [show j=d+1 by omega,top]
      have m := h.mono (show i≤d by omega) (le_refl _)
      omega
  · intro i j le hj
    by_cases l : j≤d
    · rw [stay l,stay (le.trans l)]
      exact (mem_filter.mp (h.inner i j le l)).1
    · rw [show j=d+1 by omega,top]
      by_cases a : i≤d
      · have m := h.mono a (le_refl _)
        rw [stay a,show P+(U d+(u+1))-U i=P+U d-U i+(u+1) by omega]
        exact (mem_filter.mp (h.inner i d a (le_refl _))).2
      · rw [show i=d+1 by omega,top,Nat.add_sub_cancel]
        exact base
  · intro i j le hj
    rw [top]
    by_cases l : j≤d
    · have m := h.mono l (le_refl _)
      rw [stay l,stay (le.trans l),show P+(U d+(u+1))+U i-U j=
          P+U d+U i-U j+(u+1) by omega]
      exact (mem_filter.mp (h.outer i j le l)).2
    · rw [show j=d+1 by omega,top]
      by_cases a : i≤d
      · rw [stay a,show P+(U d+(u+1))+U i-(U d+(u+1))=P+U i by omega]
        have c := (mem_filter.mp (h.inner 0 i (by omega) a)).1
        simpa only [h.start,Nat.sub_zero] using c
      · rw [show i=d+1 by omega,top,Nat.add_sub_cancel,← Nat.add_assoc]
        have c := (mem_filter.mp (h.inner 0 d (by omega) (le_refl _))).2
        simpa only [h.start,Nat.sub_zero] using c

lemma stair_exists (k d b : ℕ) (S : Finset ℕ) (lim : ∀ x ∈ S, x≤2^k)
    (many : 2^k ≤ 2^b*S.card) (large : (b+2)*2^d ≤ k) :
    ∃ P U, Stair S d P U := by
  induction d generalizing b S with
  | zero =>
    have pos : 0 < S.card := by
      by_contra! e
      rw [show S.card=0 by omega,Nat.mul_zero] at many
      have g : 0<2^k := Nat.pow_pos (by decide)
      omega
    obtain ⟨P,hP⟩ := card_pos.mp pos
    refine ⟨P,fun _ => 0,rfl,?_,?_,?_⟩
    · intro i j a c
      omega
    · intro i j _ _
      simpa
    · intro i j _ _
      simpa
  | succ d ih =>
    have enough : 2*2^b ≤ 2^k := by
      have p := Nat.le_mul_of_pos_right (b+2) (Nat.pow_pos (n:=d+1) (by decide : 0<2))
      rw [Nat.mul_comm,← Nat.pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    obtain ⟨u,t⟩ := denser lim (Nat.pow_pos (by decide)) enough many
    have next : 2^(2*b+2)=4*(2^b*2^b) := by
      rw [Nat.pow_add,Nat.two_mul,Nat.pow_add,Nat.mul_comm _ (2^2)]
    rw [← next] at t
    have lo : (2*b+2+2)*2^d ≤ k := by
      rw [show 2*b+2+2=(b+2)*2 by omega,Nat.mul_assoc,Nat.mul_comm 2,← Nat.pow_succ]
      exact large
    obtain ⟨P,U,h⟩ := ih (2*b+2) (shift S u) (fun x hx => lim x (mem_filter.mp hx).1) t lo
    exact ⟨P,stair_step h⟩

lemma exp_bound (d : ℕ) : 4*d+13 ≤ 2^(d+5) := by
  induction d with
  | zero => decide
  | succ d h =>
    rw [show d.succ+5=d+5+1 by omega,Nat.pow_succ]
    omega

def cap (d : ℕ) := 2^(2^(2*d+5))

theorem prime_stair (d : ℕ) : ∃ P U, Stair (primes (cap d)) d P U := by
  let a := 2*d+5
  let k := 2^a
  have init : 2^(2*a+1)=2*(k*k) := by
    unfold k
    rw [Nat.pow_succ,Nat.two_mul,Nat.pow_add,Nat.mul_comm]
  have large : (2*a+1+2)*2^d ≤ k := by
    have p := Nat.mul_le_mul_right (2^d) (exp_bound d)
    rw [← Nat.pow_add] at p
    unfold k a
    rw [show 2*(2*d+5)+1+2=4*d+13 by omega,show 2*d+5=d+5+d by omega]
    exact p
  apply stair_exists k d (2*a+1) _ (fun x h => (prime_mem h).1) _ large
  rw [init]
  exact prime_count k (Nat.pow_pos (by decide))

end ThreeEntry.Elementary
#print axioms ThreeEntry.Elementary.prime_stair

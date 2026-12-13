import TCStair
import ETHeight

namespace ThreeEntry.Elementary
open ColumnTransfer

def word (n P : ℕ) (U : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i%2=0 then U (i/2) else P+U (n-1-i/2)

theorem from_stair {n m P : ℕ} {U : ℕ → ℕ}
    (hm : 2≤m) (size : 2*m≤n) (even : n%2=0) (odd : m%2=1)
    (h : Stair (primes (cap n)) n P U) :
    EvenTwo.Lift n m (P+U n) (word n P U) := by
  have pp : P.Prime := by
    have r := (prime_mem (h.inner 0 0 (le_refl _) (by omega))).2
    simpa only [h.start,Nat.add_zero,Nat.sub_zero] using r
  have top : (P+U n).Prime := by
    have r := (prime_mem (h.inner 0 n (by omega) (le_refl _))).2
    simpa only [h.start,Nat.sub_zero] using r
  have pos := pp.pos
  have apart (i j : ℕ) (hi : i<n) (hj : j<n) :
      U (i/2)<P+U (n-1-j/2) ∧ Good (U (i/2)) (P+U (n-1-j/2)) := by
    have a : i/2 < n-1-j/2 := by omega
    have b : n-1-j/2 ≤ n := by omega
    have c := h.inc _ _ a b
    have q := (prime_mem (h.inner _ _ a.le b)).2
    refine ⟨by omega,?_⟩
    unfold Good
    rw [show ((U (i/2):ℤ)-↑(P+U (n-1-j/2))).natAbs=P+U (n-1-j/2)-U (i/2) by omega]
    exact q
  have unique (i j : ℕ) (hi : i≤n) (hj : j≤n) (e : U i=U j) : i=j := by
    rcases lt_trichotomy i j with lt|eq|gt
    · have f := h.inc i j lt hj
      omega
    · exact eq
    · have f := h.inc j i gt hi
      omega
  refine ⟨hm,size,top,?_,?_,?_,?_,?_⟩
  · intro i j hi hj eq
    unfold word at eq
    split_ifs at eq with e f
    · have u := unique (i/2) (j/2) (by omega) (by omega) eq
      omega
    · have u := (apart i j hi hj).1
      omega
    · have u := (apart j i hj hi).1
      omega
    · have u := unique (n-1-i/2) (n-1-j/2) (by omega) (by omega) (Nat.add_left_cancel eq)
      omega
  · intro i j hi hj step
    unfold EvenTwo.Original Jump at step
    unfold word
    split_ifs with e f
    · omega
    · exact (apart i j hi hj).2
    · exact (apart j i hj hi).2.symm
    · omega
  · intro i hi _
    unfold word
    split
    · have u := h.inc (i/2) n (by omega) (le_refl _)
      omega
    · have u := h.inc (n-1-i/2) n (by omega) (le_refl _)
      omega
  · have q := (prime_mem (h.outer 0 ((m-1)/2) (by omega) (by omega))).2
    have b := h.mono (show (m-1)/2 ≤ n by omega) (le_refl _)
    unfold word Good
    rw [ite_eq_left (show (m-1)%2=0 by omega),ite_eq_left (by decide : 0%2=0)]
    change Nat.Prime ((U ((m-1)/2):ℤ)-↑(P+U n+U 0)).natAbs
    rw [show ((U ((m-1)/2):ℤ)-↑(P+U n+U 0)).natAbs=P+U n+U 0-U ((m-1)/2) by omega]
    exact q
  · let i := n-1-(n-1)/2
    let j := n-1-(n-m)/2
    have a : i≤j := by unfold i j; omega
    have b : j≤n := by unfold j; omega
    have q := (prime_mem (h.outer i j a b)).2
    have c := h.mono b (le_refl _)
    unfold word Good
    rw [ite_eq_right (show (n-1)%2≠0 by omega),ite_eq_right (show (n-m)%2≠0 by omega)]
    change Nat.Prime (((P+U n+(P+U i):ℕ):ℤ)-↑(P+U j)).natAbs
    rw [show (((P+U n+(P+U i):ℕ):ℤ)-↑(P+U j)).natAbs=P+U n+U i-U j by omega]
    exact q

theorem entry {n m : ℕ} (hm : 2≤m) (size : 2*m≤n) (even : n%2=0) (odd : m%2=1) :
    EvenTwo.Entry n m := by
  obtain ⟨P,U,h⟩ := prime_stair n
  exact ⟨_,_,from_stair hm size even odd h⟩

end ThreeEntry.Elementary

namespace ThreeEntry

theorem entries_free (t : ℕ) (ht : 5≤t) (odd : t%2=1) :
    EvenTwo.Entry (6*t+6) (3*t) ∧ EvenTwo.Entry (12*t-6) (3*t) :=
  ⟨Elementary.entry (by omega) (by omega) (by omega) (by omega),
   Elementary.entry (by omega) (by omega) (by omega) (by omega)⟩

end ThreeEntry

#check ThreeEntry.entries_free
#print axioms ThreeEntry.Elementary.from_stair
#print axioms ThreeEntry.Elementary.entry
#print axioms ThreeEntry.entries_free

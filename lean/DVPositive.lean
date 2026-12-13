import DVCore
import CTTransfer

namespace DivisiblePD
open ColumnTransfer

def readWord (l : List ℕ) (i : ℕ) : ℕ := l[i]?.getD 0

abbrev Test (n c : ℕ) (w : ℕ → ℕ) :=
  ∀ i j : Fin n, (w i.val = w j.val → i.val=j.val) ∧
    (Step n c i.val j.val → Good (w i.val) (w j.val))

abbrev SeedTest (n c p : ℕ) (w : ℕ → ℕ) :=
  Test n c w ∧ 2 ≤ c ∧ 2*c ≤ n ∧ p.Prime ∧
    (∀ i : Fin n, i.val<c ∨ n ≤ i.val+c → w i.val < p) ∧
    Good (w (c-1)) (p+w 0) ∧ Good (p+w (n-1)) (w (n-c))

theorem checked {n c : ℕ} {w : ℕ → ℕ} (h : Test n c w) : OK n c w :=
  ⟨fun i j hi hj => (h ⟨i,hi⟩ ⟨j,hj⟩).1, fun i j hi hj => (h ⟨i,hi⟩ ⟨j,hj⟩).2⟩

theorem seed_checked {n c p : ℕ} {w : ℕ → ℕ} (h : SeedTest n c p w) : Ready n c p w := by
  obtain ⟨a,b,d,e,f,g,j⟩ := h
  exact ⟨checked a,b,d,e,fun i hi => f ⟨i,hi⟩,g,j⟩

theorem base22 : Ready (2*2) 2 19 (readWord [0,2,7,5]) := by
  apply seed_checked
  decide +kernel

theorem base52 : Ready (5*2) 2 19 (readWord [0,2,19,21,16,14,9,12,7,5]) := by
  apply seed_checked
  decide +kernel

theorem base23 : Ready (2*3) 3 19 (readWord [0,3,6,13,8,11]) := by
  apply seed_checked
  decide +kernel

theorem base33 : Ready (3*3) 3 19 (readWord [0,5,16,19,12,14,17,10,3]) := by
  apply seed_checked
  decide +kernel

theorem base34 : OK (3*4) 4 (readWord [0,2,7,14,11,4,9,16,13,15,12,19]) := by
  apply checked
  decide +kernel

theorem width_two (h : ℕ) (hh : 2 ≤ h) (ne : h ≠ 3) : PD (h*2) 2 := by
  by_cases ev : h%2=0
  · exact from_seed (b:=2) base22 (by omega)
  · exact from_seed (b:=5) base52 (by omega)

theorem width_three (h : ℕ) (hh : 2 ≤ h) : PD (h*3) 3 := by
  by_cases ev : h%2=0
  · exact from_seed (b:=2) base23 (by omega)
  · exact from_seed (b:=3) base33 (by omega)

theorem add_columns {h k c : ℕ} (hh : 2 ≤ h) (hc : 2 ≤ c) (base : PD (h*c) c)
    (eq : k=c+2*((k-c)/2)) : PD (h*k) k := by
  have a := transfer h 1 c ((k-c)/2) (by decide) hh hc (by simpa only [one_mul] using base)
  rw [eq]
  simpa only [one_mul] using a

theorem positive (h k : ℕ) (hh : 2 ≤ h) (hk : 2 ≤ k)
    (good : (h,k) ≠ (3,2)) : PD (h*k) k := by
  by_cases ev : k%2=0
  · by_cases h3 : h=3
    · subst h
      have ne : k≠2 := fun e => good (by rw [e])
      exact add_columns (c:=4) hh (by decide) (of_ok (by decide) (by decide) base34) (by omega)
    · exact add_columns hh (by decide) (width_two h hh h3) (by omega)
  · exact add_columns hh (by decide) (width_three h hh) (by omega)

end DivisiblePD

#check DivisiblePD.positive
#print axioms DivisiblePD.width_two
#print axioms DivisiblePD.width_three
#print axioms DivisiblePD.base34
#print axioms DivisiblePD.positive

import DRCore

namespace DoubleRing
open ColumnTransfer

abbrev Test (h : ℕ) (w : Layers) :=
  7 ≤ h ∧
  (∀ b : Fin 2, ∀ i : Fin h, ∀ c : Fin 2, ∀ j : Fin h,
    w b i = w c j → b.val=c.val ∧ i.val=j.val) ∧
  (∀ b : Fin 2, ∀ i j : Fin h, Jump h i j 1 → Edge (w b i) (w (1-b.val) j)) ∧
  (∀ b : Fin 2, ∀ i j : Fin h, Jump h i j 3 → Edge (w b i) (w b j)) ∧
  (∀ b : Fin 2, ∀ i : Fin h, i.val<3 ∨ h ≤ i.val+3 → w b i < 17) ∧
  (∀ b : Fin 2, Edge (w b 2) (17+w (1-b.val) 0)) ∧
  (∀ b : Fin 2, Edge (17+w b (h-1)) (w (1-b.val) (h-3)))

theorem checked {h w} (e : Test h w) : Ready h w := by
  obtain ⟨hn,inj,a,v,l,x,y⟩ := e
  exact ⟨hn,fun b i c j hb hi hc hj => inj ⟨b,hb⟩ ⟨i,hi⟩ ⟨c,hc⟩ ⟨j,hj⟩,
    fun b i j hb hi hj => a ⟨b,hb⟩ ⟨i,hi⟩ ⟨j,hj⟩,
    fun b i j hb hi hj => v ⟨b,hb⟩ ⟨i,hi⟩ ⟨j,hj⟩,
    fun b i hb hi => l ⟨b,hb⟩ ⟨i,hi⟩,
    fun b hb => x ⟨b,hb⟩,fun b hb => y ⟨b,hb⟩⟩

def read (X Y : List ℕ) (b i : ℕ) : ℕ := (if b=0 then X else Y)[i]?.getD 0

set_option maxHeartbeats 2000000

def w7 : Layers := read [0,9,5,17,11,16,10] [7,3,6,18,14,8,13]
theorem seed7 : Ready 7 w7 := by
  apply checked
  decide +kernel

def w9 : Layers := read [0,12,16,2,5,21,7,10,14] [1,11,15,3,4,18,8,9,13]
theorem seed9 : Ready 9 w9 := by
  apply checked
  decide +kernel

def w11 : Layers := read [0,1,14,2,20,16,19,18,13,12,11] [8,3,4,25,5,17,23,24,15,6,7]
theorem seed11 : Ready 11 w11 := by
  apply checked
  decide +kernel

theorem all_odd (h : ℕ) (hh : 7 ≤ h) (odd : h%2=1) : ∃ w, Ready h w := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    by_cases small : h<13
    · have cases : h=7 ∨ h=9 ∨ h=11 := by omega
      rcases cases with rfl | rfl | rfl
      · exact ⟨w7,seed7⟩
      · exact ⟨w9,seed9⟩
      · exact ⟨w11,seed11⟩
    obtain ⟨w,g⟩ := ih (h-6) (by omega) (by omega) (by omega)
    have e := extend g
    rw [Nat.sub_add_cancel (show 6 ≤ h by omega)] at e
    exact ⟨_,e⟩

end DoubleRing

#print axioms DoubleRing.all_odd

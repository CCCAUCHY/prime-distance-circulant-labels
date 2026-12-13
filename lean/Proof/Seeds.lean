import Proof.Extension

/-!
Two frames and eight closed seeds. All finite checks use kernel reduction.
The expansion lemma, not a finite search, handles the unbounded parameter.
-/
namespace DistanceFour
def word (xs : List ℤ) : Word := fun k => xs[k]?.getD 0

def a₀ := word [0,7,14,16]
def d₀ := word [11,9,12,5]
def a₁ := word [11,13,0,7]
def d₁ := word [4,6,3,14]

theorem frame₀ : Frame a₀ d₀ := by unfold Frame; decide
theorem frame₁ : Frame a₁ d₁ := by unfold Frame; decide

def seed10 := word [0,7,14,16, 19,24, 11,9,12,5]
def seed11 := word [11,13,0,7, 9,20,17, 4,6,3,14]
def seed12 := word [0,7,14,16, 13,20,1,18, 11,9,12,5]
def seed13 := word [11,13,0,7, 18,15,17,10,21, 4,6,3,14]
def seed14 := word [11,13,0,7, 18,15,2,9,20,17, 4,6,3,14]
def seed15 := word [0,7,14,16, 3,10,21,18,20,15,8, 11,9,12,5]
def seed16 := word [0,7,14,16, 13,20,17,19,24,22,15,8, 11,9,12,5]
def seed17 := word [0,7,14,16, 3,10,21,18,20,13,2,15,22, 11,9,12,5]

set_option maxHeartbeats 4000000 in
theorem fits10 : Fits a₀ d₀ 10 seed10 := by unfold Fits; decide
set_option maxHeartbeats 4000000 in
theorem fits11 : Fits a₁ d₁ 11 seed11 := by unfold Fits; decide
set_option maxHeartbeats 4000000 in
theorem fits12 : Fits a₀ d₀ 12 seed12 := by unfold Fits; decide
set_option maxHeartbeats 4000000 in
theorem fits13 : Fits a₁ d₁ 13 seed13 := by unfold Fits; decide
set_option maxHeartbeats 4000000 in
theorem fits14 : Fits a₁ d₁ 14 seed14 := by unfold Fits; decide
set_option maxHeartbeats 4000000 in
theorem fits15 : Fits a₀ d₀ 15 seed15 := by unfold Fits; decide
set_option maxHeartbeats 4000000 in
theorem fits16 : Fits a₀ d₀ 16 seed16 := by unfold Fits; decide
set_option maxHeartbeats 4000000 in
theorem fits17 : Fits a₀ d₀ 17 seed17 := by unfold Fits; decide

theorem all_sizes (n : ℕ) (hn : 10 ≤ n) : Admits n := by
  let k := (n-10) / 8
  have opts : n=10+8*k ∨ n=11+8*k ∨ n=12+8*k ∨ n=13+8*k ∨
      n=14+8*k ∨ n=15+8*k ∨ n=16+8*k ∨ n=17+8*k := by
    dsimp [k]
    omega
  rcases opts with h|h|h|h|h|h|h|h
  · rw [h]; exact from_seed (by decide) frame₀ fits10 k
  · rw [h]; exact from_seed (by decide) frame₁ fits11 k
  · rw [h]; exact from_seed (by decide) frame₀ fits12 k
  · rw [h]; exact from_seed (by decide) frame₁ fits13 k
  · rw [h]; exact from_seed (by decide) frame₁ fits14 k
  · rw [h]; exact from_seed (by decide) frame₀ fits15 k
  · rw [h]; exact from_seed (by decide) frame₀ fits16 k
  · rw [h]; exact from_seed (by decide) frame₀ fits17 k

end DistanceFour


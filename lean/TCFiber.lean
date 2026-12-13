import CTGrid
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ThreeEntry.Elementary
open Finset

def shift (S : Finset ℕ) (j : ℕ) := S.filter (fun x => x+(j+1) ∈ S)

def sides (S : Finset ℕ) (j : ℕ) :=
  ((shift S j).image fun x => (x,x+(j+1))) ∪
  ((shift S j).image fun x => (x+(j+1),x))

lemma by_difference {S : Finset ℕ} {N : ℕ} (b : ∀ x ∈ S, x ≤ N) :
    S ×ˢ S ⊆ (S.image fun x => (x,x)) ∪ ((range N).biUnion (sides S)) := by
  rintro ⟨x,y⟩ h
  obtain ⟨hx,hy⟩ := mem_product.mp h
  change x ∈ S at hx
  change y ∈ S at hy
  rcases lt_trichotomy x y with lt|eq|gt
  · have f := b y hy
    have r : x + (y-x-1+1) = y := by omega
    refine mem_union.mpr (.inr (mem_biUnion.mpr ⟨y-x-1,mem_range.mpr (by omega),?_⟩))
    apply mem_union.mpr
    left
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,by rw [r]; exact hy⟩,by simp only [r]⟩
  · subst y
    exact mem_union.mpr (.inl (mem_image.mpr ⟨x,hx,rfl⟩))
  · have f := b x hx
    have r : y + (x-y-1+1) = x := by omega
    refine mem_union.mpr (.inr (mem_biUnion.mpr ⟨x-y-1,mem_range.mpr (by omega),?_⟩))
    apply mem_union.mpr
    right
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,by rw [r]; exact hx⟩,by simp only [r]⟩

lemma best_diff {S : Finset ℕ} {N : ℕ} (b : ∀ x ∈ S, x ≤ N) (p : 0 < N)
    (two : 2 ≤ S.card) : ∃ j, S.card*S.card ≤ 4 * N * (shift S j).card := by
  obtain ⟨j,_,best⟩ := exists_max_image (range N) (fun j => (shift S j).card)
    ⟨0,mem_range.mpr p⟩
  have hi : ((range N).biUnion (sides S)).card ≤ N*(2*(shift S j).card) := by
    apply card_biUnion_le.trans
    have temp := sum_le_card_nsmul (range N) (fun i => (sides S i).card)
      (2*(shift S j).card) (by
        intro i hi
        apply (card_union_le _ _).trans
        apply (Nat.add_le_add card_image_le card_image_le).trans
        rw [Nat.two_mul]
        exact Nat.add_le_add (best i hi) (best i hi))
    have scalar (u v : ℕ) : u • v=u*v := by
      induction u with
      | zero => rw [zero_nsmul,Nat.zero_mul]
      | succ u ih => rw [succ_nsmul,ih,Nat.succ_mul]
    simpa only [card_range,scalar] using temp
  have lo := ((card_le_card (by_difference b)).trans (card_union_le _ _)).trans
    (Nat.add_le_add card_image_le hi)
  rw [card_product,Nat.mul_left_comm N 2] at lo
  have small := Nat.mul_le_mul_right S.card two
  refine ⟨j,?_⟩
  rw [Nat.mul_assoc]
  omega

lemma denser {S : Finset ℕ} {N B : ℕ} (b : ∀ x ∈ S, x ≤ N) (p : 0 < N)
    (enough : 2*B≤N) (density : N≤B*S.card) :
    ∃ j, N ≤ (4*(B*B))*(shift S j).card := by
  have pos : 0<B := by
    by_contra! h
    rw [show B=0 by omega,Nat.zero_mul] at density
    omega
  have two := Nat.le_of_mul_le_mul_left
    (show B*2 ≤ B*S.card by rw [Nat.mul_comm B 2]; exact enough.trans density) pos
  obtain ⟨j,h⟩ := best_diff b p two
  refine ⟨j,Nat.le_of_mul_le_mul_left ?_ p⟩
  calc
    N*N ≤ (B*S.card)*(B*S.card) := Nat.mul_self_le_mul_self density
    _ = B*B*(S.card*S.card) := by ac_rfl
    _ ≤ B*B*(4*N*(shift S j).card) := Nat.mul_le_mul_left _ h
    _ = _ := by ac_rfl

end ThreeEntry.Elementary
#print axioms ThreeEntry.Elementary.denser

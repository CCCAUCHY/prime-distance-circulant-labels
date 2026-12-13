import OHSimple
import OHSlots

namespace OddHeight
variable {a d l n : ℕ}

/- A prohibited residue has one of four slots at a noncorner: two directions
   times two step types. Lower codes are the already colored vertices. -/
def Ban (a d l : ℕ) (x : ℕ → ℕ) (n c s : ℕ) : Prop :=
  (∃ j z k, Link a d n j z k ∧ j<n ∧ s=k ∧ x j+z ≡ c+16 [MOD l]) ∨
  (∃ i z k, Link a d i n z k ∧ i<n ∧ s=2+k ∧ c+z ≡ x i+16 [MOD l])

lemma ban_unique (fr : Frame a d) (x : ℕ → ℕ) (n r t s : ℕ)
    (hr : r<l) (ht : t<l) (p : Ban a d l x n r s) (q : Ban a d l x n t s) : r=t := by
  rcases p with ⟨j,z,k,e,lo,slot,col⟩|⟨i,z,k,e,lo,slot,col⟩ <;>
    rcases q with ⟨b,w,f,h,lo',slot',col'⟩|⟨b,w,f,h,lo',slot',col'⟩
  · have := e.range fr
    obtain ⟨rfl,rfl⟩ := e.outgoing fr h rfl (by omega) (by omega)
    exact (Nat.ModEq.add_right_cancel' 16 (col.symm.trans col')).eq_of_lt_of_lt hr ht
  · have := e.range fr; omega
  · have := h.range fr; omega
  · have := e.range fr
    obtain ⟨rfl,rfl⟩ := e.incoming fr h rfl (by omega) (by omega)
    exact (Nat.ModEq.add_right_cancel' z (col.trans col'.symm)).eq_of_lt_of_lt hr ht

lemma free_color (fr : Frame a d) (hl : 5≤l) (x : ℕ → ℕ) (n : ℕ) :
    ∃ c : ℕ, ∀ s : ℕ, s<4 → ¬Ban a d l x n c s := by
  by_contra bad
  have used : ∀ r : Fin 5, ∃ s : Fin 4, Ban a d l x n r.val s.val := by
    intro r
    by_contra deny
    exact bad ⟨r.val,fun s hs e => deny ⟨⟨s,hs⟩,e⟩⟩
  let f : Fin 5 → Fin 4 := fun r => Classical.choose (used r)
  have P (r : Fin 5) : Ban a d l x n r.val (f r).val := Classical.choose_spec (used r)
  have inj : Function.Injective f := by
    intro r t e
    have b := P r
    rw [e] at b
    exact Fin.ext (ban_unique fr x n _ _ _ (by omega) (by omega) b (P t))
  have := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin,Fintype.card_fin] at this
  omega

theorem greedy (fr : Frame a d) (hl : 5≤l) (n : ℕ) :
    ∃ x : ℕ → ℕ, ∀ i j z k, Link a d i j z k → i<n → j<n →
      ¬ x j+z ≡ x i+16 [MOD l] := by
  induction n with
  | zero =>
    exact ⟨fun _ => 0,fun _ _ _ _ _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    obtain ⟨x,col⟩ := ih
    obtain ⟨c,safe⟩ := free_color fr hl x n
    refine ⟨fun i => if i=n then c else x i,?_⟩
    intro i j z k e hi hj eq
    change (if j=n then c else x j)+z ≡ (if i=n then c else x i)+16 [MOD l] at eq
    obtain ⟨ne,_,bound⟩ := e.range fr
    by_cases ui : i=n
    · subst i
      rw [ite_eq_left rfl,ite_eq_right (by omega : j≠n)] at eq
      exact safe k (by omega) (.inl ⟨j,z,k,e,by omega,rfl,eq⟩)
    by_cases uj : j=n
    · subst j
      rw [ite_eq_left rfl,ite_eq_right ui] at eq
      exact safe (2+k) (by omega) (.inr ⟨i,z,k,e,by omega,rfl,eq⟩)
    rw [ite_eq_right ui,ite_eq_right uj] at eq
    exact col i j z k e (by omega) (by omega) eq

end OddHeight
#print axioms OddHeight.greedy

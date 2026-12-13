import Init

namespace ReducedResidues

abbrev Cong (h t : Nat) := t ∣ (h-1) ∨ t ∣ (h+1)

abbrev Near (h t : Nat) :=
  h=2*t+1 ∨ (h=3*t-1 ∨ h=3*t+1) ∨ (h=4*t-1 ∨ h=4*t+1)

theorem decompose (n k : Nat) (hk : 2 ≤ k) (hn : 2*k ≤ n) (hg : 2 ≤ n.gcd k) :
    let g := n.gcd k
    let h := n/g
    let t := k/g
    n=h*g ∧ k=t*g ∧ 1 ≤ t ∧ 2*t ≤ h ∧ 2 ≤ h := by
  let g := n.gcd k
  let h := n/g
  let t := k/g
  have en : n=h*g := (Nat.div_mul_cancel (Nat.gcd_dvd_left n k)).symm
  have ek : k=t*g := (Nat.div_mul_cancel (Nat.gcd_dvd_right n k)).symm
  have tp : 1 ≤ t := by
    by_cases e : t=0
    · rw [e,Nat.zero_mul] at ek
      omega
    · exact Nat.pos_of_ne_zero e
  have ord : (2*t)*g ≤ h*g := by rw [Nat.mul_assoc,← ek,← en]; exact hn
  have hh : 2*t ≤ h := Nat.le_of_mul_le_mul_right ord (show 0<g from Nat.lt_of_lt_of_le (by decide) hg)
  exact ⟨en,ek,tp,hh,Nat.le_trans (Nat.mul_le_mul_left 2 tp) hh⟩

-- The natural subtraction in the input never truncates here.
theorem plus_side {h t : Nat} (ht : 2 ≤ t) (hh : 2*t ≤ h) (dv : t ∣ (h-1)) :
    ∃ a, 2 ≤ a ∧ h=a*t+1 := by
  obtain ⟨a,e⟩ := dv
  rw [Nat.mul_comm t a] at e
  refine ⟨a,?_,by omega⟩
  by_cases lo : a ≤ 1
  · have b := Nat.mul_le_mul_right t lo
    rw [Nat.one_mul] at b
    omega
  · omega

theorem minus_side {h t : Nat} (hh : 2*t ≤ h) (dv : t ∣ (h+1)) :
    ∃ a, 3 ≤ a ∧ h=a*t-1 := by
  obtain ⟨a,e⟩ := dv
  rw [Nat.mul_comm t a] at e
  refine ⟨a,?_,by omega⟩
  by_cases lo : a ≤ 2
  · have b := Nat.mul_le_mul_right t lo
    omega
  · omega

theorem nearest {h t : Nat} (ht : 2 ≤ t) (hh : 2*t ≤ h) :
    (t ∣ (h-1) → 2*t+1 ≤ h) ∧ (t ∣ (h+1) → 3*t-1 ≤ h) ∧
    t ∣ ((2*t+1)-1) ∧ t ∣ ((3*t-1)+1) := by
  refine ⟨?_,?_,⟨2,?_⟩,⟨3,?_⟩⟩
  · intro d
    obtain ⟨a,ha,e⟩ := plus_side ht hh d
    have b := Nat.mul_le_mul_right t ha
    omega
  · intro d
    obtain ⟨a,ha,e⟩ := minus_side hh d
    have b := Nat.mul_le_mul_right t ha
    omega
  · omega
  · omega

theorem two_boundary (h : Nat) (hh : 4 ≤ h) :
    (Cong h 2 ↔ 5 ≤ h ∧ h%2=1) ∧ (2 ∣ (h-1) ↔ 2 ∣ (h+1)) := by
  unfold Cong
  omega

theorem routes {h t : Nat} (ht : 2 ≤ t) (hh : 2*t ≤ h) (d : Cong h t) :
    h=2*t+1 ∨
    (∃ q, 1 ≤ q ∧ (h=(2*q+1)*t-1 ∨ h=(2*q+1)*t+1)) ∨
    (∃ q, 2 ≤ q ∧ (h=(2*q)*t-1 ∨ h=(2*q)*t+1)) := by
  have b : h=2*t+1 ∨ ∃ a, 3 ≤ a ∧ (h=a*t-1 ∨ h=a*t+1) := by
    rcases d with p|m
    · obtain ⟨a,ha,eq⟩ := plus_side ht hh p
      by_cases two : a=2
      · exact Or.inl (two ▸ eq)
      · exact Or.inr ⟨a,by omega,Or.inr eq⟩
    · obtain ⟨a,ha,eq⟩ := minus_side hh m
      exact Or.inr ⟨a,ha,Or.inl eq⟩
  rcases b with first|⟨a,ha,eq⟩
  · exact Or.inl first
  by_cases even : a%2=0
  · refine Or.inr (Or.inr ⟨a/2,by omega,?_⟩)
    rw [show 2*(a/2)=a by omega]
    exact eq
  · refine Or.inr (Or.inl ⟨a/2,by omega,?_⟩)
    rw [show 2*(a/2)+1=a by omega]
    exact eq

end ReducedResidues

#print axioms ReducedResidues.decompose
#print axioms ReducedResidues.nearest
#print axioms ReducedResidues.two_boundary
#print axioms ReducedResidues.routes

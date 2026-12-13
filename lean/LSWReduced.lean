import W3Result
import ReducedResidues
import TNMain

namespace LSW18
open ColumnTransfer OddHeight

theorem remaining_range {h t : ℕ} (oh : h%2=1) (et : t%2=0) (ht : 1≤t)
    (hh : 2*t≤h) (cop : h.gcd t=1) (hm : ¬t ∣ h-1) (hp : ¬t ∣ h+1) :
    8≤t ∧ 2*t+3≤h := by
  have far : h≠2*t+1 := by
    intro e
    exact hm ⟨2,by omega⟩
  have lo : 8≤t := by
    by_contra bad
    rcases (show t=2 ∨ t=4 ∨ t=6 by omega) with rfl|rfl|rfl
    · omega
    · omega
    · have nd : ¬3 ∣ h := by
        intro e
        have d := Nat.dvd_gcd e (by decide : 3 ∣ 6)
        rw [cop] at d
        omega
      rcases (show h=6*(h/6)+1 ∨ h=6*(h/6)+3 ∨ h=6*(h/6)+5 by omega) with r|r|r
      · exact hm ⟨h/6,by omega⟩
      · exact nd ⟨2*(h/6)+1,by omega⟩
      · exact hp ⟨h/6+1,by omega⟩
  omega

theorem reduced_rest (gt : WideForms) (h t g : ℕ)
    (oh : h%2=1) (et : t%2=0) (ht : 1≤t) (hh : 2*t≤h) (cop : h.gcd t=1)
    (hg : 3≤g) (og : g%2=1) (hm : ¬t ∣ h-1) (hp : ¬t ∣ h+1) :
    PD (h*g) (t*g) := by
  obtain ⟨lo,large⟩ := remaining_range oh et ht hh cop hm hp
  by_cases e : h=2*t+3
  · rw [e]
    exact ThreeNine.odd_columns g t hg ⟨g/2,by omega⟩ (by omega)
  have seed := WidthThree.pd gt oh et lo (by omega) cop hm hp
  rw [Nat.mul_comm 3 h,Nat.mul_comm 3 t] at seed
  have wide := transfer h t 3 ((g-3)/2) ht hh (by decide) seed
  rw [show 3+2*((g-3)/2)=g by omega] at wide
  exact wide

theorem noncoprime_even (gt : WideForms) (dhl : ReducedResidues.DHL50)
    (n k : ℕ) (hk : 2≤k) (hn : 2*k≤n) (onum : n%2=1) (ek : k%2=0)
    (hg : 2≤n.gcd k) : PD n k := by
  let g := n.gcd k
  let h := n/g
  let t := k/g
  by_cases hit : t ∣ h-1 ∨ t ∣ h+1
  · apply (ReducedResidues.classification dhl n k hk hn hg hit).mpr
    intro eq
    obtain ⟨e,_⟩ := Prod.mk.inj eq
    omega
  obtain ⟨en,ekg,ht,hh,_⟩ := ReducedResidues.decompose n k hk hn hg
  have og : g%2=1 := by
    have a : (h*g)%2=1 := by rw [← en]; exact onum
    rw [Nat.mul_mod] at a
    by_contra bad
    rw [show g%2=0 by omega,Nat.mul_zero] at a
    omega
  have oh : h%2=1 := by
    have a : (h*g)%2=1 := by rw [← en]; exact onum
    rw [Nat.mul_mod,og,Nat.mul_one,Nat.mod_mod] at a
    exact a
  have et : t%2=0 := by
    have a : (t*g)%2=0 := by rw [← ekg]; exact ek
    rw [Nat.mul_mod,og,Nat.mul_one,Nat.mod_mod] at a
    exact a
  have cop : h.gcd t=1 := by
    have eq : (h*g).gcd (t*g)=g := by rw [← en,← ekg]
    rw [Nat.gcd_mul_right] at eq
    exact Nat.mul_right_cancel (by unfold g; omega : 0<g) (by rw [eq,Nat.one_mul])
  have res := reduced_rest gt h t g oh et ht hh cop (by unfold g at *; omega) og
    (fun e => hit (.inl e)) (fun e => hit (.inr e))
  rw [← en,← ekg] at res
  exact res

end LSW18

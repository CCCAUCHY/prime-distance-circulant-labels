import OHWidth
import EHResult
import DVNoSix
import CTTransfer

namespace EvenOrder
open OddHeight ColumnTransfer

theorem odd_width_extension (gt : WideForms) (h t g : ℕ)
    (odd : h%2=1) (ht : 2≤t) (hh : 2*t≤h) (cop : h.gcd t=1)
    (hg : 2≤g) (eg : g%2=0) : PD (h*g) (t*g) := by
  have seed := width_two gt h t odd ht (by omega) cop
  rw [Nat.mul_comm 2 h,Nat.mul_comm 2 t] at seed
  have P := transfer h t 2 ((g-2)/2) (by omega) hh (by decide) seed
  rw [show 2+2*((g-2)/2)=g by omega] at P
  exact P

theorem odd_step (n k : ℕ) (hk : 2≤k) (hn : 2*k≤n) (en : n%2=0)
    (ok : k%2=1) : PD n k := by
  obtain ⟨_,w,r⟩ := ThreeEntry.Elementary.entry hk hn en ok
  exact DivisiblePD.of_ok r.width r.size (w:=w) ⟨r.inj,r.edges⟩

theorem of_reduced (gt : WideForms) (n k : ℕ) (hk : 2≤k)
    (hn : 2*k≤n) (hg : 2≤n.gcd k) (en : n%2=0)
    (except : (n,k)≠(6,2)) : PD n k := by
  by_cases eh : (n/n.gcd k)%2=0
  · exact EvenHeight.result (narrow gt) n k hk hn hg eh
  obtain ⟨a,b,ht,hh,h2⟩ := ReducedResidues.decompose n k hk hn hg
  let g := n.gcd k
  let h := n/g
  let t := k/g
  have ev : g%2=0 := by
    have u : (h*g)%2=0 := by rw [← a]; exact en
    rw [Nat.mul_mod,show h%2=1 from (by unfold h g; omega),one_mul] at u
    simpa only [Nat.mod_mod] using u
  have cp : h.gcd t=1 := by
    have eq : (h*g).gcd (t*g)=g := by rw [← a,← b]
    rw [Nat.gcd_mul_right] at eq
    exact Nat.mul_right_cancel (by unfold g; omega : 0<g) (by rw [eq,Nat.one_mul])
  have p : PD (h*g) (t*g) := by
    by_cases one : t=1
    · rw [one,Nat.one_mul]
      apply DivisiblePD.positive h g h2 hg
      intro bad
      obtain ⟨uh,ug⟩ := Prod.mk.inj bad
      apply except
      apply Prod.ext
      · change n=6
        calc n = h*g := a
             _ = 6 := by rw [uh,ug]
      · change k=2
        calc k = t*g := b
             _ = 2 := by rw [one,ug]
    have ht1 : 1≤t := ht
    exact odd_width_extension gt _ _ _ (by unfold h g;omega) (by omega) hh cp hg ev
  rw [← a,← b] at p
  exact p

theorem classification (gt : WideForms) (n k : ℕ) (hk : 2≤k)
    (hn : 2*k≤n) (en : n%2=0) : PD n k ↔ (n,k)≠(6,2) := by
  constructor
  · intro p eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact DivisiblePD.NoSix.no_six p
  intro ne
  by_cases odd : k%2=1
  · exact odd_step n k hk hn en odd
  have g2 : 2∣n.gcd k := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero en)
    (Nat.dvd_of_mod_eq_zero (by omega))
  have gp : 0<n.gcd k := by
    by_contra! ng
    have dv := Nat.gcd_dvd_right n k
    rw [show n.gcd k=0 by omega,zero_dvd_iff] at dv
    omega
  exact of_reduced gt n k hk hn (by omega) en ne

end EvenOrder
#check EvenOrder.classification
#print axioms EvenOrder.odd_width_extension
#print axioms EvenOrder.odd_step
#print axioms EvenOrder.of_reduced
#print axioms EvenOrder.classification

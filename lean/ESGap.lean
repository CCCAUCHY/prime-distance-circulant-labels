import CTGrid

namespace EvenSlope

def offsets : List ℕ := [0,6,18,30,36,48,66,72,78,90,102,120,126,132,150,156,162,168,186,192,198,210,228,252,258,270,276,282,288,300,312,318,330,342,360,366,378,396,402,408,420,426,456,462,468,480,486,492,498,510]

-- For a tuple of length 50 it suffices to test primes at most 50.
-- A set with 50 elements misses a residue modulo every larger prime.
def DHL50 : Prop :=
  ∀ a : List ℕ, a.length=50 → a.Pairwise (· < ·) →
    (∀ p : Fin 51, Nat.Prime p.val → ∃ b : Fin p.val, ∀ i ∈ a, i%p.val ≠ b.val) →
    ∀ L : ℕ, ∃ n i j : ℕ, L<n ∧ i ∈ a ∧ j ∈ a ∧ i<j ∧ (n+i).Prime ∧ (n+j).Prime

theorem admissible : offsets.length=50 ∧ offsets.Pairwise (· < ·) ∧
    (∀ p : Fin 51, Nat.Prime p.val → ∃ b : Fin p.val, ∀ i ∈ offsets, i%p.val ≠ b.val) ∧
    ∀ i ∈ offsets, i%6=0 ∧ i ≤ 510 := by
  decide +kernel

def PairAbove (L : ℕ) := ∃ p v : ℕ, L<p ∧ 1 ≤ v ∧ v ≤ 85 ∧ p.Prime ∧ (p+6*v).Prime

theorem from_DHL (external : DHL50) (L : ℕ) : PairAbove L := by
  obtain ⟨len,ord,ad,res⟩ := admissible
  obtain ⟨n,i,j,hn,hi,hj,e,a,b⟩ := external offsets len ord ad L
  obtain ⟨im,_⟩ := res i hi
  obtain ⟨jm,jl⟩ := res j hj
  refine ⟨n+i,(j-i)/6,by omega,by omega,by omega,a,?_⟩
  rw [show n+i+6*((j-i)/6)=n+j by omega]
  exact b

-- A concrete pair gives an unconditional range entirely inside Lean.
theorem prime_trial (p : ℕ) (h : 2 ≤ p) (cap : p < 45371*45371)
    (test : ∀ i j : Fin 213, ¬(i.val*213+j.val+2) ∣ p) : Nat.Prime p := by
  refine Nat.prime_def_le_sqrt.mpr ⟨h,?_⟩
  intro d lo hi
  have bound : Nat.sqrt p < 45371 := Nat.sqrt_lt.mpr cap
  have a := test ⟨(d-2)/213,by omega⟩ ⟨(d-2)%213,by omega⟩
  change ¬((d-2)/213*213+(d-2)%213+2) ∣ p at a
  rw [show (d-2)/213*213+(d-2)%213+2=d by omega] at a
  exact a

set_option maxHeartbeats 5000000 in
theorem explicit_pair : Nat.Prime 2000002171 ∧ Nat.Prime 2000002177 := by
  constructor
  · apply prime_trial _ (by decide) (by decide)
    decide +kernel
  · apply prime_trial _ (by decide) (by decide)
    decide +kernel

theorem concrete (t : ℕ) (hi : t ≤ 1000000) : PairAbove (2000*(t+1)) :=
  ⟨2000002171,1,by omega,by decide,by decide,explicit_pair.1,explicit_pair.2⟩

end EvenSlope

#print axioms EvenSlope.from_DHL
#print axioms EvenSlope.concrete

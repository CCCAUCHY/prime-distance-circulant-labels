import OOSupport
import OHGeometry
import OHSmall

namespace OddOdd
open OddHeight
set_option maxHeartbeats 100000000
set_option maxRecDepth 65536

/-- Seven bits per candidate u. The test below recomputes the unfiltered
    49 by 49 domain, including every pair with a nontrivial gcd. -/
def smallU (a d : ℕ) : ℕ :=
  (0x6200000000000000000000000000000000000000006eb8000000000000000000000000000000000000007add7000000000000000000000000000000000000062e9a2b0000000000000000000000000000000000068b9bb1500000000000000000000000000000000006ed17345ca0000000000000000000000000000000062018ab62b9280000000000000000000000000000068b802e50c55a200000000000000000000000000007ac573100a1728440000000000000000000000000000d1eab5c012ab4a7c000000000000000000000000000002e50d14005094e0000000000000000000000068c400000a18a5009511c00000000000000000000062dd72b0000028567c01f3200000000000000000006eb9d3150ac0000088e00385800000000000000000680002e56ad425000001c3e00b000000000000000062c572b00012ab447c00000700130000000000000074b9bb450b9b800094e280000016000000000000006ed1a315cad5a84a8800038640000000000000000062c572b56a12a5447cf9c32000130000000000000092ba1c050e9ba262b8e284a58f9c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (7*(25*(a/2)+d/2))) % 128

abbrev smallV (a d : ℕ) := a*smallU a d%(3*(a+d))
abbrev smallW (a d : ℕ) := a*smallU a d/(3*(a+d))

abbrev Test (a d : ℕ) :=
  a+d≤48 → 5≤a → 5≤d → a%2=1 → d%2=1 → (a+3<d ∨ d+3<a) →
  (2*a+2<d ∨ d+2<2*a) → (a+2<2*d ∨ 2*d+2<a) →
  Witness a d (smallU a d) (smallV a d) (smallW a d)

theorem checked : ∀ a d : Fin 49, Test a.val d.val := by
  decide +kernel

open OddHeight.LatticeAux in
/-- Recombine the proved integer lattice lemmas without a coprimality premise. -/
theorem lattice {a d : ℕ} (fr : Guard a d) (large : 49 ≤ a+d) :
    ∃ u v w : ℕ, Witness a d u v w := by
  obtain ⟨ha,hd,_,odd,s1,_,s4⟩ := fr
  let n := (a+d).sqrt
  have hn : 7 ≤ n := Nat.le_sqrt.mpr large
  have lo : n*n ≤ a+d := Nat.sqrt_le _
  have hi : a+d < (n+1)*(n+1) := Nat.lt_succ_sqrt _
  obtain ⟨p,b,q,hp,hp',rel,hq,hd',g⟩ := primitive a (a+d) n hn lo hi
  have sm : Short p b q := by
    rw [Int.natCast_add] at rel
    exact short (a:=a) (d:=d) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hp rel
  have bound : (n:ℤ)*n ≤ ((a+d:ℕ):ℤ) := by rw [← Int.natCast_mul]; omega
  exact natHit (by omega : 4≤a) (triangle (by omega) bound hp hp' rel hq hd' g sm)

theorem hit {a d : ℕ} (fr : Guard a d) : ∃ u v w : ℕ, Witness a d u v w := by
  by_cases small : a+d ≤ 48
  · exact ⟨_,_,_,checked ⟨a,by omega⟩ ⟨d,by omega⟩ small fr.ha fr.hd fr.oa fr.od
      fr.apart fr.first fr.second⟩
  · exact lattice fr (by omega)
end OddOdd

#print axioms OddOdd.checked
#print axioms OddOdd.lattice
#print axioms OddOdd.hit

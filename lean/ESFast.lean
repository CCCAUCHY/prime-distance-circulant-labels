import ESGrow

namespace EvenSlope
open ColumnTransfer FourCharts

-- A finite bit table, with every positive bit verified by trial division.
def primeBits : ℕ := 44162236171630166646367663581343559044766131806973580097952956859744445999718735496786236535665793228163506904195629485492946964709232233349987796449100233619763211512067097891624984107688718741638547003161792081836544781458115714128427557090380979586770498670770820263237675287633657696050878309854728653305746882685608109874823579617107354775663004707940799338355380006795779408548545551215849270314381256098134134770408478261483255555036058498868176346760381068168859359200700872642046649764831655723348461376502676851428907252227647660

abbrev bit (x : ℕ) := (primeBits >>> x)%2=1

set_option maxHeartbeats 5000000 in
theorem trial : ∀ i : Fin 45, ∀ j : Fin 40, bit (i.val*40+j.val) →
    2 ≤ i.val*40+j.val ∧ ∀ k : Fin 41, (k.val+2)*(k.val+2) ≤ i.val*40+j.val →
      ¬ (k.val+2) ∣ (i.val*40+j.val) := by
  decide +kernel

theorem bit_sound {d : ℕ} (h : d<1800) (b : bit d) : d.Prime := by
  have a := trial ⟨d/40,by omega⟩ ⟨d%40,by omega⟩
  simp only [show d/40*40+d%40=d by omega] at a
  obtain ⟨lo,t⟩ := a b
  refine Nat.prime_def_le_sqrt.mpr ⟨lo,?_⟩
  intro m hm hi
  have cap : Nat.sqrt d<43 := Nat.sqrt_lt.mpr (by omega)
  have v := t ⟨m-2,by omega⟩
  simp only [show m-2+2=m by omega] at v
  exact v (Nat.le_sqrt.mp hi)

def digit (a i : ℕ) := (a >>> (i*10))%1024

abbrev Quick (x y : ℕ) := (x-y+(y-x))<1800 ∧ bit (x-y+(y-x))

theorem quick_ok {x y : ℕ} (a : Quick x y) : Good x y := by
  unfold Good
  rw [show ((x:ℤ)-y).natAbs=x-y+(y-x) by omega]
  exact bit_sound a.1 a.2

abbrev Audit (c n i j k l d p : ℕ) (w : ℕ → ℕ) :=
  8 ≤ n ∧ (c=2 → n%2=0) ∧ p ≤ 1000 ∧
  (∀ x : Fin n, w x<p) ∧
  (∀ x y : Fin n, (w x=w y → x.val=y.val) ∧ (Edge c n x y → Quick (w x) (w y))) ∧
  (∀ x y : Fin 4, Forward c x (y.val+4) →
    Quick (w x) (p+w y) ∧ Quick (p+w (n-4+x.val)) (w (n-4+y.val))) ∧
  (i<n ∧ j<n ∧ k<n ∧ l<n) ∧ w i=w j+d ∧ w k=w l+d

theorem audited {c n i j k l d : ℕ} (p a : ℕ)
    (test : Audit c n i j k l d p (digit a)) : Has c n i j k l d 1000 := by
  obtain ⟨s,b,cap,lo,u,v,limits,f,g⟩ := test
  refine ⟨p,digit a,?_,cap,fun x hx => lt_of_lt_of_le (lo ⟨x,hx⟩) cap,limits,f,g⟩
  exact ⟨s,b,fun x y hx hy => (u ⟨x,hx⟩ ⟨y,hy⟩).1,
    fun x y hx hy e => quick_ok ((u ⟨x,hx⟩ ⟨y,hy⟩).2 e),fun x hx _ => lo ⟨x,hx⟩,
    fun x y hx hy e => quick_ok (v ⟨x,hx⟩ ⟨y,hy⟩ e).1,
    fun x y hx hy e => quick_ok (v ⟨x,hx⟩ ⟨y,hy⟩ e).2⟩

end EvenSlope
#print axioms EvenSlope.audited

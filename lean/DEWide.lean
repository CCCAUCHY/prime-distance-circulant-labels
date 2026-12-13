import DECount
import OHInput

namespace DoubleEven.Frame
open EvenPair OddHeight

variable (f : Frame) {n a b : ℤ} {J : ℤ → ℤ → ℤ}

def code (d g z : ℤ) : Form := ⟨g.toNat,d.toNat,z.toNat,(-z).toNat,0⟩

def Forms (n : ℤ) (J : ℤ → ℤ → ℤ) (e : Form) : Prop :=
  ∃ d g z : ℤ, d<g ∧ f.Link n J d g z ∧ e=code d g z

theorem code_value (p : ℕ) (X : ℕ → ℕ) (d g z : ℤ) :
    (code d g z).value p X=((X g.toNat:ℤ)-(X d.toNat:ℤ)+z).natAbs := by
  unfold Form.value code
  dsimp
  congr 1
  omega

theorem well (h : Hyp n a b) (c : Chart n a f) :
    WideWell (f.limit n).toNat (f.Forms n J) := by
  intro e he
  obtain ⟨d,g,z,lt,l,rfl⟩ := he
  have := f.link_bounds h c l
  dsimp [code]
  omega

theorem simple (h : Hyp n a b) (c : Chart n a f) (hj : f.Height J) :
    Simple (f.Forms n J) := by
  intro e e' he he' contacts
  obtain ⟨d,g,z,lt,l,rfl⟩ := he
  obtain ⟨d',g',z',lt',l',rfl⟩ := he'
  have := f.link_bounds h c l
  have := f.link_bounds h c l'
  dsimp [code] at contacts
  have dg : d=d' ∧ g=g' := by omega
  rw [←dg.1,←dg.2] at l' ⊢
  rw [f.link_unique h c hj l l']

theorem matching : Matching (f.Forms n J) := by
  intro e e' he _ hz
  obtain ⟨d,g,z,_,_,rfl⟩ := he
  exact False.elim ((by decide : (0:ℕ)≠1) hz)

theorem local_all (h : Hyp n a b) (c : Chart n a f) (hj : f.Height J) :
    Local (f.Forms n J) := by
  intro p hp
  have pp := hp.two_le
  have p0 : 0 < (p:ℤ) := by omega
  have q : f.Solution n J p := by
    by_cases p2 : p=2
    · subst p; exact f.mod_two c hj
    by_cases p3 : p=3
    · subst p; exact f.mod_three c hj
    have p4 : p≠4 := by intro e;rw [e] at hp; exact (by decide : ¬ Nat.Prime 4) hp
    exact f.large_mod h c hj (by omega)
  obtain ⟨X,hX⟩ := q
  let Y := fun i : ℕ => (X i % (p:ℤ)).toNat
  refine ⟨1,Y,hp.not_dvd_one,?_⟩
  intro e he bad
  obtain ⟨d,g,z,lt,l,rfl⟩ := he
  have bounds := f.link_bounds h c l
  rw [code_value] at bad
  have yd : (Y d.toNat:ℤ)=X d%p := by
    unfold Y
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
        Int.toNat_of_nonneg (show 0 ≤ d by omega)]
  have yg : (Y g.toNat:ℤ)=X g%p := by
    unfold Y
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
        Int.toNat_of_nonneg (show 0 ≤ g by omega)]
  have dd : (p:ℤ) ∣ ((Y g.toNat:ℤ)-(Y d.toNat:ℤ)+z) :=
    Int.natAbs_dvd_natAbs.mp (by rw [Int.natAbs_natCast];exact bad)
  have hz := Int.emod_eq_zero_of_dvd dd
  rw [yd,yg] at hz
  apply hX d g z l
  rw [Int.add_emod, Int.sub_emod]
  rw [Int.add_emod,Int.sub_emod,Int.emod_emod,Int.emod_emod] at hz
  exact hz

structure Translations (n : ℤ) (J : ℤ → ℤ → ℤ) (X : ℤ → ℤ) : Prop where
  sep : ∀ d g, 0 ≤ d → d < g → g < f.limit n → X d + 16 < X g
  test : ∀ d g z, f.Link n J d g z → Nat.Prime (X g-X d+z).natAbs

theorem solve (gt : WideForms) (h : Hyp n a b) (c : Chart n a f) (hj : f.Height J) :
    ∃ X, f.Translations n J X := by
  obtain ⟨p,x,_,sep,_,test⟩ := gt _ _ (f.well h c) (f.simple h c hj)
    f.matching (f.local_all h c hj)
  let X := fun d : ℤ => (x d.toNat : ℤ)
  have run : ∀ d g z, d<g → f.Link n J d g z → Nat.Prime (X g-X d+z).natAbs := by
    intro d g z lt l
    have := test (code d g z) ⟨d,g,z,lt,l,rfl⟩
    rw [code_value] at this
    exact this
  refine ⟨X,?_,?_⟩
  · intro d g d0 lt up
    have := sep d.toNat g.toNat (by omega) (by omega)
    unfold X;omega
  · intro d g z l
    by_cases lt : d<g
    · exact run d g z lt l
    have := l.1
    have rev := run g d (-z) (by omega) (f.reverse l)
    rw [show X d-X g+ -z= -(X g-X d+z) by omega,Int.natAbs_neg] at rev
    exact rev

end DoubleEven.Frame

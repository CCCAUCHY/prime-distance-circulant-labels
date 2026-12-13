import OHFinite

namespace OddHeight
open ColumnTransfer Strip

abbrev Sign (h x y : ℕ) := x ≡ y [MOD h] ∨ x+y ≡ 0 [MOD h]

lemma fold2 {h x : ℕ} (hx : x<2*h) : x=x%h ∨ x=x%h+h := by
  by_cases l : x<h
  · left; rw [Nat.mod_eq_of_lt l]
  · right; rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; omega

lemma unfoldJump {h x y s : ℕ} (hx : x<h) (hy : y<h) (hs : s<h)
    (eq : x+s ≡ y [MOD h]) : Jump h x y s := by
  unfold Nat.ModEq at eq
  rw [Nat.mod_eq_of_lt hy] at eq
  have := fold2 (h:=h) (x:=x+s) (by omega)
  unfold Jump
  omega

lemma smallStep {n h x y a s : ℕ} (dvd : h ∣ n) (step : Jump n x y s) :
    a*x%h+a*s ≡ a*y%h [MOD h] := by
  have e : x+s ≡ y [MOD n] := by
    rcases step with t|t
    · rw [t]
    · simp [Nat.ModEq,t]
  have u := (e.of_dvd dvd).mul_left a
  rw [Nat.mul_add] at u
  simpa only [Nat.ModEq,Nat.mod_add_mod,Nat.mod_mod] using u

lemma oriented {n h x y a s d : ℕ} (dvd : h ∣ n) (step : Jump n x y s)
    (hd : d<h) (sign : Sign h (a*s) d) :
    Jump h (a*x%h) (a*y%h) d ∨ Jump h (a*y%h) (a*x%h) d := by
  have hx := Nat.mod_lt (a*x) (show 0<h by omega)
  have hy := Nat.mod_lt (a*y) (show 0<h by omega)
  have e := smallStep (a:=a) dvd step
  rcases sign with p|m
  · exact .inl (unfoldJump hx hy hd ((p.symm.add_left _).trans e))
  · right
    apply unfoldJump hy hx hd
    apply (e.symm.add_right d).trans
    rw [Nat.add_assoc]
    simpa only [Nat.add_zero] using (m.add_left (a*x%h))

lemma chart {h k a l : ℕ} {r : Rule} (hh : h%2=1) (hk : 2≤k)
    (ke : k%2=0) (lt : k<h) (cop : a.Coprime h) (ha : a<h)
    (hl : l<h) (sign : Sign h (a*k) l) (width : r.width=2)
    (tw : r.twist=0) (one : Arc r a 1) (two : Arc r l 0) (strip : Has r h) :
    PD (2*h) k := by
  obtain ⟨f,g⟩ := strip
  have hm : 0<h := by omega
  have dvd : h ∣ 2*h := dvd_mul_left h 2
  apply DivisiblePD.of_ok (w:=fun x => f (a*x%h) (x%2)) hk (by omega)
  constructor
  · intro x y hx hy e
    obtain ⟨p,q⟩ := g.inj (a*x%h) (x%2) (a*y%h) (y%2)
      (Nat.mod_lt _ hm) (by omega) (Nat.mod_lt _ hm) (by omega) e
    have b : x%h=y%h := Nat.ModEq.cancel_left_of_coprime cop.symm p
    have i := fold2 hx
    have j := fold2 hy
    omega
  · intro x y hx hy e
    have hx' := Nat.mod_lt (a*x) hm
    have hy' := Nat.mod_lt (a*y) hm
    rcases e with e|e
    · have u := smallStep (a:=a) dvd e
      rw [Nat.mul_one] at u
      have v := unfoldJump hx' hy' ha u
      apply g.edges _ _ _ _ _ _ hx' (by omega) hy' (by omega) one
      unfold Move
      rw [width,tw]
      unfold Jump at e v
      omega
    · rcases oriented dvd e hl sign with v|v
      · apply g.edges _ _ _ _ _ _ hx' (by omega) hy' (by omega) two
        unfold Move
        rw [width,tw]
        unfold Jump at e v
        omega
      · apply Good.symm
        apply g.edges _ _ _ _ _ _ hy' (by omega) hx' (by omega) two
        unfold Move
        rw [width,tw]
        unfold Jump at e v
        omega

lemma stripA {h k a : ℕ} (hh : h%2=1) (hk : 2≤k)
    (ke : k%2=0) (lt : k<h) (cop : a.Coprime h) (ha : a<h)
    (sign : Sign h (a*k) 1) (strip : Has (A a) h) : PD (2*h) k :=
  chart hh hk ke lt cop ha (by omega) sign rfl rfl (.inr ⟨rfl,rfl⟩) (.inl ⟨rfl,rfl⟩) strip

lemma stripC {h k l : ℕ} (hh : h%2=1) (hk : 2≤k)
    (ke : k%2=0) (lt : k<h) (sum : k+l=h) (strip : Has (C l) h) : PD (2*h) k := by
  have sign : Sign h (1*k) l := Or.inr (by simp [Nat.ModEq,sum])
  exact chart hh hk ke lt (Nat.coprime_one_left h) (by omega) (by omega) sign
    rfl rfl (.inl ⟨rfl,rfl⟩) (.inr ⟨rfl,rfl⟩) strip

end OddHeight
#print axioms OddHeight.stripA
#print axioms OddHeight.stripC

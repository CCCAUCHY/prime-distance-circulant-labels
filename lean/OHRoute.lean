import OHBlocks
namespace OddHeight
open ColumnTransfer Strip
set_option maxHeartbeats 4800000
variable {a d r b i o z c j p s t : ℕ}

inductive Route (a d r b i o z c j p s t : ℕ) : Prop where
  | inner (eq : i=j) (g : Good o p)
  | outer (e : Link a d i j (16+p-o) t) (no : r+s=z) (layer : c=(b+t)%2)

lemma routeLink {u v w : ℕ} (e : Link a d u v w t)
    (ei : i=u) (ej : j=v) (eo : 16+p-o=w) (no : r+s=z) (layer : c=(b+t)%2) :
    Route a d r b i o z c j p s t :=
  .outer (by rw [ei,ej,eo];exact e) no layer

lemma longRoute (fr : Frame a d) (P : Part a d r b i o)
    (Q : Part a d z c j p) (move : Move (A a) (2*a+d) 1 0 r b z c) :
    Route a d r b i o z c j p 1 0 := by
  have := fr.ha
  have := fr.hd
  simp only [Move,A,Nat.add_zero] at move
  let x := r
  let y := b
  have xe : x=r := rfl
  have ye : y=b := rfl
  cases P <;> cases Q <;> try omega
  case m1.m0 =>
    exact .inner (by omega) (by decide +kernel)
  case h1.h0 =>
    exact .inner (by omega) (by decide +kernel)
  case a1.a0 =>
    exact .inner (by omega) (by decide +kernel)
  case m0.up =>
    exact routeLink (.ld0 (y) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
  case h0.dn =>
    exact routeLink (.ld0 (1-y) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
  case a0.mid =>
    exact routeLink (.ls0 (y) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
  case up.up =>
    exact routeLink (.ldd (x-(a+d)) y (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
  case up.h1 =>
    exact routeLink (.ld1 y (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
  case dn.dn =>
    exact routeLink (.ldd x (1-y) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
  case dn.a1 =>
    exact routeLink (.ld1 (1-y) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
  case mid.mid =>
    exact routeLink (.lss x y (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
  case mid.m1 =>
    exact routeLink (.ls1 y (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)

lemma shortRoute (fr : Frame a d) (P : Part a d r b i o)
    (Q : Part a d z c j p) (move : Move (A a) (2*a+d) a 1 r b z c) :
    Route a d r b i o z c j p a 1 := by
  have := fr.ha
  have := fr.hd
  have := fr.sep
  simp only [Move,A,Nat.add_zero] at move
  let x := r
  let y := b
  have xe : x=r := rfl
  have ye : y=b := rfl
  cases P <;> cases Q <;> try omega
  case m1.h1 =>
    exact .inner (by omega) (by decide +kernel)
  case h1.a1 =>
    exact .inner (by omega) (by decide +kernel)
  case m0.h0 =>
    exact .inner (by omega) (by decide +kernel)
  case h0.a0 =>
    exact .inner (by omega) (by decide +kernel)
  case up.dn =>
    exact .inner (by omega) (by decide +kernel)
  case dn.mid =>
    exact routeLink (.ds x (1-y) (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
  case dn.up =>
    exact routeLink (.dd x (1-y) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
  case dn.m1 =>
    exact routeLink (.db1 (1-y) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
  case dn.m0 =>
    exact routeLink (.db0 (1-y) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
  case mid.mid =>
    exact routeLink (.ss x (1-y) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
  case mid.up =>
    exact routeLink (.sd x (1-y) (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
  case mid.m1 =>
    exact routeLink (.sb1 (1-y) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
  case mid.m0 =>
    exact routeLink (.sb0 (1-y) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
  case a1.mid =>
    exact routeLink (.b1s (1-y) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
  case a1.up =>
    exact routeLink (.b1d (1-y) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
  case a0.mid =>
    exact routeLink (.b0s (1-y) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
  case a0.up =>
    exact routeLink (.b0d (1-y) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem route (fr : Frame a d) (P : Part a d r b i o)
    (Q : Part a d z c j p) (arc : Arc (A a) s t)
    (move : Move (A a) (2*a+d) s t r b z c) :
    Route a d r b i o z c j p s t := by
  change s=1 ∧ t=0 ∨ s=a ∧ t=1 at arc
  rcases arc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact longRoute fr P Q move
  · exact shortRoute fr P Q move

end OddHeight
#print axioms OddHeight.route

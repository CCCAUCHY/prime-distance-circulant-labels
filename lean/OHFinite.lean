import OHStrip

namespace OddHeight.Strip
open ColumnTransfer

def digit (v i : ℕ) := (v >>> (9*i))%512
def unpack (r : Rule) (v : ℕ) (x b : ℕ) := digit v (r.width*x+b)

abbrev Arith (r : Rule) (H : ℕ) (f : Word) (s c : ℕ) :=
  ∀ x : Fin H, ∀ b : Fin r.width,
    Good (f x.val b.val)
      (if x.val+s<H then f (x.val+s) ((b.val+c)%r.width)
       else f (x.val+s-H) ((b.val+c+r.twist)%r.width))

abbrev Test (r : Rule) (H : ℕ) (f : Word) :=
  Arith r H f r.s r.i ∧ Arith r H f r.t r.j

abbrev Check (r : Rule) (H K P : ℕ) (f : Word) :=
  2*K<H ∧ r.s≤K ∧ r.t≤K ∧
  (∀ x : Fin H, ∀ b : Fin r.width, f x.val b.val<P) ∧
  (∀ x y : Fin H, ∀ b d : Fin r.width, f x.val b.val=f y.val d.val →
    x.val=y.val ∧ b.val=d.val) ∧
  Test r H f ∧ Test r (H+2*K) (grow H K P f)

lemma check_edges {r : Rule} {H : ℕ} {f : Word} (test : Test r H f) :
    Valid r H f := by
  intro x b y d s c hx hb hy _ e m
  have q : Arith r H f s c := by
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact test.1
    · exact test.2
  have v := q ⟨x,hx⟩ ⟨b,hb⟩
  change Good (f x b) (if x+s<H then f (x+s) ((b+c)%r.width)
    else f (x+s-H) ((b+c+r.twist)%r.width)) at v
  rcases m with ⟨a,l⟩|⟨a,l⟩
  · rw [ite_eq_left (by omega),a,← l] at v
    exact v
  · rw [ite_eq_right (by omega),show x+s-H=y by omega,← l] at v
    exact v

theorem certified (r : Rule) (H K P v : ℕ) (t : Check r H K P (unpack r v)) :
    Ready r H K P (unpack r v) := by
  obtain ⟨size,s1,s2,low,inj,v1,v2⟩ := t
  exact ⟨⟨fun x b y d hx hb hy hd => inj ⟨x,hx⟩ ⟨y,hy⟩ ⟨b,hb⟩ ⟨d,hd⟩,
     check_edges v1⟩,size,⟨s1,s2⟩,fun x b hx hb _ => low ⟨x,hx⟩ ⟨b,hb⟩,check_edges v2⟩

def A (a : ℕ) : Rule := ⟨2,0,1,0,a,1⟩
def C (s : ℕ) : Rule := ⟨2,0,1,1,s,0⟩
def B14 : Rule := ⟨1,0,1,0,4,0⟩
def B23 : Rule := ⟨1,0,2,0,3,0⟩
def R (c : ℕ) : Rule := ⟨6,1,1,0,1,c⟩

end OddHeight.Strip
#print axioms OddHeight.Strip.certified

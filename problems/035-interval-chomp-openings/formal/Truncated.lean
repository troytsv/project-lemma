import QuietLengths
import FloorBound
namespace Screen
open Interval Layers
noncomputable section
variable {a c r m i b x y d n : Nat} {P Q : Board}

/-- Even on an infinite board an attack below d only sees a finite initial segment. -/
def clip (d : Nat) (P : Board) : Board := fun x => P x ∧ x<d

theorem shorten (h : Front a c P b Q) (g : b≤d) : Front a c P b (clip d Q) := by
  refine ⟨fun _ p => h.1 _ p.1,fun _ v p => ⟨h.2.1 _ v p,by omega⟩,?_⟩
  intro y p x u k
  exact ⟨h.2.2 y p.1 _ u k,by have := p.2; unfold D at k; omega⟩

theorem erase (a c x : Nat) (P : Board) (u : x+2*a≤d) :
    cut a c (clip d P) x=cut a c P x := by
  funext y; apply propext
  exact ⟨fun p => ⟨p.1.1,p.2⟩,fun p => ⟨⟨p.1,by have := p.2; unfold D at *; omega⟩,p.2⟩⟩

theorem finiteAttack (h : Front a c P b Q) (k : x<b) (p : goodAt a c off Q x) :
    ∃ R, Front a c P b R ∧ (∀ j, R j → j<max b (x+2*a)) ∧ goodAt a c off R x := by
  let n := max b (x+2*a)
  refine ⟨clip n Q,shorten h (by unfold n; omega),fun _ q => q.2,⟨p.1,by unfold n; omega⟩,?_⟩
  rw [erase _ _ _ _ (by unfold n; omega)]
  exact p.2

def base (a m : Nat) := 5*a+m-2
def slot (m i : Nat) := 2≤i ∧ i≤m-2 ∧ i%2=0
def earlier (a c m : Nat) := Front a c (Physical.Board a c) (base a m)
def fromA (a m : Nat) (P : Board) := slide (base a m) allPts P
def seed (a c m : Nat) (Q : Board) :=
  Blocks.fill (base a m) (Physical.Board a c) (clip a Q)
def recognize (a c m : Nat) : Mark :=
  fun Q => ∃ i, slot m i ∧ Loss a c off (cut a c (seed a c m Q) (4*a+i))

theorem complete (s : Params a c r m) : Region a c := by
  have := s.away; have := s.size; have := s.length; have := s.cm
  unfold Region; omega

theorem small (s : Params a c r m) (v : slot m i) : 4*a+i<base a m ∧
    Physical.Board a c (4*a+i) := by
  have := s.length; have := s.size
  unfold slot at v; unfold base
  exact ⟨by omega,by rw [show 4*a+i=2*a+(2*a+i) by omega]; exact fullAfter (complete s) (by omega) _⟩

theorem seedFront (s : Params a c r m) (Q : Board) :
    earlier a c m (seed a c m Q) := by
  have : Blocks.suffix (Physical.Board a c) (base a m) := fullAfter (complete s) (by unfold base; omega)
  rw [earlier,←Nat.add_zero (base a m)]
  refine Blocks.extend this ⟨fun _ _ => trivial,by intro i u; omega,?_⟩
  intro j p k _ h
  have := p.2; unfold D at h
  rwa [show k=j by omega]

theorem persists (s : Params a c r m) (v : slot m i) (k : base a m≤x)
    (e : ¬D a c (4*a+i) x) :
    base a m + edge r m ≤ x ∧ x < base a m + a := by
  have := s.length; have := s.size; have := s.cm
  unfold slot at v; unfold D at e; unfold base at *; unfold edge; omega

theorem agrees (s : Params a c r m) (v : slot m i)
    (h : earlier a c m P) (g : earlier a c m Q)
    (u : ∀ j, edge r m≤j → j<a → (P (base a m+j) ↔ Q (base a m+j))) :
    cut a c P (4*a+i)=cut a c Q (4*a+i) := by
  funext j; apply propext; unfold cut
  apply and_congr_left; intro t
  by_cases y : j<base a m
  · exact ⟨fun w => g.2.1 j y (h.1 j w),fun w => h.2.1 j y (g.1 j w)⟩
  have := persists s v (by omega) t
  rw [show j=base a m+(j-base a m) by omega]
  exact u _ (by omega) (by omega)

theorem inSeed (a c m : Nat) (Q : Board) (u : i<a) :
    seed a c m Q (base a m+i) ↔ Q i := by
  simp only [seed,Blocks.fill,clip,Nat.add_sub_cancel_left,and_iff_left u]
  simp; intro h; omega

theorem recognizeAt (s : Params a c r m) (h : earlier a c m P) :
    recognize a c m (fromA a m P) ↔
      ∃ i, slot m i ∧ goodAt a c off P (4*a+i) := by
  have e (i) (v : slot m i) :
      cut a c (seed a c m (fromA a m P)) (4*a+i)=cut a c P (4*a+i) := by
    apply agrees s v (seedFront s _) h
    intro j _ u; rw [inSeed _ _ _ _ u]; exact and_iff_right trivial
  constructor
  · rintro ⟨i,v,k⟩
    rw [e i v] at k
    exact ⟨i,v,h.2.1 _ (small s v).1 (small s v).2,k⟩
  rintro ⟨i,v,_,k⟩
  exact ⟨i,v,by rw [e i v]; exact k⟩

end
end Screen


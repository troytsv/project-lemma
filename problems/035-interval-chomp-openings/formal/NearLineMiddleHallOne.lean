import NearLineMiddleHallBand
namespace NearPass.Hall
open Interval NearRim
noncomputable section
variable {a c x y z i j r m b : Nat} {P Q : Board}

set_option maxHeartbeats 1000000


def FullB (a c : Nat) (P : Board) := ∀ i, i<k a c → P (a+i)
def Stable (a c m : Nat) (P : Board) :=
  Even a c P ∧ FullB a c P ∧ HallMate a m P ∧ ∀ z, P z → z<2*a+k a c+m

structure Odd (a c m : Nat) (P : Board) : Prop extends Rows a c P where
  unpaired : above a P%2=1
  full : FullB a c P
  mate : HallMate a m P
  limit : ∀ z, P z → z<2*a+k a c+m

theorem Odd.move (s : Size a c) (u : Odd a c m P) (l : a<x) (r : x<2*a)
    (p : P x) : Rows a c (cut a c P x) ∧ above a (cut a c P x)%2=0 := by
  have := s.width
  have n : above a (cut a c P x)+1=above a P := dPop (by omega) (by omega) r p
  have := u.unpaired
  exact ⟨u.toRows.keep l,by omega⟩

theorem Odd.restore (s : Size a c) (h : m≤c-2) (u : Odd a c m P)
    (l : a+k a c≤x) (r : x<2*a) (p : P x) (t : T a (cut a c P x) a%2=0) :
    Answer a c (Stable a c m) P := by
  have := s.width; have := s.offset; have k' : c-2<k a c := by unfold k; omega
  obtain ⟨g,n⟩ := u.move s (by omega) r p
  exact .inr ⟨x,p,⟨g,n,t⟩,fun i e => survives (u.full i e) (by omega) (by omega),
    afterMate s h u.mate (by omega) r (by omega),fun _ v => u.limit _ v.1⟩

theorem Odd.extend (s : Size a c) (u : Odd a c m P)
    (l : 2*a+k a c≤z) (p : P z) (e : (z-a+1-a)%2=0) :
    ∃ x, x<2*a ∧ z<x+a ∧ P x := by
  have := s.width; have := s.offset
  have r := u.bound _ p
  have v : pop P a (z-a+1)=z-a+1-a := by
    apply popfull; intro i j w
    rw [show i=a+(i-a) by omega]
    by_cases q : i-a<k a c
    · exact u.full _ q
    apply forced s u.toFrame p (by omega) r (by omega)
    unfold k at q ⊢; omega
  have o := u.unpaired; unfold above at o
  rw [Gap.add _ (j:=z-a+1) (by omega) (by omega),v] at o
  obtain ⟨x,j,w,q⟩ := popPoint (show pop P (z-a+1) (2*a)≠0 by omega)
  exact ⟨x,w,by omega,q⟩

theorem Odd.one (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (h : m≤c-2) (u : Odd a c m P) (l : 2*a+k a c≤z) (p : P z)
    (unique : ∀ i, P i → 2*a+k a c≤i → i=z)
    (t : T a P a%2=0) : Answer a c (Stable a c m) P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd
  have r := u.bound z p
  have lm := u.limit _ p
  have q : F a c P=1 := popSingle l r p (fun i j _ g => unique i g j)
  obtain ⟨b,v,j,w,mn⟩ := minNear u.toRows (by rw [counts s,q] at t; omega)
  have u1 : ∀ i, P i → 2*a≤i → 2*a+b≤i := by
    intro i pi k'
    exact Nat.le_of_not_lt (fun d => mn (i-2*a) (by omega) (by rw [show 2*a+(i-2*a)=i by omega]; exact pi))
  have u2 : ∀ i, P i → 2*a≤i → i≤z := by
    intro i pi _; by_cases k' : 2*a+k a c≤i
    · exact Nat.le_of_eq (unique i pi k')
    omega
  by_cases lt : z<2*a+k a c+b
  · exact .inl (clear s ll hl u.toRows u.unpaired (by omega) (by unfold k at v; omega)
      (u.full b v) (fun i pi k' => by have := u1 i pi k'; have := u2 i pi k'; omega))
  have od := mateOdd u.mate j (by omega) w mn
  by_cases eq : z=2*a+k a c+b
  · obtain ⟨x,d,k',px⟩ := u.extend s l p (by unfold k at eq; omega)
    apply u.restore s h (by omega) d px
    have te : T a (cut a c P x) a=T a P a := by
      apply popEq; intro i lo hi
      exact ⟨And.left,fun pi => survives pi (by omega) (by have := u2 i pi lo; omega)⟩
    rwa [te]
  have mk : m<k a c := by unfold k; omega
  have px := u.full (b+1) (by omega)
  obtain ⟨rr,n⟩ := u.move s (by omega) (by unfold k at mk; omega) px
  have pb := (bMove (x:=a+(b+1)) s (by omega) (by omega) (by omega)
    (u.bound _ w)).mpr (show P (2*a+b) ∧ _ from ⟨w,.inl (by omega)⟩)
  have pz := (bMove (x:=a+(b+1)) s (by omega) (by omega) (by omega)
    r).mpr (show P z ∧ _ from ⟨p,.inr (by omega)⟩)
  have g : ∀ i, cut a c P (a+(b+1)) i → 2*a≤i → i=2*a+b ∨ i=z := by
    intro i pi k'
    have i1 := u1 _ pi.1 k'
    have i2 := ((bMove s (by omega) (by omega) k' (u.bound _ pi.1)).mp pi).2
    by_cases a1 : 2*a+k a c≤i
    · exact .inr (unique _ pi.1 a1)
    omega
  have cl : L a c (cut a c P (a+(b+1)))=1 :=
    popSingle (by omega) (by omega) pb (fun _ l' r' t => (g _ t l').resolve_right (by omega))
  have cf : F a c (cut a c P (a+(b+1)))=1 :=
    popSingle l r pz (fun _ l' _ t => (g _ t (by omega)).resolve_left (by omega))
  exact .inl (done px (singleton s ll hl v od ⟨⟨rr,n,by rw [counts s,cl,cf]⟩,pb,
    fun i pi hi => by have := g i pi hi; omega⟩))

#print axioms Odd.one

end
end NearPass.Hall

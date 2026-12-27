import NearLineMiddleHallRows
namespace NearPass.Hall
open Interval NearRim
noncomputable section
variable {a c x y z i j r m b : Nat} {P Q : Board}

set_option maxHeartbeats 1000000


theorem bOdd (u : Even a c P) (l : a≤x) (r : x<2*a) (p : P x) :
    above a (cut a c P x)%2=1 := by
  have n : above a (cut a c P x)+1=above a P := dPop (by omega) l r p
  have := u.evenB; omega

theorem nearOdd (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (f : Frame a c P) (o : above a P%2=1) (g : ¬P (2*a))
    (v : ∀ z, P z → z<2*a+k a c) : ¬Loss a c off P := by
  have := s.width; have := s.offset
  by_cases h : pop P (2*a) (2*a+k a c)=0
  · apply oddPure s ll hl f o
    intro z p; exact Nat.lt_of_not_ge (fun i => popVoid h i (v _ p) p)
  obtain ⟨i,l,r,p,mn⟩ := popMin h
  have j : i≠2*a := fun e => g (e ▸ p)
  have hi : i<3*a := by unfold k at r; omega
  have u : Rows a c P :=
    ⟨f, fun z q => by have t := v z q; unfold k at t; omega,
      forced s f p l hi (by omega : 2*a+0≤i) (by omega), g⟩
  refine clear (x:=i-a) s ll hl u o (by omega) (by omega) ?_ ?_
  · rw [show i-a=a+(i-2*a) by omega]
    apply forced s f p l hi (by omega) (by omega)
  intro z q b
  have t := v z q
  by_cases d : z<i
  · exact False.elim (mn z b d q)
  omega

theorem farOdd (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (f : Frame a c P) (o : above a P%2=1) (v : ∀ i, P i → i<3*a)
    (g : Far a c P) : ¬Loss a c off P := by
  have := s.width; have := s.offset
  by_cases h : F a c P=0
  · apply oddPure s ll hl f o
    intro z p; exact Nat.lt_of_not_ge (fun i => popVoid h (g z p i) (v z p) p)
  obtain ⟨z,l,r,p⟩ := popPoint h
  obtain ⟨b,q⟩ := farForced s f p l r
  have j : c-1<k a c := by unfold k; omega
  have l' : a≤a+k a c := by omega
  have r' : a+k a c<2*a := by unfold k; omega
  have n : above a (cut a c P (a+k a c))+1=above a P := dPop (by omega) l' r' q
  have f' := f.keep (x:=a+k a c) l'
  intro loss
  have free : AFree a c P := fun x _ t => (recursion.mp loss).2 ⟨x,t⟩
  apply done q _ loss
  refine (pure s ll hl f' ?_).mpr ⟨by omega,classify s ll hl f' ?_ ?_⟩
  · intro i pi
    by_cases w : i<2*a
    · exact w
    have h := g i pi.1 (by omega); have t := v i pi.1
    have m := ((bMove s l' r' (by omega) t).mp pi).2
    unfold k at m h; omega
  · intro x w t
    have u : U a (cut a c P (a+k a c)) x=U a P x := cPop (by omega) (by omega)
    obtain ⟨n',h',⟨_,i,i',m,odd⟩|⟨zero,_⟩⟩ := t
    · have hs : H a c (cut a c P (a+k a c)) x=H a c P x := cPop (by omega) (by omega)
      have mb : MinB a P i :=
        ⟨m.1.1,fun k d q => m.2 k d (survives q (by omega) (by omega))⟩
      have tt : T a P x=0 := pop0 (by intro z l r p; have := g z p l; omega)
      exact free x (by omega) ((ll _ f x w).mpr
        ⟨by omega,by omega,.inl ⟨tt,i,i',mb,odd⟩⟩)
    have := g _ zero.1 (by omega); omega
  intro _ _ t
  exact t.middle (c-1) (by omega) (by unfold d; omega) (survives b (by omega) (by omega))

theorem near (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (f : Frame a c P) (v : ∀ z, P z → z<2*a+k a c)
    (p : P a) (g : ¬P (2*a)) (n : above a P%2=0) (o : T a P a%2=0) : Loss a c off P := by
  have := s.width; have := s.offset
  have ev : Even a c P :=
    ⟨⟨f,fun z q => by have h := v z q; unfold k at h; omega,p,g⟩,n,o⟩
  apply defend s ll hl _ (show Even a c P ∧ (∀ z, P z → z<2*a+k a c) from ⟨ev,v⟩)
    (I:=fun Q => Even a c Q ∧ (∀ z, Q z → z<2*a+k a c))
  rintro Q ⟨u,h⟩
  refine ⟨u,?_⟩
  intro x l px
  by_cases r : x<2*a
  · exact .inl (nearOdd s ll hl (u.toFrame.keep l) (bOdd u l r px)
      (fun k => u.gap k.1) (fun z q => h z q.1))
  obtain ⟨y,j,q,m⟩ := opposite u (by omega) px
  exact usePair u (by omega) j q m ⟨evenPair u (by omega) j px q m,fun z t => h z t.1.1⟩

theorem far (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (h : Even a c P) (g : Far a c P) : Loss a c off P := by
  apply defend s ll hl (I:=fun Q => Even a c Q ∧ Far a c Q) _ ⟨h,g⟩
  rintro Q ⟨u,v⟩
  refine ⟨u,?_⟩
  intro x l p
  by_cases r : x<2*a
  · exact .inl (farOdd s ll hl (u.toFrame.keep l) (bOdd u l r p)
      (fun _ q => u.bound _ q.1) (fun _ q => v _ q.1))
  obtain ⟨y,j,q,m⟩ := opposite u (by omega) p
  exact usePair u (by omega) j q m ⟨evenPair u (by omega) j p q m,fun _ t => v _ t.1.1⟩

#print axioms near
#print axioms far

end
end NearPass.Hall

namespace NearPass
open Interval

theorem HighTest.blocksK {a c r : Nat} {P : Board} (h : HighTest a c P r) :
    ¬P (a+k a c) := by
  intro z
  have f := h.farOdd
  have p : 0<r := by
    by_cases t : 0<r
    · exact t
    rw [pop0 (by intros;omega)] at f
    omega
  obtain ⟨i,_,_,o,d,_⟩ := h.minOdd
  have e := d 0 p z
  omega

end NearPass

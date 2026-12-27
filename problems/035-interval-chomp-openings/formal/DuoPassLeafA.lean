import DuoPassFilmHome
namespace Screen.DuoPass.Film
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m d l n i j x y t b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

open Middle

open FifthHigh Narrow

open Dawn
theorem leafEarly (s:Bounds a c k m) (h : Desk a c 1 P) (ym:¬P (5*a-1))
    (e:pop P (4*a+k+3) (5*a)%2=1) (l:1≤i) (u:i≤k) : ¬goodAt a c off P (3*a+i) := by
  have g:=evenTop s
  have t:=(closeBoth s).1
  have v:=(closeBoth s).2
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  by_cases b : i=1
  · subst i
    have f : Room a c (3*a) (cut a c P (3*a+1)):=⟨h.f.toReady.keep s.toSize (by omega),
      fun x l u=>⟨h.f.haveAt _ l (by omega),by unfold D;omega⟩⟩
    have q (j) (b : j<a) (d : j≠1) : cut a c P (3*a+1) (3*a+j) :=
      ⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩
    rintro ⟨_,z⟩
    exact (Interval.recursion.mp z).2 ⟨_,down s f ⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩
      (fun p=>p.2 (.inl rfl)) (iff_of_true (q _ (by omega) (by omega)) (q _ (by omega) (by omega)))
      (fun j l u=>q _ (by omega) (by omega)) (q _ (by omega) (by omega))
      (by intro x p l;have :=p.2;unfold D at this;by_cases r : x=4*a
          · subst x;have :=(h.small 0 (by omega)).mp p.1;omega
          omega)⟩
  by_cases b : i=2
  · subst i
    have eq:headCount a k m P%2=1:=by
      unfold headCount
      rw [show 5*a=4*a+k+m+1 by omega,grow _ (by omega),
        bit0 (show ¬P (4*a+k+m) from by rw [show 4*a+k+m=5*a-1 by omega];exact ym),Nat.add_zero] at e
      exact e
    exact ((Dawn.oddH s g h (by omega) (by omega) eq).flip (by unfold D;omega)).reject
  by_cases b : i=3
  · subst i;exact ((third s h (i:=m+1) (by omega) (by omega)).flip (by unfold D;omega)).reject
  by_cases r : m<i
  · exact (third s h r u).reject
  by_cases f : pop P (4*a+k+i+1) (5*a)%2=0
  · have z:=lane s h (by omega : 2≤3) (by omega) (by omega : 3<i) (by omega)
    exact (h.f.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
      (lane3 s g t v z (by omega) (by omega)
        (by rw [laneTail s (by omega) (by omega) (by omega)];exact f))).reject
  have z:=lane s h (by omega : 2≤2) (by omega) (by omega : 2<i) (by omega)
  exact (h.f.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
    (lane2 s g t z (by omega) (by omega)
      (by rw [laneTail s (by omega) (by omega) (by omega)];omega))).reject



theorem leafTip (s : Bounds a c k m) (h : Desk a c 1 P)
    (x : ∀ t,3≤t→t≤4→¬P (4*a+t)) (y3 : ¬P (4*a+k+3))
    (y : P (4*a+k+4) ∨ P (4*a+k+5))
    (e : pop P (4*a+k+3) (5*a)%2=1) : ¬goodAt a c off P (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  obtain ⟨j,l,u,p,mn⟩ : ∃ j,4≤j ∧ j≤5 ∧ P (4*a+k+j) ∧
      ∀ z,4*a+k+3≤z → z<4*a+k+j → ¬P z := by
    by_cases b:P (4*a+k+4)
    · exact ⟨4,by omega,by omega,b,by intro z l u;rw [show z=4*a+k+3 by omega];exact y3⟩
    refine ⟨5,by omega,by omega,y.resolve_left b,?_⟩
    intro z l u
    rcases (show z=4*a+k+3 ∨ z=4*a+k+4 by omega) with rfl|rfl <;>assumption
  let R:=duo a c P (3*a+j) (4*a+1)
  have r:=h.f.haveAt (3*a+j) (by omega) (by omega)
  have f : Room a c (3*a) P:=⟨h.f.toReady,fun _ l u=>h.f.haveAt _ l (by omega)⟩
  have low (i) (w:i≤k) (n:i≠j) : R (3*a+i):=
    ⟨⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  rintro ⟨_,z⟩
  apply (Interval.recursion.mp z).2
  refine ⟨_,⟨r,by unfold D;omega⟩,?_⟩
  change Loss a c off (duo a c P (4*a+1) (3*a+j));rw [swapped]
  refine yLift s.toSize s.e s.l s.w (P:=R) (kept s.toSize f (by omega) (by omega))
    (low 0 (by omega) (by omega)) (low _ (by omega) (by omega))
    (fun _ l u=>low _ u (by omega)) ?_ ?_ ?_ ⟨j,by omega,by omega,fun p=>p.1.2 (.inl rfl)⟩
  · have a0 : ¬P (4*a) := fun p=>by have :=(h.small 0 (by omega)).mp p;omega
    have q:=Narrow.toggle (a:=a) (by omega) (by omega) r c
    rw [grow _ (by omega : 1≤a),bit1 (show CrestPass.hole a P a by
      unfold CrestPass.hole;rw [show 3*a+a=4*a by omega];exact a0),
      pop0 (fun _ l u q=>q (h.f.haveAt _ (by omega) (by omega)))] at q
    rw [popEq (Q:=CrestPass.hole a (cut a c P (3*a+j))) (by
      intro z l u;unfold R duo CrestPass.hole cut
      rw [and_iff_left (by unfold D;omega:¬D a c (4*a+1) (3*a+z))])]
    omega
  · intro z v l
    have :=h.stop _ v.1.1;have d:=v.1.2;have b:=v.2;unfold D at b d
    by_cases high:4*a+5≤z
    · omega
    obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a≤z)
    by_cases w:z<3
    · have :=(h.small _ w).mp v.1.1;omega
    exact False.elim (x _ (by omega) (by omega) v.1.1)
  rw [Rim.popAdd P (j:=4*a+k+j+1) (by omega) (by omega),grow _ (by omega),bit1 p,pop0 mn] at e
  rw [popEq (Q:=cut a c P (3*a+j)) (by intro z l u;exact and_iff_left (by unfold D;omega))]
  change ys a k (cut a c P (3*a+j))%2=0
  rw [leftTail s P (by omega) (by omega)];omega

#print axioms leafEarly
#print axioms leafTip
end
end Screen.DuoPass.Film

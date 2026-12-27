import CrestPassMidSide
import DuoPassStop
import DuoPassYComplete
namespace Screen.DuoPass.Middle
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast
noncomputable section
variable {a c k m i j x y z u v : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000

def ForkLaw (a c k m : Nat) : Prop :=
 ∀ (P : Board) (i : Nat), Room a c (3*a) P → 3≤i → i≤m →
   (∀ z,z≤a → (P (3*a+z) ↔ z≠i)) → P (4*a+1) →
   (∀ z, P z → 4*a+1<z → (4*a+3≤z ∧ z<4*a+i) ∨ (4*a+k+i<z ∧ z≤5*a)) →
   pop P (4*a+1) (4*a+i)%2=1 → pop P (4*a+k+i+1) (5*a+1)%2=1 → Loss a c off P

structure Skin (a c k m : Nat) (P : Board) : Prop extends Land a c k m P where
  head : P (4*a+1)
  miss : ¬P (4*a+2)
  point : P (5*a+1)
 
structure Draw (a c k m : Nat) (P : Board) : Prop extends Skin a c k m P where
  upper : P (4*a+m) ∨ left a (m+1) P%2=0
  endY : pop P (4*a+k+2) (5*a-1)%2=0

variable (s : Bounds a c k m) (h : Skin a c k m P)
include s h

theorem Skin.join (d : ForkLaw a c k m) (l:2≤i) (u:i≤m)
    (e:left a i P%2=1) (o:tail a k i P%2=1) : Answer a c P (3*a+i) (5*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let R:=duo a c P (3*a+i) (5*a+1)
  have f:Room a c (3*a) R:=CrestPass.kept s.toSize h.room (by omega) (by omega)
  have q(z) (v:z≤a):R (3*a+z) ↔ z≠i:=by
    unfold R duo cut;rw [and_iff_right (h.f.haveAt _ (by omega) (by omega))];unfold D;omega
  have one:R (4*a+1):=⟨⟨h.head,by unfold D;omega⟩,by unfold D;omega⟩
  have g(z) (p:R z) (l:4*a+1<z) : (4*a+3≤z ∧ z<4*a+i) ∨ (4*a+k+i<z ∧ z≤5*a):=by
    have :=h.top _ p.1.1
    have m:z≠4*a+2:=by intro w;subst z;exact h.miss p.1.1
    have t:=p.1.2;have r:=p.2;unfold D at t r;omega
  have y:pop R (4*a+k+i+1) (5*a+1)%2=1 := by
    rw [popEq (Q:=P) (by intro z l u;exact ⟨fun p=>p.1.1,fun p=>⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩⟩)]
    exact o
  refine ⟨h.f.haveAt _ (by omega) (by omega),⟨h.point,by unfold D;omega⟩,show Loss a c off R from ?_⟩
  by_cases t:i=2
  · subst i
    rw [show 4*a+k+2+1=4*a+k+3 by omega,grow _ (by omega)] at y
    by_cases b:R (5*a)
    · rw [bit1 b] at y
      exact Stop.loss s f q one (fun z p=>by by_cases l:4*a+1<z;have :=g _ p l;omega;omega)
        b (by omega)
    rw [bit0 b] at y
    have full(z) (l:3≤z) (u:z≤a):R (3*a+z):=(q _ u).mpr (by omega)
    refine Y.odd s f ((q 0 (by omega)).mpr (by omega)) ((q _ (by omega)).mpr (by omega))
      (mt (q _ (by omega)).mp (by omega)) ?_ one ⟨?_,?_,fun j l v=>full _ (by omega) (by omega)⟩ (by omega)
    · intro z p;by_cases l:4*a+1<z
      · have :=g _ p l;have t:z≠5*a:=by intro w;subst z;exact b p
        omega
      omega
    · intro j l r _;rw [Nat.add_assoc];apply iff_of_true <;> exact full _ (by omega) (by omega)
    intro j l r _;rw [Nat.add_assoc (3*a+k),Nat.add_assoc (3*a) k,Nat.add_assoc (3*a) k]
    apply iff_of_true <;> exact full _ (by omega) (by omega)
  refine d R _ f (by omega) u q one g ?_ y
  rw [popEq (Q:=P) (by intro z l u;exact ⟨fun p=>p.1.1,fun p=>⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩⟩)]
  exact e

theorem Skin.small (d : ForkLaw a c k m) (x : Nat) (l : x<4*a-m) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  by_cases b:x≤3*a
  · exact CoastPass.initial s.toSize s.e h.f (by omega) b
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤x)
  by_cases t:m<i
  · exact (CoastPass.center s.toSize s.e h.f (by omega) (j:=i) (by omega) (by omega)).reject
  by_cases e:left a i P%2=0
  · exact (h.early s (by omega) (by omega) e).reject
  have v:2≤i:=by
    by_cases d:i=1
    · subst i;unfold left at e;rw [pop0 (by intros;omega)] at e;omega
    omega
  by_cases r:tail a k i P%2=0
  · exact (h.right s v (by omega) r).reject
  exact (h.join s d v (by omega) (by omega) (by omega)).reject

omit h in
theorem Draw.front (h : Draw a c k m P) (d : ForkLaw a c k m) (x : Nat) (l : x<4*a) : ¬goodAt a c off P x := by
  by_cases b:x=4*a-1
  · subst x;exact (h.highH s h.endY).reject
  by_cases g:4*a-m≤x
  · exact h.high s g (by omega) h.upper
  exact h.small s d x (by omega)

#print axioms Skin.join
#print axioms Draw.front

end
end Screen.DuoPass.Middle

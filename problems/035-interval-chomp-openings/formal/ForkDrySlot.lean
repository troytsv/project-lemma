import ForkDryBase
namespace Screen.DuoPass.Middle
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast
open FifthHigh
noncomputable section
variable {a c k m i j x y z u v : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000


theorem Mesh.slot (s : Bounds a c k m) (h : Mesh a c k m P)
    (t : 2≤j) (u : j<m) (p : P (4*a+k+j)) (z : hs a P%2=0) :
    ∃ i, P (3*a+i) ∧ (2≤i ∧ i<j ∨ k+j<i ∧ i<k+m) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  apply Classical.byContradiction
  intro f
  let H:=CrestPass.hole a P
  have b (x : Nat) (l : 2≤x) (v : x<j) : H x :=
    fun g=>f ⟨_,g,.inl ⟨l,v⟩⟩
  have c (x : Nat) (l : k+j+1≤x) (v : x<k+m) : H x :=
    fun g=>f ⟨_,g,.inr ⟨by omega,by omega⟩⟩
  have mid (x : Nat) (l : j≤x) (v : x<k+j+1) : ¬H x :=
    fun q=>q (h.link s p (by omega) (by omega))
  have endpt (x : Nat) (l : k+m≤x) (v : x<a+1) : ¬H x := by
    intro q;apply q
    by_cases e:x=k+m
    · subst x;exact h.hm
    rw [show 3*a+x=4*a by omega];exact h.a0
  change pop H 1 (a+1)%2=0 at z
  rw [Rim.popAdd _ (j:=2) (by omega) (by omega),
    pop0 (by intro x l r v;exact v ((show 1=x by omega) ▸ h.q1)),
    Rim.popAdd _ (j:=j) (by omega) (by omega),popfull b,
    Rim.popAdd _ (j:=k+j+1) (by omega) (by omega),pop0 mid,
    Rim.popAdd _ (j:=k+m) (by omega) (by omega),popfull c,pop0 endpt] at z
  omega

theorem Mesh.choose (s : Bounds a c k m) (h : Mesh a c k m P) (z : hs a P%2=0) :
    ¬Loss a c off P ∨
    ∃ i, 2≤i ∧ i<k+m ∧ P (3*a+i) ∧ ys a k (cut a c P (3*a+i))%2=1 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have f:=h.odd;unfold ys at f
  obtain ⟨x,l,u,p,t⟩:=popMin (P:=P) (l:=4*a+k+1) (r:=5*a) (by omega)
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a+k≤x)
  have lo : 2<j := by
    by_cases d : j≤2
    · exact False.elim (h.q2 (h.link s p (by omega) (by omega)))
    omega
  rw [Rim.popAdd _ (j:=4*a+k+j+1) (by omega) (by omega),
    grow _ (by omega),bit1 p,pop0 t] at f
  by_cases d : pop P (4*a+k+j+1) (5*a)=0
  · have found : (∃ i, P (3*a+i) ∧ (2≤i ∧ i<j ∨ k+j<i ∧ i<k+m)) ∨ ¬Loss a c off P := by
      by_cases b : j<m
      · exact .inl (h.slot s (by omega) b p z)
      by_cases e : ∃ i,2≤i ∧ i<j ∧ P (3*a+i)
      · obtain ⟨i,r,u,v⟩:=e;exact .inl ⟨i,v,.inl ⟨r,u⟩⟩
      obtain ⟨r,w,o⟩:=h.remove s
      refine .inr fun g=>(Interval.recursion.mp g).2 ⟨_,h.a0,Dawn.bright s (evenTop s) (closeBoth s).1
        ⟨r,fun b=>h.q2 b.1,by omega,o⟩ ⟨?_,m,⟨by omega,by omega,?_,?_⟩,.inr rfl⟩⟩
      · intro i l v;exact ⟨h.link s p (by omega) (by omega),by unfold D;omega⟩
      · exact ⟨h.link s p (by omega) (by omega),by unfold D;omega⟩
      intro i l v q;exact e ⟨i,l,by omega,q.1⟩
    rcases found with ⟨i,q,v⟩|e
    case inr =>exact .inl e
    have single (y) (a' : 4*a+k+1≤y) (b' : y<5*a) (e : P y) : y=4*a+k+j := by
      by_cases w : y<4*a+k+j
      · exact False.elim (t _ a' w e)
      by_cases g : 4*a+k+j<y
      · have :=monoPop (l:=4*a+k+j+1) P (show y+1≤5*a by omega)
        rw [grow _ (by omega),bit1 e] at this;omega
      omega
    refine .inr ⟨i,by omega,by omega,q,?_⟩
    unfold ys
    rw [popSingle l u (show cut a c P (3*a+i) (4*a+k+j) from ⟨p,by unfold D;omega⟩)
      (by intro y l u p;exact single y l u p.1)]
  obtain ⟨y,v,w,q,m'⟩:=popMin d
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a+k≤y)
  refine .inr ⟨i,by omega,by omega,h.link s q (by omega) (by omega),?_⟩
  rw [leftTail s _ (by omega) (by omega)]
  rw [Rim.popAdd _ (l:=4*a+k+j+1) (j:=4*a+k+i+1) (by omega) (by omega),
    grow _ (by omega),bit1 q,pop0 m'] at f
  omega

#print axioms Mesh.choose
end
end Screen.DuoPass.Middle

import CrestPassRail
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast


def Active (k m i : Nat) := 2≤i ∧ (i≤m ∨ k<i ∧ i≤k+m)

theorem singleton (s : Bounds a c k m) (h : Rail a c k P)
    (t : 2≤j) (u : j≤m) (p : P (4*a+k+j)) (z : hs a P%2=0) :
    ∃ i, P (3*a+i) ∧ (2≤i ∧ i<j ∨ k+j<i ∧ i≤k+m) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  apply Classical.byContradiction
  intro f
  let H:=CrestPass.hole a P
  have b (x : Nat) (l : 2≤x) (v : x<j) : H x :=
    fun g=>f ⟨_,g,.inl ⟨l,v⟩⟩
  have c (x : Nat) (l : k+j+1≤x) (v : x<a) : H x :=
    fun g=>f ⟨_,g,.inr ⟨by omega,by omega⟩⟩
  have mid (x : Nat) (l : j≤x) (v : x<k+j+1) : ¬H x := by
    intro d; apply d
    exact h.link s p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have last : H a := fun q =>by have :=h.top _ q (by omega);omega
  change pop H 1 (a+1)%2=0 at z
  rw [grow _ (by omega),bit1 last,Rim.popAdd _ (j:=2) (by omega) (by omega),
    pop0 (by intro x l r v;exact v ((show 1=x by omega) ▸ h.q1)),
    Rim.popAdd _ (j:=j) (by omega) (by omega),popfull b,
    Rim.popAdd _ (j:=k+j+1) (by omega) (by omega),pop0 mid,popfull c] at z
  omega

theorem neutral (s : Bounds a c k m) (h : Rail a c k P)
    (z : hs a P%2=0) (f : ys a k P%2=1)
    (r : ¬P (3*a+2)) :
    ∃ i, P (3*a+i) ∧ Active k m i ∧ ys a k (cut a c P (3*a+i))%2=1 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  unfold ys at f
  obtain ⟨x,l,u,p,t⟩:=popMin (P:=P) (l:=4*a+k+1) (r:=5*a) (by omega)
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a+k≤x)
  have lo : 2<j := by
    by_cases d : j≤2
    · exact False.elim (r (h.link s p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
    omega
  rw [Rim.popAdd _ (j:=4*a+k+j+1) (by omega) (by omega),
    grow _ (by omega),bit1 p,pop0 t] at f
  by_cases d : pop P (4*a+k+j+1) (5*a)=0
  · obtain ⟨i,q,v⟩:=singleton s h (by omega) (by omega) p z
    have single (y) (a' : 4*a+k+1≤y) (b' : y<5*a) (e : P y) : y=4*a+k+j := by
      by_cases w : y<4*a+k+j
      · exact False.elim (t _ a' w e)
      by_cases g : 4*a+k+j<y
      · have :=monoPop (l:=4*a+k+j+1) P (show y+1≤5*a by omega)
        rw [grow _ (by omega),bit1 e] at this;omega
      omega
    refine ⟨_,q,by unfold Active;omega,?_⟩
    unfold ys
    rw [popSingle l u (show cut a c P (3*a+i) (4*a+k+j) from ⟨p,by unfold D;omega⟩)
      (by intro y l u p;exact single y l u p.1)]
  obtain ⟨y,v,w,q,m'⟩:=popMin d
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a+k≤y)
  have p':=h.link s q (by omega) (by omega) (i:=i) (by omega) (by omega) (by omega) (by omega)
  refine ⟨_,p',by unfold Active;omega,?_⟩
  rw [leftTail s _ (by omega) (by omega)]
  rw [Rim.popAdd _ (l:=4*a+k+j+1) (j:=4*a+k+i+1) (by omega) (by omega),
    grow _ (by omega),bit1 q,pop0 m'] at f
  omega

#print axioms neutral

end
end Screen.DuoPass.FifthHigh

import CoastPassFlat
namespace Screen.Coast.Wing
open Interval Layers Current.Wide.Arch
open Screen.DuoPass
noncomputable section
variable {a c k n i j r x y z t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000


theorem level (s : Bounds a c k n) (l : a-2≤x) (u : x<a)
    (d : z=5*a+(n-1) ∨ z=other a x) (b : i=n-2 ∨ i=x+n-a)
    (v : 4*a-n≤y) (h : y<5*a+(n-1)) (ex : y≠4*a+x)
    (pr : z=other a x → y≠z) :
    let r := highReply a k n x i y
    2*a≤r ∧ r<5*a ∧ r≠4*a+x ∧ ¬D a c y r ∧
    ∀ t, 5*a+(k+2)≤t → t<6*a-n+i → D a c y t ∨ D a c r t := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  unfold highReply other D at *
  (repeat' split)
  all_goals refine ⟨by omega,by omega,by omega,by omega,?_⟩
  all_goals intro t lt ht;omega

theorem heavyRule (s : Bounds a c k n) (l : a-2≤x) (u : x<a) :
    Legal a c k n (raised a c n x) (5*a+(n-1)) (5*a+x)
      (highReply a k n x (x+n-a)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  intro y v h r
  have z : y<5*a+(n-1) ∧ y≠4*a+x := by
    rcases h with ⟨a,_,j,_⟩|⟨m,_,t⟩ <;> omega
  obtain ⟨b,e,d,m,g⟩:=level s l u (.inl (rfl : 5*a+(n-1)=_))
    (.inr (rfl : x+n-a=_)) v z.1 z.2 (by unfold other;omega)
  exact ⟨⟨.inl ⟨e,point s b,d,by omega⟩,m⟩,fun t a b=>g _ a (by omega)⟩

theorem clearRule (s : Bounds a c k n) (l : a-2≤x) (u : x<a) :
    Legal a c k n (clear a c n x) (other a x) (6*a-2)
      (highReply a k n x (n-2)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  intro y v h r
  have z : y<5*a+(n-1) ∧ y≠4*a+x := by
    have p:=h.2;unfold D at p
    rcases h.1 with ⟨a,_,j,_⟩|⟨m,_,t⟩ <;> omega
  obtain ⟨b,e,d,m,g⟩:=level s l u (.inr (rfl : other a x=_))
    (.inl (rfl : n-2=_)) v z.1 z.2 (fun _=>r)
  exact ⟨⟨⟨.inl ⟨e,point s b,d,by omega⟩,by unfold D;omega⟩,m⟩,fun t a b=>g _ a (by omega)⟩
#print axioms heavyRule
#print axioms clearRule
end
end Screen.Coast.Wing

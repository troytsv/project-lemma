import CoastPassCases
namespace Screen.Coast.Wing
open Interval Layers Current.Wide.Arch
open Screen.DuoPass
noncomputable section
variable {a c k n i j r x y z t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000


theorem point (s : Bounds a c k n) (u : 2*a≤z) : Physical.Board a c z := by
  rw [show z=2*a+(z-2*a) by omega];exact fullAfter s.region (by omega) _

theorem lowRule (s : Bounds a c k n) {q u : Nat}
    (r : q=n ∨ q=n-2) (v : n-2≤u) (b : u≤n)
    (m : ∀ z, P z → z<5*a ∨ z=5*a)
    (z₀ : ∀ z, 2*a≤z → z≤4*a+n → z≠4*a+1 → P z) :
    Legal a c k n P 0 (6*a-n+u) (lowReply a q u) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  intro z d h _
  have :=m z h
  refine ⟨⟨z₀ _ ?_ ?_ ?_,?_⟩,?_⟩
  · unfold lowReply;(repeat' split) <;>omega
  · unfold lowReply;(repeat' split) <;>omega
  · unfold lowReply;(repeat' split) <;>omega
  · unfold lowReply D;(repeat' split) <;>omega
  intro t l r;unfold lowReply D;(repeat' split) <;> omega

theorem lightRule (s : Bounds a c k n) (l : a-2≤x) (u : x≤a) :
    Legal a c k n (flat a c x) 0 (5*a+x) (lowReply a n (x+n-a)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  rw [show 5*a+x=6*a-n+(x+n-a) by omega]
  refine lowRule s (.inl rfl) (by omega) (by omega) ?_ ?_
  · rintro z (⟨h,_⟩|⟨t,_,d⟩) <;> omega
  intro z b d q;exact .inl ⟨by omega,point s b,by omega,q⟩

theorem finalRule (s : Bounds a c k n) (l : a-2≤x) (u : x<a) :
    Legal a c k n (last a c n x) 0 (6*a-2) (lowReply a (n-2) (n-2)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  rw [show 6*a-2=6*a-n+(n-2) by omega]
  refine lowRule s (.inr rfl) (by omega) (by omega) ?_ ?_
  · intro z p
    have p₀:=p.1.1.1;have p₁:=p.2
    unfold D at p₁
    rcases p₀ with ⟨r,_⟩|⟨t,y,r⟩ <;> omega
  intro z b d q
  unfold last duo clear cut other D
  exact ⟨⟨⟨.inl ⟨by omega,point s b,by omega,by omega⟩,by omega⟩,by omega⟩,by omega⟩

#print axioms lightRule
#print axioms finalRule
end
end Screen.Coast.Wing

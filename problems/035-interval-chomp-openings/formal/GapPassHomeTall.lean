import GapPassHomeNext
namespace Screen.DuoPass.Film
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace Shade
open ZeroRead
open ZeroRead.Spur
variable (s:Bounds a c k n) (p:Stack a c k n i r P)
include s p

theorem Stack.far (v:i+1<t) (u:t<k+n) (o:k+r<t → (t-k)%2=1):
    Branch a k n i (duo a c P (3*a+t) (3*a+(i+1))):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx;have :=p.high
  let T:=duo a c P (3*a+t) (3*a+(i+1))
  change Branch a k n i T
  have eq (z) (l:z≤k):CrestPass.hole a T z ↔ z=i+1 ∨ z=t:=by
    unfold CrestPass.hole T duo cut D;rw [and_iff_right (p.base _ l)];omega
  by_cases edge:i+4>n
  · left;rw [pop0 (by intros;omega)]
  by_cases early:t≤n-2
  · left
    have count:=popDrop (P:=CrestPass.hole a T) (Q:=fun z=>z=t)
      (show i+1≤i+1 by omega) (show i+1<n-1 by omega)
      ((eq _ (by omega)).mpr (.inl rfl))
      (by intro z l r;rw [eq _ (by omega)];omega)
    rw [popSingle (P:=fun z=>z=t) (x:=t) (by omega) (by omega) (rfl:t=t) (by intro z _ _ g;exact g)] at count
    omega
  have b:=show max r (t-k)=r ∨ max r (t-k)=t-k by omega
  refine .inr ⟨by omega,?_,max r (t-k),?_,by omega,?_,?_⟩
  · intro z l r;unfold T duo cut D;rw [and_iff_right (p.base _ (by omega))];omega
  · by_cases l:k+r<t
    · have :=o l;omega
    omega
  · intro g;have :=g.1.2;unfold D at this
    have w:max r (t-k)=r:=by omega
    rw [w] at g
    exact p.drop g.1.1
  intro z l r;exact ⟨⟨p.run _ (by omega) r,by unfold D;omega⟩,by unfold D;omega⟩

theorem Stack.tall (il:4≤i) (h:P (3*a+t)) (v:i+1<t) (u:t<k+n) (o:k+r<t → (t-k)%2=1):
    Answer a c P (3*a+t) (3*a+(i+1)):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx;have :=p.high
  let T:=duo a c P (3*a+t) (3*a+(i+1))
  have low (z) (l:z≤i):T (3*a+z):=⟨⟨p.base _ (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  have g:cut a c P (3*a+t) (3*a+(i+1)):=⟨p.base _ (by omega),by unfold D;omega⟩
  refine ⟨h,g,Column.play (i:=i) (b:=i) (P:=T) s
    ⟨⟨kept s.toSize p.f (by omega) (by omega),low 0 (by omega),low 1 (by omega),
      ⟨il,p.idx.2.2,low _ (by omega),fun z l r e=>iff_of_true (low _ (by omega)) (low _ (by omega))⟩,
      p.idx.2.1,⟨t,fun z l r d=>⟨⟨p.base _ r,by unfold D;omega⟩,by unfold D;omega⟩⟩,
      fun q=>p.absent q.1.1,⟨⟨p.run _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩,
      twice (by omega) (by omega) h (by omega) (by omega) g p.h,
      fun z q=>p.cap _ q.1.1,p.far s v u o⟩,by omega,fun z r=>low _ (by omega),?_⟩⟩
  intro z l
  constructor
  · intro q;have :=p.cap _ q.1.1;have :z≠4*a+i:=fun e=>p.miss (e ▸ q.1.1)
    have :=q.2;unfold D at this;omega
  intro b;exact ⟨⟨p.head _ l b,by unfold D;omega⟩,by unfold D;omega⟩
#print axioms Stack.far
#print axioms Stack.tall
end Shade
end
end Screen.DuoPass.Film

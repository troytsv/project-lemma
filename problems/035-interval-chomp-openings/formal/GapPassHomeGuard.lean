import GapPassHomeOdd
import CoastPassXOrd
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

def Branch (a k n i : Nat) (P:Board):Prop :=
  pop (CrestPass.hole a P) (i+1) (n-1)%2=0 ∨
  (i+4≤n ∧ (∀ t,i<t → t≤n-2 → (P (3*a+t) ↔ t≠i+1)) ∧
   ∃ r,r%2=1 ∧ r<n ∧ ¬P (3*a+(k+r)) ∧ (∀ t,r<t → t≤n → P (3*a+(k+t))))

structure RailQ (a c k n i : Nat) (P:Board) : Prop where
  f:Room a c (3*a) P
  q0:P (3*a)
  q1:P (3*a+1)
  pref:Prefix a i P
  u:i+2≤n
  mid:∃ y,∀ t,n<t → t≤k → t≠y → P (3*a+t)
  absent:¬P (4*a)
  last:P (3*a+(k+n))
  e:hs a P%2=1
  cap:∀ z,P z → z≤4*a+k+1
  branch:Branch a k n i P

theorem Branch.same (s:Bounds a c k n) (_u:i+2≤n) (b:Branch a k n i P)
    (q:∀ t,i<t → t≤a → (R (3*a+t) ↔ P (3*a+t))): Branch a k n i R:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  rcases b with e|⟨l,f,r,o,rn,g,w⟩
  · left;rw [popEq (Q:=CrestPass.hole a P)]
    · exact e
    intro t l r;exact not_congr (q _ (by omega) (by omega))
  exact .inr ⟨l,fun t l r=>(q _ l (by omega)).trans (f _ l r),r,o,rn,
    fun h=>g ((q _ (by omega) (by omega)).mp h),fun t b d=>(q _ (by omega) (by omega)).mpr (w _ b d)⟩

variable (s:Bounds a c k n) (p:RailQ a c k n i P)
include s p

theorem RailQ.low (l:x≤3*a): ¬goodAt a c off P x:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  obtain ⟨y,m⟩:=p.mid
  by_cases h:y=k-1
  · exact Narrow.Shift.allLow s p.f p.q0 p.q1 (m (k-2) (by omega) (by omega) (by omega)) x l
  exact Narrow.allLow s p.f p.q0 p.q1 (m (k-1) (by omega) (by omega) (by omega)) x l

theorem RailQ.one : ¬goodAt a c off P (3*a+1):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.pref.il;have :=p.u
  let T:=cut a c P (3*a+1)
  have f:Room a c (3*a) T:=⟨p.f.toReady.keep s.toSize (by omega),
    fun z l r=>⟨p.f.haveAt _ l r,by unfold D;omega⟩⟩
  have eq (t) (l:1<t) (u:t≤a):T (3*a+t) ↔ P (3*a+t):=and_iff_left (by unfold D;omega)
  have zero:T (3*a):=⟨p.q0,by unfold D;omega⟩
  have one:¬T (3*a+1):=fun h=>h.2 (.inl rfl)
  have pre:Prefix a i T:=⟨p.pref.il,p.pref.ie,(eq _ (by omega) (by omega)).mpr p.pref.tip,by
    intro t l u e;rw [eq _ (by omega) (by omega),eq _ (by omega) (by omega)];exact p.pref.pair t l u e⟩
  have cap (z) (h:T z):z<4*a:=by
    have :=p.cap _ h.1;have :=h.2;have :z≠4*a:=fun e=>p.absent (e ▸ h.1)
    unfold T cut D at h;omega
  rintro ⟨h,d⟩
  rcases p.branch.same (R:=T) s p.u (fun t l r=>eq _ (by omega) r) with e|⟨l,v,r,o,u,g,w⟩
  · have b:=pre.even
    apply (Interval.recursion.mp d).2
    refine ⟨_,downEven s f zero one pre (by omega) ?_ ((eq _ (by omega) (by omega)).mpr p.last)
      (fun z q l=>by have :=cap _ q;omega)⟩
    unfold Bend.cost at b ⊢;unfold T at b e
    rw [show n-2+1=n-1 by omega,Rim.popAdd _ (j:=i+1) (by omega) (by omega)]
    omega
  have even:hs a T%2=0:=by
    have :=p.e;unfold hs at this ⊢;unfold T;rw [←Narrow.toggle (by omega) (by omega) h c];omega
  apply darkSide s f zero cap even _ pre one l v o u g w d
  obtain ⟨y,m⟩:=p.mid
  apply maxTwo (i:=y) (j:=y)
  intro t l r g;apply Classical.byContradiction;intro b
  exact g ((eq _ (by omega) (by omega)).mpr (m _ (by omega) (by omega) (by omega)))

#print axioms RailQ.low
#print axioms RailQ.one
end Shade
end
end Screen.DuoPass.Film

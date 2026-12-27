import GapPassHomeLine
import GapPassHomeDown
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



theorem dimWide (n:Nat) (p:Prefix a i P) (o:r%2=1 ∨ r≤i+1)
    (g:∀ t,1≤t → t≤3+2*n → joint a k P t ∈ glyphs)
    (u:¬P (3*a+(k+r))) (d:∀ t,r<t → t≤3+2*n → P (3*a+(k+t)))
    (one:¬P (3*a+1))
    (f:∀ t,i<t → t≤3+2*n → (P (3*a+t) ↔ t≠i+1))
    (h:(z,weight a k P (3+2*n)%2) ∈ tab (light i r n)):
    CrestRead.inside (joint a k P) Profile.right n z=0:=by
  have :=p.il;have :=p.ie
  induction n generalizing z with
  | zero =>
    have e : weight a k P 0=0 := by
      unfold weight;rw [pop0 (by intros;omega),pop0 (by intros;omega)]
    rw [light,ite_eq_left (by omega),show 3+2*0=0+1+1+1 by omega,growW,growW,growW,e,Nat.zero_add] at h
    rw [CrestRead.inside]
    refine shut h (g _ (by omega) (by omega)) (g _ (by omega) (by omega)) (g _ (by omega) (by omega)) ?_ ?_
    · exact double p (by omega) (by omega) (by omega)
    exact offB.mpr one
  | succ n ih =>
    rw [CrestRead.inside]
    apply ih (fun _ l r=>g _ l (by omega)) (fun _ l r=>d _ l (by omega)) (fun _ l r=>f _ l (by omega))
    rw [show 3+2*(n+1)=3+2*n+1+1 by omega,growW,growW] at h
    by_cases low:3+2*n<i
    · rw [light,ite_eq_left low]
      refine flank (t:=light i r (n+1)) (by unfold light Spur.flag;repeat' first | omega | split) h
        (g _ (by omega) (by omega)) (g _ (by omega) (by omega)) ?_
      by_cases edge:i=3+2*n+1
      · left;constructor
        · apply offB.mpr;rw [f _ (by omega) (by omega)];omega
        subst i;exact onB.mpr p.tip
      right
      refine ⟨?_,by unfold light;rw [ite_eq_left (by omega)]⟩
      exact double p (by omega) (by omega) (by omega)
    rw [light,ite_eq_right (by omega)] at h
    rw [light,ite_eq_right low,←stepFlag n u (fun _ b v=>d _ b (by omega))]
    refine walk (by unfold Spur.flag;split <;> omega) h (g _ (by omega) (by omega)) ?_
      (g _ (by omega) (by omega)) ?_ <;> exact onB.mpr ((f _ (by omega) (by omega)).mpr (by omega))


theorem darkWide (sz:Bounds a c k m) (room:Room a c (3*a) P)
    (zero:P (3*a)) (cap:∀ z,P z → z<4*a)
    (e:hs a P%2=0) (few:pop (CrestPass.hole a P) (m+1) (k+1)≤2)
    (p:Prefix a i P) (one:¬P (3*a+1)) (j:i+4≤m)
    (f:∀ t,i<t → t≤m-2 → (P (3*a+t) ↔ t≠i+1))
    (o:r%2=1 ∨ r≤i+1) (u:r<m) (g:¬P (3*a+(k+r))) (w:∀ t,r<t → t≤m → P (3*a+(k+t))):
    ¬Loss a c off P:=by
  have :=sz.w;have :=sz.l;have :=sz.sum;have :=sz.offset
  have a₀:¬P (4*a):=fun p=>Nat.lt_irrefl _ (cap _ p)
  apply Dawn.readFail sz.toSize sz.e (by omega) room zero (fun z p=>Nat.le_of_lt (cap _ p)) few
  intro n s b v z
  rw [offB.mpr a₀,header]
  refine dimWide n p o (fun _ l u=>z _ l (by omega)) g
    (fun _ l u=>w _ l (by omega)) one (fun _ l u=>f _ l (by omega)) ?_
  rw [light,ite_eq_right (by omega)]
  have t:=Spur.enter v (z (3+2*n+3) (by omega) (by omega))
    (by simp only [joint,Nat.add_assoc (3*a) k,onB];exact w _ (by omega) (by omega))
    (z (3+2*n+2) (by omega) (by omega)) (z (3+2*n+1) (by omega) (by omega))
    (by simp only [joint,onB];rw [f _ (by omega) (by omega)];omega)
  rw [whereAt n (by omega) g (fun _ l u=>w _ l (by omega))] at t
  have h := Spur.measure sz e a₀
  have q : weight a k P m = weight a k P (3+2*n) + gap (joint a k P (3+2*n+1)) +
      gap (joint a k P (3+2*n+2)) + gap (joint a k P (3+2*n+3)) := by
    rw [←b,show 3+2*n+3=3+2*n+1+1+1 by omega,growW,growW,growW]
  rw [show weight a k P (3+2*n)%2 =
    (1+pop (CrestPass.hole a P) (m+1) (k+1)+gap (joint a k P (3+2*n+3))+
      gap (joint a k P (3+2*n+2))+gap (joint a k P (3+2*n+1)))%2 by omega]
  exact t


#print axioms darkWide
end Shade
end
end Screen.DuoPass.Film

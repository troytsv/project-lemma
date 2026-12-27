import TiltNestTop
import TiltNestShed
import TiltNestReply
import TiltNestPair
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace Croft
open UpperShelf
open Screen.Coast
variable {a c k m n r i j h g l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 4200000



theorem Garden.loss (s : Bounds a c k m) (u : Garden a c k m b g h t P) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  induction n : count P (5*a) using Nat.strongRecOn generalizing P t with
  | ind _ ih =>
    have :=u.l;have :=u.ge;have :=u.le;have :=u.top;have :=u.hE;have :=u.tE;have :=u.gO
    have again {x v : Nat} (p : P x) (r : Loss a c off (cut a c P x))
        (pair : ∃ y,cut a c P x y ∧ Garden a c k m b g h v (duo a c P x y)) : False := by
      obtain ⟨y,q,w⟩ :=pair
      have lt : x<5*a := by
        by_cases z : 4*a≤x
        · have :=u.cap _ p z;omega
        omega
      have dec :=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (5*a) lt
      exact (recursion.mp r).2 ⟨y,q,ih _ (n ▸ dec) w rfl⟩
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,r⟩
    by_cases w : 4*a≤x
    · exact again p r (u.upstairs s p w)
    by_cases surv : ∃ z,4*a≤z ∧ cut a c P x z
    case neg =>
      have eq : cut a c (fun z=>P z ∧ z<4*a) x=cut a c P x := by
        funext z;apply propext
        exact ⟨fun p=>⟨p.1.1,p.2⟩,fun q=>⟨⟨q.1,by by_cases v:4*a≤z;exact False.elim (surv ⟨z,v,q⟩);omega⟩,q.2⟩⟩
      exact (recursion.mp (u.bare s)).2 ⟨x,⟨p,by omega⟩,by rwa [eq]⟩
    obtain ⟨z,l,q,d⟩ :=surv
    have :=u.cap z q l
    unfold D at d
    by_cases v : x<3*a
    · obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le (by omega : 2*a+k≤x)
      rw [Nat.add_assoc] at e;subst x
      have :=(u.d _ (by omega)).mp p
      by_cases z : i<t
      · exact (recursion.mp r).2 (u.mark s (by omega) z)
      have : i=t := by omega
      subst i
      by_cases v : h<t
      · exact again p r (u.lower s v)
      have : t=h := by omega
      subst t;exact (u.topMove s).reject ⟨p,r⟩
    by_cases j : x=3*a
    · subst x;exact (recursion.mp r).2 ⟨_,u.zero s⟩
    by_cases k' : x≤3*a+k
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3*a≤x)
      exact (u.low s (by omega) (by omega) p).reject ⟨p,r⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3*a+k≤x)
    by_cases r' : i≤h
    · exact (u.high s (by omega) ((u.hh _ (by omega) r').mp p) p).reject ⟨p,r⟩
    have lt : i≤t := Nat.le_of_not_gt fun e=>u.dark _ e (by omega) p
    exact again p r (u.mate s (by omega) lt p)
#print axioms Garden.loss

end Croft
end
end Screen.DuoPass.FifthHigh


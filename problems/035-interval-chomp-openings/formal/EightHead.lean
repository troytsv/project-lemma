import EightHeadCenter
import EightHeadNeed
namespace Interval.Eight.Head
open MiddlePass
open Rim hiding ground
noncomputable section
variable {a b i j x y z r : Nat} {P : Board}
set_option maxHeartbeats 1400000

theorem highWins (lo:31≤a) (odd:a%2=1) (h:Frame a 8 P)
    (l:b<6) (e:b%2=1) (high:High a (slide a allPts P) b) :
    goodAt a 8 off P (a-7+b+1) := by
  have s:EightHeadCore.Range a 8:=⟨by omega,by omega,rfl,odd⟩
  obtain ⟨u,v,t⟩:=pair.mp high
  have y:P (a-7+b+1):=h.base _ (by omega) (.inr (by omega))
  refine ⟨y,Tips.loss (b:=b) s ⟨h.field.cutAt (Nat.zero_le _),l,
    ⟨(u b (by omega)).mpr rfl,by unfold D;omega⟩,
    ⟨(v b (by omega)).mpr rfl,by unfold D;omega⟩,?_,?_,?_,?_⟩⟩
  · intro z p
    have d:=p.2;unfold D at d
    have small:z<2*a:=by
      by_cases q:z<2*a
      · exact q
      have i:=h.field.2.2 _ p.1 (a+7) (.inr (by omega)) (by unfold D;omega)
      have :=(u 7 (by omega)).mp i;omega
    by_cases jj:z<a
    · exact .inl jj
    by_cases r:z<a+(a-15)
    · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega:a≤z)
      have :=(u j (by omega)).mp p.1;omega
    by_cases right:z<a+(a-7)
    · omega
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega:a+(a-7)≤z)
    have :=(v j (by omega)).mp p.1;omega
  · have eq:=dPop (a:=a) (c:=8) (l:=a-7+b+1) (r:=a) (by omega) (by omega) (by omega) y
    rw [popfull (P:=P) (by intro z i j;exact h.base _ j (.inr (by omega)))] at eq
    omega
  · rw [cPop (by omega) (by omega)];exact t
  have :=EightHeadCore.countA s h.field h.base
  have :=ground_one (by omega:a-7+b+1<a) y 8
  omega

theorem early (lo:31≤a) (odd:a%2=1) (h:Frame a 8 P) :
    (∃ x,x<a ∧ goodAt a 8 off P x) ↔ trigger a (slide a allPts P) := by
  have s:EightHeadCore.Range a 8:=⟨by omega,by omega,rfl,odd⟩
  have law:=EightHeadCore.lowLaw s _ h
  constructor
  · rintro ⟨x,u,w⟩
    by_cases q:∃ y,y<7 ∧ LowTest a 8 P y
    · obtain ⟨y,l,p⟩:=q
      exact .inl ⟨y,l,(reads lo).mpr p⟩
    have hd:=h.field.1 _ w.1
    by_cases l:x<7
    · exact False.elim (q ⟨x,l,(law x l).mp w⟩)
    by_cases b:x<d a 8
    · exact False.elim (EightHeadCore.middleA s h (by omega) b w)
    unfold Rim.first hole at hd
    unfold MiddlePass.d at b
    obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (by unfold k;omega:k a 8≤x)
    exact .inr (need lo odd h (fun y l p=>q ⟨y,l,p⟩) (by unfold k at u;omega) w)
  rintro (⟨x,l,p⟩|⟨b,l,e,p⟩)
  · exact ⟨x,by omega,(law x l).mpr ((reads lo).mp p)⟩
  exact ⟨_,by omega,highWins lo odd h l e p⟩

theorem localLaw (lo:31≤a) (odd:a%2=1) :
    Local a 8 off (Rim.first a 8) a allPts (trigger a) where
  below P h := by
    rw [or_iff_right (show ¬off P from id)]
    exact early lo odd ⟨⟨h.1.1,by omega,h.1.2.2⟩,h.1.2.1⟩
  strip _ _ _ h _ := False.elim (h trivial)

#print axioms highWins
#print axioms early
#print axioms localLaw
end
end Interval.Eight.Head

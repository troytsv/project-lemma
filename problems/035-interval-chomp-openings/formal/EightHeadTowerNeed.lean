import EightHeadTowerPrefix
namespace Interval.Eight.Tower
open Cube
noncomputable section
variable {a b d e f g h i j k l m n p r t u w x y z : Nat} {s:Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 100000

theorem classify (l:6≤t) (h:i∈mustT (kind k t)):
    (i=0 ∧ (k=0 ∨ 6<t ∨ 3≤k)) ∨
    (i=2-t%2 ∧ 0<k ∧ (k=1 → t%2=0)):=by
  by_cases b:k=0
  · rw [kind,ite_eq_left b] at h;simp [mustT] at h;omega
  rw [kind,ite_eq_right b] at h
  by_cases c:k=1
  · rw [ite_eq_left c] at h
    split at h
    · simp [mustT] at h;omega
    split at h <;>simp [mustT] at h <;>omega
  rw [ite_eq_right c] at h
  rcases (show 4+2*(k%2)+t%2=4 ∨ 4+2*(k%2)+t%2=5 ∨
    4+2*(k%2)+t%2=6 ∨ 4+2*(k%2)+t%2=7 by omega)
    with d|d|d|d <;>rw [d] at h <;>simp [mustT] at h <;>omega

theorem few (lo:31≤a) (o:a%2=1) (f:Chain.First a P t)
    (h:i∈mustT (kind (Chain.stock a P) (t-a))) :
    ∃ x,7≤x ∧ x<a-7 ∧ i=code (Chain.stock a (cut a 8 P x)) (t-a):=by
  by_cases b:Chain.stock a P=0
  · rw [kind,ite_eq_left b] at h
    simp [mustT] at h
    have j:pop P (a+6) (a+7)≤Chain.stock a P:=monoPop P (by omega)
    exact ⟨7,by omega,by omega,by rw [prefixPop (by omega) (by omega),code,ite_eq_left (by omega)];exact h⟩
  obtain ⟨l,u,p,q⟩:=f.resolve_left b
  have c:=countOne l p q
  have d:Chain.stock a P=1+pop P (t+1) (2*a-7):=by
    unfold Chain.stock;rw [Rim.popAdd _ (j:=t+1) (by omega) (by omega),c]
  rcases classify (by omega) h with ⟨rfl,k⟩|⟨rfl,n,k⟩
  · by_cases z:6<t-a
    · exact ⟨7,by omega,by omega,by
        rw [prefixPop (by omega) (by omega),pop0 (by intro x i j;exact q x i (by omega)),code];rfl⟩
    obtain ⟨x,i,j,w⟩:=popPoint (by omega:pop P (t+1) (2*a-7)≠0)
    obtain ⟨y,v,r,g,e⟩:=Chain.least w i
    have two:pop P (a+6) (y+1)=2:=by
      rw [Rim.popAdd _ (j:=t+1) (by omega) (by omega),c,popSingle v (Nat.lt_succ_self _) g (by
        intro z i j a
        by_cases b:z<y
        · exact False.elim (e z i b a)
        omega)]
    have t':y+1<2*a-7:=by
      by_cases q:y+1=2*a-7
      · rw [q] at two;unfold Chain.stock at *;omega
      omega
    exact ⟨y+1-a,by omega,by omega,by
      rw [prefixPop (by omega) (by omega),show a+(y+1-a)=y+1 by omega,two,code];rfl⟩
  have t':t+1<2*a-7:=by
    by_cases q:t+1=2*a-7
    · rw [q] at c
      have :=k c;omega
    omega
  exact ⟨t+1-a,by omega,by omega,by
    rw [prefixPop (by omega) (by omega),show a+(t+1-a)=t+1 by omega,c,code];rfl⟩
end
end Interval.Eight.Tower

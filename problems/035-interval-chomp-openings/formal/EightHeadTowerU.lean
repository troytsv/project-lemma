import EightHeadTowerView
namespace Interval.Eight.Tower
open Cube
noncomputable section
variable {a b d e f g h i j k l m n p r t u w x y z : Nat} {s:Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 100000


theorem uClass (l:6≤t) (u:k=0 ∨ t≤z):
    kind k z∈mayU (kind (k+1) t):=by
  by_cases b:k=0
  · subst k;unfold kind;rw [ite_eq_left (rfl:0=0),ite_eq_right (by decide:¬0+1=0),ite_eq_left (by decide:0+1=1)];(repeat' split) <;>simp [mayU]
  have h:k+1≠0:=by omega
  unfold kind;rw [ite_eq_right b,ite_eq_right h,ite_eq_right (by omega:k+1≠1)]
  rcases (show 4+2*((k+1)%2)+t%2=4 ∨ 4+2*((k+1)%2)+t%2=5 ∨
    4+2*((k+1)%2)+t%2=6 ∨ 4+2*((k+1)%2)+t%2=7 by omega) with d|d|d|d <;>
    rw [d] <;> simp [mayU] <;> (repeat' split) <;>omega

theorem uMust (_l:6≤t):
    kind k t∈mustU (kind (k+1) t):=by
  by_cases b:k=0
  · subst k;unfold kind;rw [ite_eq_left (rfl:0=0),ite_eq_right (by decide:¬0+1=0),ite_eq_left (by decide:0+1=1)];(repeat' split) <;>simp [mustU]
  have h:k+1≠0:=by omega
  unfold kind;rw [ite_eq_right b,ite_eq_right h,ite_eq_right (by omega:k+1≠1)]
  rcases (show 4+2*((k+1)%2)+t%2=4 ∨ 4+2*((k+1)%2)+t%2=5 ∨
    4+2*((k+1)%2)+t%2=6 ∨ 4+2*((k+1)%2)+t%2=7 by omega) with d|d|d|d <;>
    rw [d] <;> simp [mustU] <;> (repeat' split) <;>omega

theorem uMay (r:Shape a P s) (l:a+6≤x) (u:x<2*a-7) (p:P x):
    ∃ t,t∈mayU s ∧ Shape a (cut a 8 P x) t:=by
  obtain ⟨t,h,rfl⟩:=r
  have b:Chain.stock a (cut a 8 P x)+1=Chain.stock a P:=Rim.dPop (by omega) l u p
  obtain ⟨v,j,q,k⟩:=h.resolve_left (by omega)
  obtain ⟨z,w⟩:=Chain.first a (cut a 8 P x)
  refine ⟨_,?_,z,w,rfl⟩
  rw [←b]
  apply uClass (by omega)
  rcases (show Chain.stock a (cut a 8 P x)=0 ∨ _ from w) with d|⟨a',_,g,_⟩
  · exact .inl d
  by_cases f:z<t
  · exact False.elim (k z a' f g.1)
  exact .inr (by omega)

theorem uDrop (r:Shape a P s) (nz:s≠0):
    ∃ x,a+6≤x ∧ x<2*a-7 ∧ P x ∧ ∃ t,t∈mustU s ∧ Shape a (cut a 8 P x) t:=by
  obtain ⟨t,h,rfl⟩:=r
  have b:Chain.stock a P≠0:=by intro w;exact nz (by rw [kind,ite_eq_left w])
  obtain ⟨l,u,p,q⟩:=h.resolve_left b
  have choice : ∃ x,a+6≤x ∧ x<2*a-7 ∧ P x ∧ Chain.First a (cut a 8 P x) t:=by
    by_cases j:Chain.stock a P=1
    · exact ⟨t,l,u,p,.inl (by
        have d:Chain.stock a (cut a 8 P t)+1=Chain.stock a P:=Rim.dPop (by omega) l u p
        omega)⟩
    have other:∃ x,a+6≤x ∧ x<2*a-7 ∧ P x ∧ x≠t:=by
      apply Classical.byContradiction;intro n
      exact j (popSingle l u p (fun x i v w=>Classical.byContradiction fun e=>n ⟨x,i,v,w,e⟩))
    obtain ⟨x,i,v,w,z⟩:=other
    exact ⟨x,i,v,w,.inr ⟨l,u,⟨p,by unfold D;omega⟩,fun y d k f=>q y d k f.1⟩⟩
  obtain ⟨x,i,j,w,z⟩:=choice
  refine ⟨x,i,j,w,_,?_,t,z,rfl⟩
  have d:Chain.stock a (cut a 8 P x)+1=Chain.stock a P:=Rim.dPop (by omega) i j w
  rw [←d];exact uMust (by omega)
end
end Interval.Eight.Tower

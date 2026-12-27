import EdgePassBase
namespace EdgePass
open Interval Rim
noncomputable section
variable {a c x y : Nat} {P : Board}

structure Off (a c : Nat) (P : Board) : Prop extends Floor a c P where
  shut : Shut a c P
  zone : ∀ x, P x → plain a c x ∨ Jay a c x
  n : N c P%2=0
  o : O a c P%2=0
  j : jCount a c P%2=0
  odd : Z a c P%2≠edge a P%2

theorem fixParity (s : Size a c) (u : Off a c P) : Return a c (Base a c) P := by
  have := s.width; have := s.offset
  have e := u.odd
  have h : edge a P≤2 := by
    unfold edge; have := proper P a; have := proper P (a+1); omega
  by_cases k : Z a c P=0
  · have t : toe a P=0 := bit0 (popVoid k (by omega) (by omega))
    obtain ⟨x,⟨l,r⟩,p⟩ := edgePoint (show edge a P=1 by omega)
    have g := lessEdge s ⟨l,r⟩ p
    refine .inr ⟨x,p,.inr (standardOne s (u.shut.after s _) (u.toFloor.after s (lowerFlag s (by omega) (by omega)))
      (fun _ b => u.zone _ b.1) ?_ ?_ ?_ (by omega) ?_ ?_)⟩
    · unfold N; rw [cPop (by omega) (by omega)]; exact u.n
    · rw [stayO s (by omega)]; exact u.o
    · rw [jayStay s (by omega) (by unfold Jay; omega)]; exact u.j
    · rw [sameToe s (by omega) (by omega), t]
    unfold Z; rw [cPop (by omega) (by omega)]; unfold Z at k; rw [k]
  have v : ∃ x, a+2≤x ∧ x<a+c+1 ∧ P x ∧ toe a (cut a c P x)=0 := by
    by_cases p : P (a+2)
    · exact ⟨_,Nat.le_refl _,by omega,p,goneToe s⟩
    obtain ⟨x,l,r,q⟩ := popPoint k
    exact ⟨_,l,r,q,bit0 (fun m => p m.1)⟩
  obtain ⟨x,l,r,p,g⟩ := v
  have d := u.toFloor.after s (x:=x) (lowerFlag s (by omega) (by omega))
  have n : N c (cut a c P x)%2=0 := by unfold N; rw [cPop (by omega) (by omega)]; exact u.n
  have o : O a c (cut a c P x)%2=0 := by rw [stayO s (by omega)]; exact u.o
  have j : jCount a c (cut a c P x)%2=0 := by rw [jayStay s (by omega) (by unfold Jay; omega)]; exact u.j
  have z : Z a c (cut a c P x)+1=Z a c P := dPop (by omega) l r p
  have f := sameEdge (P:=P) (x:=x) s (by omega) (by unfold rim; omega)
  refine .inr ⟨x,p,?_⟩
  by_cases k' : edge a P=0
  · exact .inr (standardOne s (u.shut.after s _) d (fun _ b => u.zone _ b.1) n o j (by omega) g (by omega))
  exact .inl ⟨d,u.shut.after s _,fun _ b => u.zone _ b.1,n,o,j,by omega,by omega⟩

theorem common (s : Size a c) (u : Base a c P) : Good a c P := by
  have := s.width; have := s.offset
  apply strategy _ _ (show bounded P from ⟨2*a,by intro x p; have t:=u.zone x p; unfold plain Jay at t; omega⟩) u
  intro Q v
  have n := v.n; have f := v.toFloor.sum
  have h := v.h; have z := v.z
  constructor
  · rintro (t|⟨_,_⟩)
    · exact t (v.toFloor.quiet s)
    omega
  intro x p
  by_cases l : x≤2
  · exact lowTip s l p (by omega)
  by_cases r : x<c+1
  · exact baseA s v (by omega) r p
  by_cases m : a-3≤x ∧ x<a
  · exact baseQ s v m.1 m.2 p
  have b := v.toFloor.after s (x:=x) (lowerFlag s (by omega) (by omega))
  have d := v.shut.after s x
  have q := v.zone x p
  unfold plain Jay at q
  by_cases k : x<a+4-2*c
  · have b' : O a c (cut a c Q x)+1=O a c Q := dPop (by omega) (by omega) k p
    have o := v.o
    obtain ⟨y,⟨i,j⟩,t,w⟩ := jayExit s d (by omega)
    have g : O a c (duo a c Q x y)+1=O a c (cut a c Q x) := dPop (by omega) i j t
    have e : O a c (duo a c Q x y)%2=0 := by omega
    refine .inr ⟨_,t,.inl ⟨b.after s (lowerFlag s (by omega) (by omega)),d.after s _,fun _ p' => v.zone _ p'.1.1,?_,e,by rw [w],?_,?_⟩⟩
    · unfold N; rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]; exact n
    · rw [sameEdge s (by omega) (by unfold rim; omega),sameEdge s (by omega) (by unfold rim; omega)]; exact h
    unfold Z; rw [cPop (by omega) (by omega),cPop (by omega) (by omega),
      sameEdge s (by omega) (by unfold rim; omega),sameEdge s (by omega) (by unfold rim; omega)]; exact z
  by_cases j : Jay a c x
  · obtain ⟨y,⟨i,g⟩,t,w⟩ := restoreJay s j p v.j
    unfold Jay at j
    refine .inr ⟨_,t,.inl ⟨b.after s (lowerFlag s (by omega) (by omega)),d.after s _,fun _ p' => v.zone _ p'.1.1,?_,?_,w,?_,?_⟩⟩
    · unfold N; rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]; exact n
    · rw [stayO s (by omega),stayO s (by omega)]; exact v.o
    · rw [sameEdge s (by omega) (by unfold rim; omega),sameEdge s (by omega) (by unfold rim; omega)]; exact h
    unfold Z; rw [cPop (by omega) (by omega),cPop (by omega) (by omega),
      sameEdge s (by omega) (by unfold rim; omega),sameEdge s (by omega) (by unfold rim; omega)]; exact z
  refine fixParity s ⟨b,d,fun _ p' => v.zone _ p'.1,?_,?_,?_,?_⟩
  · unfold N; rw [cPop (by omega) (by omega)]; exact n
  · rw [stayO s (by omega)]; exact v.o
  · rw [jayStay s (by omega) j]; exact v.j
  unfold Jay at j
  by_cases k' : x<a+2
  · have t := lessEdge s ⟨by omega,k'⟩ p
    have g : Z a c (cut a c Q x)=Z a c Q := cPop (by omega) (by omega)
    omega
  have t := sameEdge (P:=Q) (x:=x) s (by omega) (by unfold rim; omega)
  have g : Z a c (cut a c Q x)+1=Z a c Q := dPop (by omega) (by omega) (by omega) p
  omega

#print axioms common
end
end EdgePass

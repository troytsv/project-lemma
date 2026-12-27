import Separate
namespace Gap
open Interval
noncomputable section
variable {a c x y v w t j b : Nat} {P Q : Board}

theorem ld (s : Shape a c P) (p : P x) (l : a≤x) (h : x≤2*a-c) :
    L a c (cut a c P x) + 1 = L a c P := by
  have := s.pos
  apply popDrop l (by omega) p
  intro t b d
  exact and_congr_right fun _ => by unfold D; omega

theorem md (s : Shape a c P) (p : P x) (l : 2*a≤x) (h : x<3*a-c) :
    L a c (cut a c P x) = L a c P ∧ M a c (cut a c P x)+1=M a c P ∧
    N a c (cut a c P x) = N a c P := by
  have := s.pos
  refine ⟨popEq ?_,popDrop l h p ?_,popEq ?_⟩ <;> intro t b d <;>
    unfold cut D <;> first | exact and_iff_left (by omega) | exact and_congr_right (fun _ => by omega)

theorem nd (s : Shape a c P) (p : P x) (l : 3*a-c+1≤x) (h : x<3*a) :
    L a c (cut a c P x) = L a c P ∧ M a c (cut a c P x)=M a c P ∧
    N a c (cut a c P x)+1=N a c P ∧ first a (cut a c P x) = first a P ∧
    Z a c (cut a c P x)=Z a c P := by
  have := s.lt
  have := s.pos
  refine ⟨popEq ?_,popEq ?_,popDrop l h p ?_,?_,popEq ?_⟩
  · intro t b d; exact and_iff_left (by unfold D; omega)
  · intro t b d; exact and_iff_left (by unfold D; omega)
  · intro t b d; exact and_congr_right fun _ => by unfold D; omega
  · unfold first bit cut
    rw [and_iff_left (show ¬D a c x (3*a) by unfold D; omega)]
  · intro t b d; exact and_iff_left (by unfold D; omega)

theorem td (s : Shape a c P) (p : P x) (l : 3*a≤x) (h : x<4*a-c) :
    L a c (cut a c P x) = L a c P ∧ M a c (cut a c P x)=M a c P ∧
    N a c (cut a c P x)=N a c P ∧
    ((x=3*a ∧ first a (cut a c P x)=0 ∧ first a P=1 ∧ Z a c (cut a c P x)=Z a c P) ∨
     (3*a<x ∧ first a (cut a c P x)=first a P ∧ Z a c (cut a c P x)+1=Z a c P)) := by
  have := s.lt
  have := s.pos
  refine ⟨popEq ?_,popEq ?_,popEq ?_,?_⟩
  · intro t b d; exact and_iff_left (by unfold D; omega)
  · intro t b d; exact and_iff_left (by unfold D; omega)
  · intro t b d; exact and_iff_left (by unfold D; omega)
  by_cases e : x=3*a
  · subst x
    refine .inl ⟨rfl,bit0 (fun t => t.2 (.inl rfl)),bit1 p,popEq ?_⟩
    intro t b d; exact and_iff_left (by unfold D; omega)
  · refine .inr ⟨by omega,?_,popDrop (by omega) h p ?_⟩
    · unfold first bit cut
      rw [and_iff_left (show ¬D a c x (3*a) by unfold D; omega)]
    · intro t b d; exact and_congr_right fun _ => by unfold D; omega

theorem mpreserve (s : Shape a c P) (_l : a≤x) (h : x≤2*a-c)
    (k : ∀ y, 2*a≤y → y<3*a-c → P y → y<x+a) :
    M a c (cut a c P x)=M a c P := by
  have := s.pos
  apply popEq
  intro t u v; refine ⟨fun p => p.1,fun p => ⟨p,?_⟩⟩
  have := k t u v p
  unfold D; omega

theorem npreserve (s : Shape a c P) (l : a≤x) (_h : x≤2*a-c)
    (k : ∀ v, 3*a-c+1≤v → v<3*a → P v → x+2*a<v+c) :
    N a c (cut a c P x)=N a c P := by
  have := s.pos
  have := s.lt
  apply popEq
  intro t u v; refine ⟨fun p => p.1,fun p => ⟨p,?_⟩⟩
  have := k t u v p
  unfold D; omega

theorem oneFixed (s : Shape a c P) (l : a≤x) (h : x≤2*a-c) :
    M a c (cut a c P x)=M a c P ∨ N a c (cut a c P x)=N a c P := by
  by_cases e : ∃ y, 2*a≤y ∧ y<3*a-c ∧ P y ∧ x+a≤y
  · obtain ⟨y,u,v,p,d⟩ := e
    right; apply npreserve s l h
    intro b i j w; have := s.sep _ u v p _ i j w; omega
  · exact .inl (mpreserve s l h fun t u v w => Nat.lt_of_not_ge fun d => e ⟨t,u,v,w,d⟩)

theorem persist (s : Shape a c P) (l : a≤x) (u : x≤2*a-c)
    (m : M a c (cut a c P x) ≠ 0) (n : N a c (cut a c P x) ≠ 0) :
    ∀ y v, Least a c P y → Last a c P v →
      Least a c (cut a c P x) y ∧ Last a c (cut a c P x) v ∧ first a (cut a c P x)=first a P := by
  intro y v h k
  have := s.lt
  have := s.pos
  obtain ⟨t,f,g,pt,dt⟩ := popPoint m
  obtain ⟨b,d,e,pb,db⟩ := popPoint n
  have yy : y≤t := Nat.le_of_not_gt fun q => h.2.2.2 _ f q pt
  have vv : b≤v := Nat.le_of_not_gt fun q => k.2.2.2 _ q e pb
  have yl := h.1
  have vh := k.2.1
  have dl := s.upper d e pb
  unfold D at dt db
  refine ⟨h.survives (by unfold D; omega),k.survives (by unfold D; omega),?_⟩
  unfold first bit cut
  rw [and_iff_left (show ¬D a c x (3*a) by unfold D; omega)]

theorem separate (s : Shape a c P) (p : P x) (g : test a c P) :
    ¬test a c (cut a c P x) := by
  intro w
  rcases s.within _ p with ⟨l,h⟩|⟨l,h⟩|⟨l,h,_⟩|⟨l,h⟩
  · have d := ld s p l h
    have f := oneFixed s l h
    rcases g with e|o
    · unfold Even at e; unfold test Even Odd at w; omega
    rcases w with e|q
    · unfold Odd at o; unfold Even at e; omega
    obtain ⟨_,_,_,y,v,u,k,π⟩ := o
    obtain ⟨a1,a2,_,z,b,i,j,ρ⟩ := q
    obtain ⟨u',k',r⟩ := persist s l h (by omega) (by omega) _ _ u k
    have := u'.eq i
    have := k'.eq j
    omega
  · have d := md s p l h
    unfold test Even Odd at g w; omega
  · have d := nd s p l h
    unfold test Even Odd at g w; omega
  · obtain ⟨l1,m,n,f⟩ := td s p l h
    rcases g with e|o
    · unfold Even at e; unfold test Even Odd at w; omega
    rcases w with e|q
    · unfold Odd at o; unfold Even at e; omega
    obtain ⟨_,_,t,y,v,u,k,π⟩ := o
    obtain ⟨_,_,t',z,b,i,j,ρ⟩ := q
    have := s.lt
    have := u.2.1
    have := k.2.1
    have := (u.survives (x:=x) (by unfold D; omega)).eq i
    have := (k.survives (x:=x) (by unfold D; omega)).eq j
    omega

end
end Gap

import FanPassShift
namespace Rim.Fans
open Interval
noncomputable section
variable {a c i x y z u v : Nat} {P Q : Board}
theorem transPop (d l r : Nat) (e : ∀ j, l≤j → j<r → (P (d+j) ↔ Q j)) :
    pop P (d+l) (d+r)=pop Q l r := by
  induction r with
  | zero => rw [pop0 (P:=P) (by intros;omega),pop]
  | succ r ih =>
    rw [←Nat.add_assoc,pop,pop,ih (by intros;apply e <;> omega)]
    by_cases k : l≤r
    · rw [ite_eq_left k,ite_eq_left (by omega)]
      unfold bit;rw [e r k (by omega)]
    rw [ite_eq_right k,ite_eq_right (by omega)]

theorem Plain.lo (h : Plain a c i P) (b : x<2*a-c) :
    image a c P (a+x) ↔ P x := by
  constructor
  · rintro ⟨y,p,e⟩
    have := h.classify p
    have := h.bound
    rwa [show x=y by omega]
  exact fun p => ⟨_,p,by unfold enc;split <;> omega⟩

theorem Plain.hi (h : Plain a c i P) (s : Size a c) (b : 2*a-c≤x) :
    image a c P (a-1+x) ↔ P x := by
  have := s.width; have := h.bound
  constructor
  · rintro ⟨y,p,e⟩
    have := h.classify p
    rwa [show x=y by omega]
  intro p
  have := h.classify p
  exact ⟨_,p,by omega⟩

theorem Plain.pops (h : Plain a c i P) (s : Size a c) :
    Gap.L a (c+1) (image a c P)=ground a c P ∧
    Gap.M a (c+1) (image a c P)=low a i P ∧
    Gap.N a (c+1) (image a c P)=far a c i P ∧
    Gap.Z a (c+1) (image a c P)=0 ∧ Gap.first a (image a c P)=0 := by
  have := s.width; have := s.offset; have := h.bound
  have large (y) (e : 3*a≤y) : ¬ image a c P y := by
    rintro ⟨x,p,rfl⟩; have := h.classify p; omega
  refine ⟨?_,?_,?_,pop0 (fun _ l _ => large _ (by omega)),bit0 (large _ (by omega))⟩
  · unfold Gap.L ground
    rw [show 2*a-(c+1)+1=a+(a-c) by omega]
    exact transPop a 0 (a-c) (fun _ _ _ => h.lo (by omega))
  · unfold Gap.M low
    rw [popAdd (image a c P) (j:=a+(a+i)) (by omega) (by omega),
      pop0 (l:=a+(a+i)) (by rintro _ _ _ ⟨x,p,rfl⟩;have := h.classify p;omega),Nat.add_zero,
      show 2*a=a+a by omega]
    exact transPop a a (a+i) (fun _ _ _ => h.lo (by omega))
  unfold Gap.N far
  by_cases g : 2*a+1-c+i<2*a-1
  · rw [popAdd (image a c P) (j:=a-1+(2*a+1-c+i)) (by omega) (by omega),
      pop0 (r:=a-1+(2*a+1-c+i)) (by rintro _ _ _ ⟨x,p,rfl⟩;have := h.classify p;omega),
      Nat.zero_add,popAdd (image a c P) (j:=a-1+(2*a-1)) (by omega) (by omega),
      pop0 (l:=a-1+(2*a-1)) (by rintro _ _ _ ⟨x,p,rfl⟩;have := h.classify p;omega),Nat.add_zero]
    exact transPop (a-1) _ _ (fun _ _ _ => h.hi s (by omega))
  rw [pop0 (P:=P) (by intros;omega),
    pop0 (by rintro _ _ _ ⟨x,p,rfl⟩;have := h.classify p;omega)]

theorem bare (s : Size a c) (g : Legal a c P) (n : ¬P (a-1)) (b : i<a-c)
    (r : split a c i P) : Lose a c P ↔ disjoint a c i P := by
  have h : Plain a c i P := ⟨g,n,b,r⟩
  obtain ⟨e,f,k,w,d⟩ := h.pops s
  rw [h.transport,Gap.result (h.shape s)]
  unfold Gap.test Gap.Even Gap.Odd disjoint
  rw [e,f,k,w,d]
  have := s.width; have := s.offset; have := s.odd; have := s.even
  refine or_congr (by simp) ?_
  constructor
  · rintro ⟨m,j,_,_,_,⟨_,_,⟨x,p,rfl⟩,l⟩,⟨_,_,⟨y,q,rfl⟩,v⟩,t⟩
    have := h.classify p; have := h.classify q
    refine ⟨m,j,x-a,y-(2*a+1-c),⟨by omega,?_,?_⟩,⟨by omega,by omega,?_,?_⟩,by omega⟩
    · rwa [show a+(x-a)=x by omega]
    · exact fun z _ a0 => l (a+(a+z)) (by omega) (by omega) ((h.lo (by omega)).mpr a0)
    · rwa [show 2*a+1-c+(y-(2*a+1-c))=y by omega]
    · exact fun z _ _ a0 => v (a-1+(2*a+1-c+z)) (by omega) (by omega) ((h.hi s (by omega)).mpr a0)
  rintro ⟨m,j,u,v,⟨_,pu,l⟩,⟨_,_,pv,t⟩,o⟩
  refine ⟨m,j,rfl,a+(a+u),a-1+(2*a+1-c+v),
    ⟨by omega,by omega,(h.lo (by omega)).mpr pu,?_⟩,
    ⟨by omega,by omega,(h.hi s (by omega)).mpr pv,?_⟩,by omega⟩
  · rintro _ _ _ ⟨x,p,rfl⟩
    have := h.classify p
    apply l (x-a) (by omega)
    rwa [show a+(x-a)=x by omega]
  rintro _ _ _ ⟨x,p,rfl⟩
  have := h.classify p
  apply t (x-(2*a+1-c)) (by omega) (by omega)
  rwa [show 2*a+1-c+(x-(2*a+1-c))=x by omega]

#print axioms bare
end
end Rim.Fans

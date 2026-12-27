import NearLineMiddleAnchorPlain
namespace NearPass.Anchor
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Plain.remove (s : Size a c) (h : Plain a c x r P) (p : P i) (q : P j)
    (u : a≤i) (d : i<j) (v : j<2*a)
    (w : (i<a+x ∧ i%2=a%2 ∧ j=i+1) ∨ a+x<i) :
    Plain a c x (min r (i-a)) (duo a c P i j) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := h.evenB; have := h.top; have := h.le; have := h.evenR; have := h.evenX
  have n : above a (duo a c P i j)+2=above a P :=
    duoCount p q (by omega) u (by omega) (by omega) v (by omega) c
  refine ⟨duoFrame h.toFrame u (by omega),h.low,h.top,h.evenX,by omega,by omega,
    by omega, fun g => h.gap g.1.1,?_,?_⟩
  · rcases w with ⟨_,_,rfl⟩|b
    · exact h.aligned.drop (i:=i) (by omega)
        (fun z l t => duoBefore (by omega) (by omega)) (by omega)
    exact h.aligned.byEq (by omega) (fun z l t => duoSame
      (by omega) (by omega) (by omega) (by omega))
  intro z l
  rw [duoEq,h.row z l]
  unfold D; omega

theorem Separate.remove (s : Size a c) (h : Separate a c x r P)
    (v : x≤b) (w : b≤x+1) (e : H a c P b%2=0) (p : P i) (q : P j) (d : i<j)
    (mode : (a≤i ∧ i<a+x ∧ i%2=a%2 ∧ j=i+1) ∨
      Adjacent P (a+(x+1)) (a+k a c+b) i j ∨ Adjacent P (a+k a c+b) (2*a) i j) :
    Separate a c x (min r (i-a)) (duo a c P i j) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := h.top; have := h.evenX
  have sub : a≤i ∧ j<2*a ∧ ((i<a+x ∧ i%2=a%2 ∧ j=i+1) ∨ a+x<i) ∧
      (j<a+k a c+b ∨ a+k a c+b≤i) := by
    rcases mode with j|⟨_,_,_,_⟩|⟨_,_,_,_⟩ <;> omega
  obtain ⟨l,t,m,jb⟩ := sub
  refine ⟨h.toPlain.remove s p q l d t m,fun y => h.last y.1.1,⟨b,v,w,?_⟩,?_⟩
  · rcases jb with u|u
    · unfold H
      exact (popEq (Q:=P) (l:=a+k a c+b) (r:=2*a) (P:=duo a c P i j)
        (fun z r f => duoSame (by omega) (by omega) (by omega) (by omega))).symm ▸
        (show pop P (a+k a c+b) (2*a)%2=0 from e)
    have n : H a c (duo a c P i j) b+2=H a c P b :=
      duoCount p q (by omega) u (by omega) (by omega) t (by omega) c
    omega
  intro z r f o
  have oh : U a P z%2=1 := by
    rcases mode with ⟨_,_,_,_⟩|g|⟨_,_,_,_⟩
    · have n : U a (duo a c P i j) z+2=U a P z :=
        duoCount p q (by omega) l (by omega) (by omega) (by omega) (by omega) c
      omega
    · have n := h.toPlain.atNext
      have nn := (h.toPlain.remove s p q l d t m).atNext
      unfold U at *
      rw [Gap.add _ (j:=a+(x+1)) (by omega) (by omega)] at o ⊢
      have := g.left (a:=a) (c:=c) (t:=a+z) (by omega) (by omega) (by omega) (by omega)
      omega
    unfold U at o
    rw [popEq (Q:=P) (fun y l v => duoSame (by omega) (by omega) (by omega) (by omega))] at o
    exact o
  have ok := h.safe _ r f oh
  rcases jb with u|u
  · unfold H
    rw [popEq (Q:=P) (fun y l v => duoSame (by omega) (by omega) (by omega) (by omega))]
    exact ok
  rcases mode with w|⟨_,_,_,_⟩|g
  · omega
  · omega
  by_cases o' : H a c (duo a c P i j) z%2=1
  · have n : H a c P z%2=1 := g.right (c:=c) (by omega) (by omega) (by omega) e o'
    omega
  omega

theorem separated (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (f : Separate a c x r P) : Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  apply solve (fun Q => ∃ t, Separate a c x t Q) _ ⟨_,f⟩
  rintro Q ⟨y,h⟩
  have := h.top; have := h.evenX
  refine ⟨fun z p => by have := h.toPlain.max s z p; omega,h.free s ll hl,?_⟩
  intro z l p
  by_cases u : 2*a≤z
  · exact .inl (h.toPlain.meet s hh u p)
  obtain ⟨b,v,w,e⟩ := h.edge
  have ex : ∃ i j, Q i ∧ Q j ∧ i<j ∧ (z=i ∨ z=j) ∧
    ((a≤i ∧ i<a+x ∧ i%2=a%2 ∧ j=i+1) ∨
      Adjacent Q (a+(x+1)) (a+k a c+b) i j ∨ Adjacent Q (a+k a c+b) (2*a) i j) := by
    by_cases d : z<a+x
    · obtain ⟨i,g,t,n,p,q,r⟩ := h.aligned.mate p l d (by omega)
      exact ⟨_,_,p,q,by omega,r,.inl ⟨g,by omega,n,rfl⟩⟩
    by_cases j : z<a+k a c+b
    · have n := h.toPlain.atNext; have o := h.evenB
      unfold U at n; unfold H at e; unfold above at o
      rw [Gap.add _ (j:=a+(x+1)) (by omega) (by omega),
        Gap.add _ (l:=a+(x+1)) (j:=a+k a c+b) (by omega) (by omega)] at o
      have ne : z≠a+x := fun t => h.gap (t ▸ p)
      obtain ⟨i,j,g,r⟩ := arrange p (show a+(x+1)≤z by omega) j (by omega)
      exact ⟨_,_,g.2.2.2.1,g.2.2.2.2.1,g.2.1,r,.inr (.inl g)⟩
    obtain ⟨i,j,g,r⟩ := arrange p (by omega) (by omega) e
    exact ⟨_,_,g.2.2.2.1,g.2.2.2.2.1,g.2.1,r,.inr (.inr g)⟩
  obtain ⟨i,j,t,q,d,r,m⟩ := ex
  have bounds : a≤i ∧ j<2*a := by
    rcases m with w|⟨_,_,_,_⟩|⟨_,_,_,_⟩ <;> omega
  exact again t q (by omega) (by omega) (by omega) r ⟨_,h.remove s v w e t q d m⟩

#print axioms separated

end
end NearPass.Anchor

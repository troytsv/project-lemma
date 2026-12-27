import NearLineMiddleAnchorLast
namespace NearPass.Anchor
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Core.next (s : Size a c) (h : Core a c x r t P)
    (p : P i) (q : P j) (l : a≤i) (d : i<j) (u : j<2*a-1)
    (w : (a+2≤i ∧ i<a+x ∧ i%2=a%2 ∧ j=i+1) ∨
     (a+x<i ∧ j<a+t) ∨ (a+t≤i ∧ 2≤H a c (duo a c P i j) x)) :
    Core a c x (min r (i-a)) t (duo a c P i j) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := h.low; have := h.pos; have := h.top; have := h.evenX; have := h.strict; have := h.high
  have li : i<a+k a c+t := Nat.lt_of_not_ge (fun m => popVoid (h.bound s) m (by omega) p)
  have lj : j<a+k a c+t := Nat.lt_of_not_ge (fun m => popVoid (h.bound s) m u q)
  refine ⟨h.toPlain.remove s p q l d (by omega) (by rcases w with w|w|w <;> omega),
    by omega,h.strict,h.high,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr h.last,?_,?_,?_⟩
  · have := h.first
    rcases w with g|g|g
    · have n : U a (duo a c P i j) t+2=U a P t :=
        duoCount p q (by omega) l (by omega) (by omega) (by omega) (by omega) c
      omega
    · have n : U a (duo a c P i j) t+2=U a P t :=
        duoCount p q (by omega) l (by omega) (by omega) (by omega) (by omega) c
      omega
    unfold U
    rw [popEq (Q:=P) (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega))]
    exact h.first
  · unfold H
    rw [popEq (Q:=P) (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega))]
    exact h.final
  by_cases e : a+t≤i
  · rcases w with g|g|g
    · omega
    · omega
    exact g.2
  have hj : j<a+t := by rcases w with w|w|w <;> omega
  unfold H
  rw [popEq (Q:=P) (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega))]
  exact h.guard

theorem anchor (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (f : Core a c x r t P) : Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  apply solve (fun Q => ∃ y, Core a c x y t Q) _ ⟨_,f⟩
  rintro Q ⟨y,h⟩
  have := h.pos; have := h.top; have := h.le; have := h.evenX; have := h.strict; have := h.high
  refine ⟨fun z p => by have := h.toPlain.max s z p; omega,h.free s ll hl,?_⟩
  intro z l p
  by_cases u : 2*a≤z
  · exact .inl (h.toPlain.meet s hh u p)
  by_cases last : z=2*a-1
  · subst z; exact .inl (h.endMove s ll hl hh)
  by_cases start : z=a
  · subst z; exact .inl (h.startMove s ll hl)
  by_cases b : z<a+x
  · by_cases b1 : z=a+1
    · subst z; exact .inl (h.hit s ll (i:=1) (by omega) (by omega) rfl)
    obtain ⟨i,g,v,n,p,q,r⟩ := h.aligned.mate p l b (by omega)
    exact again p q (by omega) (by omega) (by omega) r
      ⟨_,h.next s p q g (by omega) (by omega) (.inl ⟨by omega,by omega,n,rfl⟩)⟩
  by_cases b' : z<a+t
  · have ne : z≠a+x := fun e => h.gap (e ▸ p)
    have v := h.toPlain.atNext; have w := h.first; unfold U at v w
    rw [Gap.add _ (j:=a+(x+1)) (by omega) (by omega)] at w
    obtain ⟨i,j,⟨d,f,g,p,q,_⟩,r⟩ := arrange p (show a+(x+1)≤z by omega) b' (by omega)
    exact again p q (by omega) (by omega) (by omega) r
      ⟨_,h.next s p q (by omega) f (by omega) (.inr (.inl ⟨by omega,g⟩))⟩
  by_cases ex : ∃ i, a+k a c+x≤i ∧ i<2*a-1 ∧ Q i ∧ i≠z
  · obtain ⟨i,g,v,q,n,d⟩ := h.highMove s p (by omega) (by omega) ex
    by_cases i' : z<i
    · exact again p q (by omega) (by omega) (by omega) (.inl rfl)
        ⟨_,h.next s p q l i' v (.inr (.inr ⟨by omega,d⟩))⟩
    rw [swapped] at d
    exact again q p (by omega) (by omega) (by omega) (.inr rfl)
      ⟨_,h.next s q p (by omega) (by omega) (by omega) (.inr (.inr ⟨g,d⟩))⟩
  exact .inl (Hall.done (survives h.last (by omega) (by omega))
    (separated s ll hl hh (h.noGuard s p (by omega) (by omega)
      (fun i b u q => Classical.byContradiction (fun j => ex ⟨i,b,u,q,j⟩)))))

#print axioms anchor

end
end NearPass.Anchor

import NearLineMiddleAnchorReserveEven
namespace NearPass.Anchor.Reserve
open Interval NearRim Band Hall Switch
noncomputable section
variable {a c x y i j l r z p h b t w u v m e q d : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem stepP (p : P (a+i)) : U a P (i+1)=U a P i+1 := by
  unfold U; rw [← Nat.add_assoc,pop,ite_eq_left (show a≤a+i by omega),bit1 p]

theorem stepN (p : ¬P (a+i)) : U a P (i+1)=U a P i := by
  unfold U; rw [← Nat.add_assoc,pop,ite_eq_left (show a≤a+i by omega),bit0 p,Nat.add_zero]

theorem Panel.mate (s : Size a c) (f : Panel a c r P) (o : r%2=1)
    (d : i<r) (e : i%2=0) : EvenMate a c i P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.top
  let W := NearPass.U a P
  let S : Board := fun j => i≤j ∧ j<c-2 ∧ P (a+j) ∧ j%2=1
  let V : Board := fun j => j%2=0 ∧ P (a+j) ∧ W j%2=0
  have line : ∀ j,S j → W j%2=1 → j<c-3 → V (j+1) := by
    rintro j ⟨_,_,p,z⟩ n b
    have w : W (j+1)=W j+1 := stepP p
    refine ⟨by omega,?_,by omega⟩
    apply Classical.byContradiction;intro q
    have h : W (j+1)%2=r%2 := f.balance _ (by omega) (.inr q)
    omega
  have choose : ∀ j, ∃ w, S j → i≤w ∧ w<j ∧ w%2=0 ∧ P (a+w) ∧
      ((W j%2=0 ∧ w=j-1 ∧ W w%2=1) ∨ (W j%2=1 ∧ V w ∧ ∀ z,w<z → z<j → ¬V z)) := by
    intro j
    by_cases u : S j
    · obtain ⟨g,b,p,z⟩:=u
      by_cases h : W j%2=0
      · have q : P (a+(j-1)) := by
          apply Classical.byContradiction;intro n
          have t : W (j-1+1)=W (j-1) := stepN n
          have m : W (j-1)%2=r%2 := f.balance _ (by omega) (.inr n)
          rw [show j-1+1=j by omega] at t;omega
        have w : W (j-1+1)=W (j-1)+1 := stepP q
        rw [show j-1+1=j by omega] at w
        exact ⟨j-1,fun _=>⟨by omega,by omega,by omega,q,.inl ⟨h,rfl,by omega⟩⟩⟩
      have vi : V i := ⟨e,f.prefixB _ d,by unfold W;rw [f.front (by omega)];exact e⟩
      obtain ⟨w,l,v,m,t⟩:=Gap.popmax (show pop V i j≠0 from fun z=>popVoid z (by omega) (by omega) vi)
      exact ⟨w,fun _=>⟨l,v,m.1,m.2.1,.inr ⟨by omega,m,t⟩⟩⟩
    exact ⟨0,fun p=>False.elim (u p)⟩
  let m := fun j=>Classical.choose (choose j)
  have inj : ∀ j k,S j → S k → j<k → m j≠m k := by
    intro j k u v b eq
    have z : S j :=u
    obtain ⟨_,l,_,_,q⟩:= Classical.choose_spec (choose j) u
    obtain ⟨_,_,_,_,p⟩:= Classical.choose_spec (choose k) v
    change Classical.choose (choose j)=Classical.choose (choose k) at eq
    rcases q with ⟨_,b,n⟩|⟨q,⟨_,_,n⟩,_⟩ <;>
      rcases p with ⟨_,d,h⟩|⟨_,⟨_,_,h⟩,m⟩ <;> try rw [eq] at n <;> try omega
    obtain ⟨_,_,_,_⟩:=u
    obtain ⟨_,_,_,_⟩:=v
    exact m _ (by omega) (by omega) (line j z q (by omega))
  refine ⟨m,?_⟩
  intro j g b p o
  have z : S j:=⟨g,b,p,o⟩
  obtain ⟨b,l,t,q,_⟩:= Classical.choose_spec (choose j) z
  refine ⟨b,l,t,q,?_⟩
  intro k w v q t n
  have u : S k:=⟨w,v,q,t⟩
  rcases Nat.lt_trichotomy j k with a|a|a
  · exact False.elim (inj j k z u a n)
  · exact a
  exact False.elim (inj k j u z a n.symm)

end
end NearPass.Anchor.Reserve

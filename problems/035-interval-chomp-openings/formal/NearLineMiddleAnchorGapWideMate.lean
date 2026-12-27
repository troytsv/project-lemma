import NearLineMiddleAnchorGapThird
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem matchRight (s : Size a c) (start : r≤b) (upper : b≤y-2) (_u : y≤c-4)
    (e : y%2=0) (o : b%2=0) (pivot : P (a+b)) (gap : ¬P (a+(b+1)))
    (left : ∀ j,r≤j → j<y → j%2=1 → P (a+j) → P (a+(j-1)))
    (right : pairs P (a+(y+1)) (a+(c-3)))
    (g : r%2=0) : EvenMate a c r P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  let U : Board := fun j=>r≤j ∧ j<c-2 ∧ P (a+j) ∧ j%2=1
  let V : Board := fun j=>j=b ∨ y<j ∧ j%2=0 ∧ P (a+j)
  have line : ∀ j,U j → y<j → j<c-3 → V (j+1) := by
    rintro j ⟨_,_,p,o⟩ l v
    exact .inr ⟨by omega,by omega,by rw [← Nat.add_assoc];exact (right _ (by omega) (by omega) (by omega)).mp p⟩
  have choose : ∀ j, ∃ w, U j → r≤w ∧ w<j ∧ w%2=0 ∧ P (a+w) ∧
      ((j<y ∧ w=j-1 ∧ w≠b) ∨ (y<j ∧ V w ∧ ∀ z,w<z → z<j → ¬V z)) := by
    intro j
    by_cases u : U j
    · obtain ⟨d,t,p,o⟩:=u
      by_cases q : j<y
      · have n : j≠b+1 := fun t=>gap (t ▸ p)
        exact ⟨j-1,fun _=>⟨by omega,by omega,by omega,left j d q o p,.inl ⟨q,rfl,by omega⟩⟩⟩
      obtain ⟨w,l,v,m,t⟩:=Gap.popmax (show pop V b j≠0 from
        fun z=>popVoid z (by omega) (by omega) (show V b from .inl rfl))
      have mp : w%2=0 ∧ P (a+w) := by
        rcases m with rfl|m
        · exact ⟨by omega,pivot⟩
        exact m.2
      exact ⟨w,fun _=>⟨by omega,v,mp.1,mp.2,.inr ⟨by omega,m,t⟩⟩⟩
    exact ⟨0,fun p=>False.elim (u p)⟩
  let m := fun j=>Classical.choose (choose j)
  have inj : ∀ j k,U j → U k → j<k → m j≠m k := by
    intro j k u v b eq
    have z : U j:=u
    obtain ⟨_,l,_,_,q⟩:= Classical.choose_spec (choose j) u
    obtain ⟨_,_,_,_,p⟩:= Classical.choose_spec (choose k) v
    change Classical.choose (choose j)=Classical.choose (choose k) at eq
    rcases q with ⟨_,_,_⟩|⟨q,m',_⟩ <;>
      rcases p with ⟨_,_,_⟩|⟨_,m'',w⟩ <;> unfold V at * <;> try omega
    obtain ⟨_,_,_,_⟩:=u
    obtain ⟨_,_,_,_⟩:=v
    exact w _ (by omega) (by omega) (line j z q (by omega))
  refine ⟨m,?_⟩
  intro j g b p o
  have z : U j:=⟨g,b,p,o⟩
  obtain ⟨b,l,t,q,_⟩:= Classical.choose_spec (choose j) z
  refine ⟨b,l,t,q,?_⟩
  intro k w v q t n
  have u : U k:=⟨w,v,q,t⟩
  rcases Nat.lt_trichotomy j k with a|a|a
  · exact False.elim (inj j k z u a n)
  · exact a
  exact False.elim (inj k j u z a n.symm)

theorem pairStart (s : Size a c) (d : 2≤i) (_u : i≤c-2)
    (e : i%2=0) (p : P (a+i)) (w : pairs P (a+2) (a+i)) (l : ¬P a) (m : ¬P (a+1)) :
    ∃ b,MinB a P b ∧ b%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  obtain ⟨z,g,b,q,t⟩:=popMin (show pop P (a+2) (a+i+1)≠0 from
    fun h=>popVoid h (by omega) (by omega) p)
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show a≤z by omega)
  refine ⟨j,⟨q,?_⟩,?_⟩
  · intro k b p
    have n : k≠0 := fun t=>l (by subst k;exact p)
    have n' : k≠1 := fun t=>m (t ▸ p)
    exact t _ (by omega) (by omega) p
  by_cases o : j%2=0
  · exact o
  have v := w (a+j-1) (by omega) (by omega) (by omega)
  rw [show a+j-1+1=a+j by omega] at v
  exact False.elim (t _ (by omega) (by omega) (v.mpr q))
end
end NearPass.Anchor.Gap

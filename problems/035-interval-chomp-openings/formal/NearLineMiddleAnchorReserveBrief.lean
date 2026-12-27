import NearLineMiddleAnchorReserveBriefTip
namespace NearPass.Anchor.Reserve
open Interval NearRim Band Hall Switch
noncomputable section
variable {a c x y i j l r z p h b t w u v m e q d : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Brief.loss (s : Size a c) (h : Brief a c P) : Loss a c off P := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  apply Anchor.solve (Brief a c) _ h
  intro Q u
  refine ⟨fun z p=>by have :=u.bound _ p;omega,u.free s,?_⟩
  intro z d p
  obtain ⟨w,t,⟨m,k⟩,q,n⟩:=u.tail
  have answer:=u.swap s t q ⟨_,k⟩ n
  by_cases e:3*a≤z
  · by_cases g:z=3*a+w
    · subst z;exact .inl (done answer.2.1 answer.2.2)
    have l : z<3*a+w := by apply Classical.byContradiction;intro h;exact n _ (by omega) p
    obtain ⟨i,b,v,r,o,y,j⟩:=k.partner e l p
    let R := duo a c Q i (i+1)
    apply Anchor.again r o (by omega) (by omega) (by omega) y
    refine ⟨duoFrame u.toFrame (by omega) (by omega),?_,?_,fun _ p=>u.bound _ p.1.1,
      w,t,⟨_,j R (fun _ _ _=>duoBefore (by omega) (by omega))⟩,
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr q,fun _ l p=>n _ l p.1.1⟩
    · intro i g h;rw [duoSame (by omega) (by omega) (by omega) (by omega)];exact u.row i g h
    intro i g h;rw [duoSame (by omega) (by omega) (by omega) (by omega)];exact u.left i g h
  by_cases g:2*a≤z
  · exact .inl (u.pairC s g (by omega) p)
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le d
  apply Or.inl
  by_cases t:i<c-2
  · exact u.low s t p
  by_cases w:i=c-2
  · subst i;have b:=answer.1;exact done b.1 b.2
  have :=(u.row _ (by omega) (by omega)).mp p
  by_cases b:i<NearPass.k a c
  · exact u.middle s (by omega) b
  by_cases v:i≤a-3
  · exact u.high s (by omega) v p
  by_cases y:i=a-2
  · exact u.pen s y
  rw [show a+i=2*a-1 by omega]
  have y:=(u.shell s (i:=0) (by omega) rfl).2
  exact done y.1 y.2


theorem briefLaw (s : Size a c) : BriefLaw a c := fun {_} f=>f.loss s

#print axioms briefLaw
end
end NearPass.Anchor.Reserve

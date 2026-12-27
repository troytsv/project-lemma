import NearLineMiddleFringeFlexOdd
import NearLineMiddleFringeReserveMax
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open Anchor.Reserve Switch
namespace Flex

theorem Arc.balance (s:Size a c) (f:Arc a c r u P) (i) (v:i≤c-3)
    (g:i=c-3 ∨ ¬P (a+i)) : U a P i%2=r%2:=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=f.pos;have :=f.top
  unfold U;rw [popEq (Q:=trimF a c P) (fun _ _ _=>(trimLo (by omega)).symm)]
  exact f.stage.balance _ v (g.imp id (fun h p=>h p.1))

theorem Arc.right (s:Size a c) (f:Arc a c r u P) (v:y<c-3) (g:¬P (a+y)) :
    Run P (a+(y+1)) (a+(c-3)):=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=f.pos;have :=f.top
  let A:Board:=fun j=>Run P (a+(y+1)) (a+j) ∧ U a P j%2=r%2
  have h:A (y+1):=by
    refine ⟨⟨0,.empty⟩,?_⟩
    unfold U;rw [←Nat.add_assoc,pop,ite_eq_left (show a≤a+y by omega),bit0 g,Nat.add_zero]
    exact f.balance s y (by omega) (.inr g)
  have ne:pop A (y+1) (c-2)≠0:=fun n=>popVoid n (by omega) (by omega) h
  obtain ⟨j,l,d,⟨v,t⟩,m⟩:=Gap.popmax ne
  by_cases e:j=c-3
  · subst j;exact v
  have q:P (a+j):=by
    apply Classical.byContradiction;intro q
    apply m (j+1) (by omega) (by omega)
    refine ⟨by rw [←Nat.add_assoc];exact runSkip v q,?_⟩
    unfold U;rw [←Nat.add_assoc,pop,ite_eq_left (show a≤a+j by omega),bit0 q,Nat.add_zero];exact t
  have x:U a P (j+1)=U a P j+1:=by
    unfold U;rw [←Nat.add_assoc,pop,ite_eq_left (show a≤a+j by omega),bit1 q]
  have l:j+1<c-3 ∧ P (a+(j+1)):=by
    apply Classical.byContradiction;intro n
    have w:=f.balance s (j+1) (by omega) (by
      by_cases e:j+1=c-3
      · exact .inl e
      exact .inr (fun p=>n ⟨by omega,p⟩))
    omega
  exfalso;apply m (j+2) (by omega) (by omega)
  refine ⟨by rw [←Nat.add_assoc];exact runTake v q (by change P (a+j+1);rw [Nat.add_assoc];exact l.2),?_⟩
  have : U a P (j+2)=U a P (j+1)+1:=by
    change U a P (j+1+1)=_
    unfold U;rw [←Nat.add_assoc a (j+1),pop,ite_eq_left (show a≤a+(j+1) by omega),bit1 l.2]
  omega

theorem Arc.second (s:Size a c) (f:Arc a c r u P)
    (n:Next a r P w) (l:w≤c-3) (o:r%2=1) (e:w%2=0) :
    ∃ y,w+2≤y ∧ y<c-3 ∧ y%2=0 ∧ ¬P (a+y) ∧ ∀ j,w≤j → j<y → P (a+j):=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=f.pos;have :=f.top
  obtain ⟨g,b,h⟩:=n
  let A:Board:=fun y=>y=c-3 ∨ ¬P (a+y)
  have ne:pop A w (c-2)≠0:=fun t=>popVoid t (by omega) (by omega) (show A (c-3) from .inl rfl)
  obtain ⟨y,j,d,q,m⟩:=popMin ne
  have v:∀ i,w≤i → i<y → P (a+i):=by
    intro i l v;apply Classical.byContradiction;intro u;exact m _ l v (.inr u)
  have k:=f.balance s y (by omega) q
  have p:=f.headCount (Nat.le_refl _)
  unfold U at k p
  rw [Gap.add _ (j:=a+w) (by omega) (by omega),Gap.add _ (j:=a+r) (by omega) (by omega),
    pop0 (l:=a+r) (by intro z b d;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show a≤z by omega)
                      exact h _ (by omega) (by omega)),
    popfull (l:=a+w) (by intro z b d;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show a≤z by omega)
                         exact v _ (by omega) (by omega))] at k
  have yy:y≠w:=by rintro rfl;rcases q with n|n;omega;exact n b
  exact ⟨y,by omega,by omega,by omega,Or.resolve_left q (by omega),v⟩

end Flex
end
end NearPass.Index

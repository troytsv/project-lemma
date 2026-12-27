import NearLineMiddleFringeIsleOpen
import NearLineMiddlePassFlexBad
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open Fold Switch

theorem twinBad (s:Size a c) (l:1≤w) (v:w%2=1) (d:w≤t) (g:w≤y)
    (h:t<c-2) (k:y<c-2) (b:y≠t)
    (r:∀ z,3*a+w≤z → z<3*a+(c-2) → (P z ↔ z≠3*a+t ∧ z≠3*a+y))
    (m:Special c (min y t) (max y t)) : Bad a c P:=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd
  unfold Special Inner at m
  let i:=min y t
  let j:=max y t
  have i':i=min y t:=rfl;have j':j=max y t:=rfl
  let q:=if i%2=1 then i else i-1
  have qq:w≤q ∧ q≤i ∧ q%2=1 ∧ q+3≤j+1:=by unfold q;split <;>omega
  refine ⟨q,j+1,by omega,by omega,by omega,by omega,by omega,?_,?_⟩
  · have :=shortTwo (P:=P) (i:=3*a+q) (j:=3*a+(c-2)) (l:=3*a+i) (r:=3*a+j) (by omega) (by omega) (by omega)
      (by intro z l d;rw [r _ (by omega) d];omega)
    omega
  by_cases k:i%2=1
  · have eq:q=i:=ite_eq_left k
    left;intro z l d;rw [r _ (by omega) (by omega)];omega
  have eq:q=i-1:=ite_eq_right k
  exact .inr ⟨by omega,fun z l d=>by rw [r _ (by omega) (by omega)];omega⟩

theorem sixTwin (s:Size a c) (f:IsleSix a c i P)
    (l:1≤w) (v:w%2=1) (d:w≤t) (g:w≤y)
    (h:Inner c t) (k:y<c-2) (b:y≠t)
    (limit:c-7≤t → w≤t-2)
    (gap:¬P (3*a)) (pairs':pairs P (3*a+1) (3*a+w))
    (r:∀ z,3*a+w≤z → z<3*a+(c-2) → (P z ↔ z≠3*a+t ∧ z≠3*a+y))
    (m:¬Special c (min y t) (max y t)) :
    H6 a c i (y-1) t P ∨ Top3 a c P ∨ Top2 a c P ∨ Top1 a c P:=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd
  have o:=h.1;have j:=h.2
  unfold Special Inner at m
  by_cases a':y<t
  · left
    refine ⟨f,gap,by omega,by omega,by omega,h,?_,?_⟩
    · intro z l d e
      by_cases l':z<3*a+w
      · exact pairs' _ l l' e
      rw [r _ (by omega) (by omega),r _ (by omega) (by omega)];omega
    intro z l d;rw [r _ (by omega) d];omega
  right
  apply sixOpen s (by omega) h (by omega) k (by omega) gap
  · intro z l d e
    by_cases l':z<3*a+w
    · exact pairs' _ l l' e
    rw [r _ (by omega) (by omega),r _ (by omega) (by omega)];omega
  · intro l z b d;have :=limit l;rw [r _ (by omega) (by omega)];omega
  intro z l v;exact r _ (by omega) v

theorem minusOpen (s:Size a c) (os:OpenSix a c)
    (l:k a c+3≤i) (v:i<a-4) (o:¬Inner c t) : LowDLaw a c i 14 t false:=by
  intro P f x _ _ p
  have u:IsleSix a c i P:=⟨⟨f.toCore,l,f.stamp.not .p rfl,f.limit⟩,v,f.stamp.not .z rfl,
    f.stamp.has .y rfl,f.stamp.has .x rfl⟩
  have :=f.pos
  apply (recursion.mp (os u (fourteenOpen s f.pos f.edge o _))).2 ⟨_,p⟩
  intro z l v
  by_cases j:z=3*a
  · subst z;exact iff_of_true (f.stamp.has .o rfl) (by omega)
  exact f.gap _ (by omega) v

#print axioms minusOpen

end
end NearPass.Index

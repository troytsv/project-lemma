import NearLineMiddleFringeIsleEarly
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open Fold Switch

theorem sixOpen (s:Size a c) (l:1≤t) (i:Inner c t)
    (h:t<y) (w:y<c-2) (e:y%2=0 ∨ y=c-3) (b:¬P (3*a))
    (d:pairs P (3*a+1) (3*a+t))
    (q:c-7≤t → ∀ z,3*a+(t-2)≤z → z<3*a+t → P z)
    (r:∀ z,3*a+t≤z → z<3*a+(c-2) → (P z ↔ z≠3*a+t ∧ z≠3*a+y)) :
    Top3 a c P ∨ Top2 a c P ∨ Top1 a c P:=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;obtain ⟨o,v⟩:=i
  have m:Trace P (3*a) (3*a+t) 1:=shiftOnly (by omega) (by omega) b d
  have n:Trace P (3*a) (3*a+t+1) 2:=(m.skip
    (show ¬P (3*a+t) by rw [r _ (by omega) (by omega)];omega)).weaken (by omega)
  have aligned:∀ j,t+1≤j → j≤y → j%2=0 → Trace P (3*a) (3*a+j) 2:=by
    intro j g v e
    apply n.extend (by omega) (by omega) (by omega) _ (by omega)
    intro z l g o
    rw [r _ (by omega) (by omega),r _ (by omega) (by omega)];omega
  by_cases g:y≤c-6
  · have h:Trace P (3*a) (3*a+y+1) 3:=((aligned _ (by omega) (by omega) (by omega)).skip
      (show ¬P (3*a+y) by rw [r _ (by omega) (by omega)];omega)).weaken (by omega)
    left
    refine ⟨h.extend (by omega) (by omega) (by omega) ?_ (by omega),?_⟩
    · intro z j d k;rw [r _ (by omega) (by omega),r _ (by omega) (by omega)];omega
    intro z l d;rw [r _ (by omega) d];omega
  by_cases g:t<c-7
  · right;left
    exact ⟨aligned _ (by omega) (by omega) (by omega),if y=c-3 then c-4 else c-3,
      by split <;>omega,by split <;>omega,c-4,.inr ⟨rfl,by split <;>omega⟩,
      fun z l d=>by rw [r _ (by omega) d];split <;>omega⟩
  have j:=q (by omega)
  right;right
  refine ⟨t-2,if y=c-3 then c-4 else c-3,by omega,by split <;>omega,by split <;>omega,
    shiftOnly (by omega) (by omega) b (d.sub (Nat.le_refl _) (by omega) rfl),
    if t=c-7 then c-4 else t,by split <;>omega,?_⟩
  intro z v h
  by_cases a':z<3*a+t
  · exact iff_of_true (j _ v a') (.inl (by omega))
  rw [r _ (by omega) h];split <;> split <;>omega

theorem fourteenOpen (s:Size a c) (l:1≤t) (d:t<c-2) (n:¬Inner c t)
    (r:∀ z,3*a≤z → z<3*a+(c-2) → (P z ↔ z≠3*a+t)) :
    Top3 a c P ∨ Top2 a c P ∨ Top1 a c P:=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;unfold Inner at n
  have aligned:∀ j,j≤t → j%2=0 → Trace P (3*a) (3*a+j) 2:=by
    intro j v e
    apply (Trace.empty (l:=3*a)).extend (by omega) (by omega) (by omega) _ (by omega)
    intro z l g o
    rw [r _ l (by omega),r _ (by omega) (by omega)];omega
  by_cases g:t≤c-6
  · have h:Trace P (3*a) (3*a+t+1) 3:=((aligned _ (by omega) (by omega)).skip
      (show ¬P (3*a+t) by rw [r _ (by omega) (by omega)];omega)).weaken (by omega)
    left
    refine ⟨h.extend (by omega) (by omega) (by omega) ?_ (by omega),?_⟩
    · intro z j d k;rw [r _ (by omega) (by omega),r _ (by omega) (by omega)];omega
    intro z l d;rw [r _ (by omega) d];omega
  right;left
  exact ⟨aligned _ (by omega) (by omega),if t=c-3 then c-4 else c-3,
    by split <;>omega,by split <;>omega,c-4,.inr ⟨rfl,by split <;>omega⟩,
    fun z l d=>by rw [r _ (by omega) d];split <;>omega⟩

end
end NearPass.Index

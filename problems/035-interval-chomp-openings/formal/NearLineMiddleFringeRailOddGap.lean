import NearLineMiddleFringeRailOddC
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


open Anchor.Gap

theorem Tilt.oddC (s : Size a c) (u : Tilt a c h r P) (d:0<i) (v:i<r) (o:i%2=1) :
    won a c (cut a c P (2*a+i)) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.pos;have :=u.top;have :=u.low;have :=u.upper;have :=u.odd;have :=u.mode;have :=u.rh
  obtain ⟨x,y,m⟩:∃ x y:Nat,(x=a+2*(c-1)+1 ∧ y=0 ∧ 1<i) ∨ (x=a+k a c+2 ∧ y=2 ∧ i=1):=by
    by_cases g:i=1
    · exact ⟨_,_,.inr ⟨rfl,rfl,g⟩⟩
    exact ⟨_,_,.inl ⟨rfl,rfl,by omega⟩⟩
  have q:=u.high x (by omega) (by omega)
  let Q:=duo a c P (2*a+i) x
  have row : ∀ z,z<a+(c-2) → (Q z ↔ P z) := fun z t=>duoSame
    (by omega) (by omega) (by omega) (by omega)
  have col : ∀ z,2*a≤z → (Q z ↔ z<2*a+r ∧ z≠2*a+i) :=by
    intro z e;unfold Q;rw [duoEq];unfold D
    by_cases t:z<3*a
    · rw [u.row _ e t];omega
    exact iff_of_false (by rintro ⟨w,j⟩;have :=u.roof _ w;omega) (by omega)
  have eb:above a Q+1=above a P:=popDrop (by omega) (by omega) q (fun z b d=>by
    unfold Q;rw [duoBefore (by omega) (by omega)];exact and_congr_right (fun _=>by omega))
  have ec:T a Q r+1=2*a+r-2*a:=Spine.missingCount (i:=2*a+i) (by omega) (by omega)
    (by intro z b d;rw [col _ b];omega)
  have :=u.count
  have short:U a Q (c-2)%2=0:=by
    unfold U;rw [popEq (Q:=P) (fun z _ t=>row _ t)];have j:=u.short;unfold U at j;omega
  have f:Node a c i y Q:=by
    refine ⟨duoFrame u.toFrame (by omega) (by omega),d,o,by omega,?_,
      fun _ _=>(row _ (by omega)).mpr (u.front _ (by omega) (by omega)),short,by omega,?_,
      fun _ _=>(col _ (by omega)).mpr (by omega),fun p=>p.1.2 (.inl rfl),?_,
      by intros;omega,?_,?_⟩
    · rcases m with m|m
      · exact .inl m.2.1
      exact .inr ⟨m.2.1,m.2.2,(col _ (by omega)).mpr (by omega)⟩
    · intro z b t;unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (u.high _ (by omega) t)];omega
    · unfold T at ec ⊢;rw [NearRim.popAdd _ (j:=2*a+r) (by omega) (by omega),
        pop0 (l:=2*a+r) (by intro z b d;rw [col _ (by omega)];omega)];omega
    · intro z b t e;rw [col _ (by omega),col _ (by omega)];omega
    intro z p;by_cases t:2*a≤z
    · have :=(col _ t).mp p;omega
    omega
  apply done (survives q (a:=a) (x:=2*a+i) (by omega) (by omega))
  apply Anchor.Gap.play s (lowLaw s) (Table.highRule s) (common s).hall (Table.shortRule s)
    (Table.prot s) f
  · intro _ _ _ _ _;omega
  intro R j diff
  have g : ∀ t,t<c-2 → (R (2*a+t) ↔ t<r ∧ t≠i):=by
    intro t e;rw [diff.row _ e,col _ (by omega)];omega
  rcases m with m|m
  · apply thirdLast s (lowLaw s) (Table.highRule s) (Table.double s) (Table.origin s)
      j g v u.mode (by omega) (w:=c-5) (by omega) (by omega) _ _ (.inr (by omega))
    · have n:=j.low;unfold U at n ⊢
      rw [NearRim.popAdd _ (j:=a+(c-5)) (by omega) (by omega),
        NearRim.popAdd _ (l:=a+(c-5)) (j:=a+(c-3)) (by omega) (by omega),
        popfull (l:=a+(c-5)) (by
          intro z b e;obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (show a≤z by omega)
          rw [diff.low _ (by omega),row _ (by omega)]
          exact u.tail _ (by omega) e),
        pop0 (l:=a+(c-3)) (by
          intro z b e;rw [show z=a+(c-3) by omega,diff.low _ (by omega),row _ (by omega)]
          exact u.blank)] at n
      omega
    unfold H;rw [popfull (fun z b t=>(j.high _ (by omega) t).mpr (by omega))];omega
  apply thirdLast s (lowLaw s) (Table.highRule s) (Table.double s) (Table.origin s)
    j g v u.mode (by omega) (w:=2) (by omega) (by omega) _ _ (.inl (by omega))
  · unfold U;rw [popfull (by
      intro z b t;obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le b;exact j.row _ (.inr (by omega)))];omega
  have t:=j.cnt s;rw [ite_eq_left m.2.1] at t;omega

#print axioms Tilt.oddC

end
end NearPass.Index

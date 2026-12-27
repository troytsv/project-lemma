import NearLineMiddleAnchorExit
namespace NearPass.Anchor
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Shift.stay (h : Shift a c P)
    (f : Frame a c Q) (sb : ∀ z, Q z → P z)
    (p : Q a) (q : Q (2*a)) (v : ∀ z, a+(c-3)≤z → z<2*a → (Q z ↔ P z))
    (w : pairs Q (a+1) (a+(c-3))) (d : pairs Q (2*a+1) (2*a+(c-3)))
    (g : Hall.F a c Q%2=0) (r : pairs Q (3*a+1) (3*a+(c-3))) :
    Shift a c Q :=
  ⟨⟨f,p,w,fun i j l => (v _ (by omega) (by omega)).mpr (h.high i j l),q,d,
    fun i j l x => h.gap i j l (sb _ x),
    fun i j l x y t => h.strict i j l (sb _ x) y (sb _ t),
    fun i x => h.roof i (sb _ x)⟩,g,fun x => h.blank (sb _ x),r⟩

theorem Shift.outer (s : Size a c) (h : Shift a c P)
    (l : 2*a+k a c≤i) (u : i<j) (v : j<3*a+(c-3)) (p : P i) (q : P j)
    (m : j<3*a ∨ (3*a+1≤i ∧ j=i+1 ∧ i%2=(3*a+1)%2)) :
    Shift a c (duo a c P i j) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have same : ∀ z, z<2*a+k a c → (duo a c P i j z ↔ P z) :=
    fun z l => duoSame (by omega) (by omega) (by omega) (by omega)
  refine h.stay (duoFrame h.toFrame (by omega) (by omega)) (fun z d => d.1.1)
    ((same _ (by omega)).mpr h.zero) ((same _ (by omega)).mpr h.origin)
    (fun z _ r => same _ (by omega)) (h.bp.byEq (by omega) (fun z _ r => same _ (by omega)))
    (h.cp.byEq (by omega) (fun z _ r => same _ (by omega))) ?_ ?_
  · have := h.even
    rcases m with d|⟨d,_⟩
    · have n : Hall.F a c (duo a c P i j)+2=Hall.F a c P :=
        duoCount p q (by omega) l (by omega) (by omega) d (by omega) c
      omega
    unfold Hall.F; rw [popEq (Q:=P) (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega))]
    exact h.even
  rcases m with d|⟨d,rfl,e⟩
  · exact h.dp.byEq (by omega) (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega))
  exact h.dp.drop (i:=i) (by omega) (fun z l r => duoBefore (by omega) (by omega)) e

theorem Shift.inner (s : Size a c) (h : Shift a c P)
    (l : 0<i) (u : i+1<c-3) (w : i%2=1)
    (v : z=a+i ∧ P (2*a+i) ∨ z=2*a+i) :
    Shift a c (duo a c P z (z+1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  refine h.stay (duoFrame h.toFrame (by omega) (by omega)) (fun z d => d.1.1)
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr h.zero)
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr h.origin)
    (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega)) ?_ ?_ ?_ ?_
  · rcases v with ⟨rfl,_⟩|rfl
    · exact h.bp.drop (i:=a+i) (by omega) (fun z l r => duoBefore (by omega) (by omega)) (by omega)
    exact h.bp.byEq (by omega) (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega))
  · rcases v with ⟨rfl,_⟩|rfl
    · exact h.cp.restrict (i:=2*a+i) (by omega)
        (fun z l r => by rw [duoEq]; apply and_congr_right; intro _; unfold D; omega) (by omega)
    exact h.cp.drop (i:=2*a+i) (by omega) (fun z l r => duoBefore (by omega) (by omega)) (by omega)
  · have b : Hall.F a c (duo a c P z (z+1))=Hall.F a c P := by
      apply popEq
      intro y d e
      rw [duoEq]
      refine ⟨And.left,fun t => ⟨t,?_⟩⟩
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le d
      rcases v with ⟨rfl,p⟩|rfl
      · have := h.strict i j (by omega) p (by omega) t; unfold D; omega
      unfold D; omega
    rw [b]; exact h.even
  exact h.dp.restrict (i:=3*a+i) (by omega)
    (fun z l r => by rw [duoEq]; apply and_congr_right; intro _; unfold D; omega) (by omega)

theorem wingOther {I : Mark} (s : Size a c) (ll : LowLaw a c) (hh : HallLaw a c)
    (pl : ProtectedLaw a c) (ol : OriginLaw a c) (h : Wing a c P)
    (l : a≤z) (p : P z)
    (low : ∀ i, 0<i → i<c-2 → z=a+i → pop P (2*a) (2*a+i)%2=0 →
      Hall.Answer a c I (cut a c P z))
    (high : 2*a<z → Hall.Answer a c I (cut a c P z)) :
    Hall.Answer a c I (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  by_cases g : z=a
  · subst z; exact .inl (h.zeroMove s ll)
  by_cases b : z<a+(c-2)
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
    by_cases e : pop P (2*a) (2*a+i)%2=0
    · exact low i (by omega) (by omega) rfl e
    exact .inl (lowAttack s ll h.toFrame h.high h.origin (h.low s) (by omega) b p
      (by rw [show a+i+a=2*a+i by omega]; omega))
  by_cases j : z≤2*a-3
  · exact .inl (h.middle s pl (by omega) j p)
  by_cases u : z=2*a-2
  · subst z; exact .inl (h.pen s ll)
  by_cases v : z=2*a-1
  · subst z; exact .inl (h.last s ol)
  by_cases w : z=2*a
  · subst z; exact .inl (h.cZero s hh)
  exact high (by omega)

theorem shifted (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (pl : ProtectedLaw a c) (ol : OriginLaw a c) : ShiftedLaw a c := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  intro P f z bp b q cp v o w d dp t
  apply solve (Shift a c) _ ⟨⟨f,z,bp,b,q,cp,v,w,t⟩,o,d,dp⟩
  intro Q h
  refine ⟨fun y p => by have := h.roof y p; omega,
    noAttack s ll hl h.toFrame h.zero h.high (.inl (h.toWing.low s)),?_⟩
  intro x l p
  apply wingOther s ll hh pl ol h.toWing l p
  · rintro i r u rfl e
    have hi : i≤c-3 := by omega
    obtain ⟨j,k',n⟩ := splitShift h.cp h.origin (by omega) (by omega)
      (show 2*a+i≤2*a+(c-3) by omega) e
    have g := h.bp (a+(i-1)) (by omega) (by omega) (by omega)
    have w : Q (a+(i-1)+1) := by rwa [show a+(i-1)+1=a+i by omega]
    rw [show a+i=a+(i-1)+1 by omega]
    exact again (g.mpr w) w (by omega) (by omega) (by omega) (.inr rfl)
      (h.inner s (i:=i-1) (by omega) (by omega) (by omega)
        (.inl ⟨rfl,by rwa [show 2*a+(i-1)=2*a+i-1 by omega]⟩))
  intro u
  by_cases r : x<2*a+(c-3)
  · obtain ⟨i,j,k',n,p,q,m⟩ := h.cp.mate p u r (by omega)
    exact again p q (by omega) (by omega) (by omega) m
      (h.inner s (i:=i-2*a) (by omega) (by omega) (by omega) (.inr (by omega)))
  by_cases k' : x<2*a+k a c
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a≤x by omega)
    exact False.elim (h.gap _ (by omega) (by omega) p)
  by_cases e : x<3*a
  · obtain ⟨i,j,⟨w,b,v,p,q,_⟩,m⟩ := arrange p (by omega) (by omega) h.even
    exact again p q (by omega) (by omega) (by omega) m
      (h.outer s w b (by omega) p q (.inl v))
  have ne : x≠3*a := fun y => h.blank (y ▸ p)
  obtain ⟨i,j,u,n,p,q,m⟩ := h.dp.mate p (by omega) (h.roof _ p) (by omega)
  exact again p q (by omega) (by omega) (by omega) m
    (h.outer s (by omega) (by omega) u p q (.inr ⟨j,rfl,n⟩))

#print axioms shifted

end
end NearPass.Anchor

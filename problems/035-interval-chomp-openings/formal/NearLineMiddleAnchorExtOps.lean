import NearLineMiddleAnchorExtExit
namespace NearPass.Anchor.Spine
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000


def Family (a c : Nat) (P : Board) := (∃ h, First a c h P) ∨ ∃ y r, Second a c y r P

def secondPoint (a i j : Nat) := j=a+i+1 ∨ j=3*a+(i-1)

structure Packet (a c r : Nat) (P : Board) extends Frame a c P where
  high : Stock a c P
  prefixB : ∀ i, i<r → P (a+i)
  lowC : ∀ i, i<k a c → (P (2*a+i) ↔ i<r)
  highC : ∀ i, i<c-1 → P (2*a+k a c+i) → ∀ j, j<c-2 → ¬P (a+j) → j≤i
  evenC : far a c P%2=0
  roof : ∀ i, P i → i<3*a+r
  offset : ∀ i, i<c-1 → P (2*a+k a c+i) → r≤i

theorem First.toPacket (f : First a c h P) : Packet a c h P :=
  ⟨f.toFrame,f.stock,f.prefixB,f.lowC,fun i b p => (f.highC i b p).2,f.evenC,f.roof,
    fun i b p => (f.highC i b p).1⟩

theorem Second.toPacket (f : Second a c y r P) : Packet a c r P :=
  ⟨f.toFrame,f.stock,f.prefixB,f.lowC,f.highC,f.evenC,f.roof,
    fun i b p => f.highC i b p r (Nat.lt_of_le_of_lt f.le f.top) f.first⟩

theorem Packet.one (f : Packet a c h P) (l : 1≤h) (v : h≤c-3) (o : h%2=1)
    (e : pairs P (a+h) (a+(c-3))) (d : Domino P (3*a) (3*a+h)) :
    First a c h P :=
  ⟨f.toFrame,l,v,o,f.high,f.prefixB,f.lowC,
    fun i b p => ⟨f.offset i b p,f.highC i b p⟩,f.evenC,f.roof,e,d⟩

theorem Packet.two (f : Packet a c r P) (l : 2≤r) (w : r≤y) (v : y<c-2) (o : y%2=0)
    (g : r%2=0) (gap : ¬P (a+y)) (first : ¬P (a+r)) (aligned : pairs P (a+2) (a+(y-2)))
    (pre : P (a+(y-2)) ∧ P (a+(y-1)))
    (shifted : pairs P (a+(y+1)) (a+(c-3))) (strip : pairs P (3*a) (3*a+min r (y-2)))
    (tail : r=y → P (3*a+(y-2)) ∧ ¬P (3*a+(y-1))) :
    Second a c y r P :=
  ⟨f.toFrame,l,w,v,o,g,f.high,f.prefixB,f.lowC,f.highC,f.evenC,f.roof,gap,first,aligned,pre,shifted,strip,tail⟩


theorem Packet.drop (s : Size a c) (f : Packet a c r P) (t : r≤c-3)
    (l : 0<i) (u : i<r) (m : secondPoint a i j) (n : j≠a+(c-3)) :
    Packet a c i (duo a c P (a+i) j) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  unfold secondPoint at m
  have eq : far a c (duo a c P (a+i) j)=far a c P := by
    apply popEq
    intro z v w
    rw [duoEq]; refine ⟨And.left,fun p => ⟨p,?_⟩⟩
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le v
    have := f.offset b (by omega) p
    unfold D; omega
  refine ⟨duoFrame f.toFrame (by omega) (by omega),?_,?_,?_,?_,eq.symm ▸ f.evenC,?_,fun b v p => Nat.le_trans (by omega) (f.offset b v p.1.1)⟩
  · exact f.high.same (fun z v w => duoSame (by omega) (by omega) (by omega) (by omega))
  · intro b v
    exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.prefixB _ (by omega))
  · intro b v
    rw [duoEq,f.lowC _ v]; unfold D; omega
  · intro b v p k w d
    have := f.offset b v p.1.1
    by_cases e : k≤b
    · exact e
    exact f.highC b v p.1.1 k w (fun q => d
      ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr q))
  intro z p
  have := p.1.2; unfold D at this; omega

theorem Packet.afterD (s : Size a c) (_f : Packet a c r P)
    (t : r≤c-3) (l : 0<i) (u : i<r) (m : secondPoint a i j)
    (v : 3*a≤z) (w : z<3*a+i) :
    duo a c P (a+i) j z ↔ P z ∧ z≠j := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  unfold secondPoint at m
  rw [duoEq]; apply and_congr_right; intro _; unfold D; omega

theorem Packet.out (s : Size a c) (f : Packet a c r P) (t : r≤c-3)
    (l : 2*a+k a c≤i) (u : i<j) (_v : j<3*a+r) (p : P i) (q : P j)
    (m : j<3*a ∨ 3*a≤i) :
    Packet a c r (duo a c P i j) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have same : ∀ z, z<2*a+k a c → (duo a c P i j z ↔ P z) :=
    fun z l => duoSame (by omega) (by omega) (by omega) (by omega)
  refine ⟨duoFrame f.toFrame (by omega) (by omega),
    f.high.same (fun y l r => same _ (by omega)),
    fun y j => (same _ (by omega)).mpr (f.prefixB _ j),
    fun y j => (same _ (by omega)).trans (f.lowC _ j),
    fun y b p d w q => f.highC _ b p.1.1 _ w (fun x => q ((same _ (by omega)).mpr x)),?_,
    fun i p => f.roof i p.1.1,fun b v p => f.offset b v p.1.1⟩
  have := f.evenC
  rcases m with d|d
  · have n : far a c (duo a c P i j)+2=far a c P :=
      duoCount p q (by omega) l (by omega) (by omega) d (by omega) c
    omega
  unfold far; rw [popEq (Q:=P) (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega))]
  exact f.evenC

theorem outPairs (s : Size a c) (h : pairs P (3*a) (3*a+t)) (e : t%2=0) (w : t<c-2)
    (l : 2*a+k a c≤i) (u : i<j) (m : j<3*a ∨ 3*a≤i ∧ j=i+1 ∧ i%2=(3*a)%2) :
    pairs (duo a c P i j) (3*a) (3*a+t) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  rcases m with r|⟨_,rfl,g⟩
  · exact h.byEq (by omega) (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega))
  exact h.drop (i:=i) (by omega) (fun z l r => duoBefore (by omega) (by omega)) g

theorem packetOuter (s : Size a c) (f : Packet a c r P) (t : r≤c-3)
    (w : u≤r) (e : u%2=0) (q : pairs P (3*a) (3*a+u))
    (update : ∀ i j, 2*a+k a c≤i → i<j → j<3*a+r →
      (j<3*a ∨ 3*a≤i ∧ j<3*a+u) →
      Packet a c r (duo a c P i j) →
      pairs (duo a c P i j) (3*a) (3*a+u) → Family a c (duo a c P i j))
    (l : 2*a+k a c≤z) (b : z<3*a+u) (p : P z) :
    Hall.Answer a c (Family a c) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  by_cases d : z<3*a
  · obtain ⟨i,j,⟨g,h,t',p,q',_⟩,m⟩ := arrange p l d f.evenC
    exact again p q' (by omega) (by omega) (by omega) m
      (update i j g h (by omega) (.inl t') (f.out s t g h (by omega) p q' (.inl t'))
        (outPairs s q e (by omega) g h (.inl t')))
  obtain ⟨i,g,h,n,p,q',m⟩ := q.mate p (by omega) b (by omega)
  exact again p q' (by omega) (by omega) (by omega) m
    (update i (i+1) (by omega) (by omega) (by omega) (.inr ⟨g,h⟩)
      (f.out s t (by omega) (by omega) (by omega) p q' (.inr g))
      (outPairs s q e (by omega) (by omega) (by omega) (.inr ⟨g,rfl,n⟩)))

end
end NearPass.Anchor.Spine

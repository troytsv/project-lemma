import NearLineEdgeHingeEven
import NearLineMiddleAnchorExtDomino
import NearLineMiddleProtectedHingeNeutral
namespace NearPass.Hinge.Parcel
open Interval NearRim Band Anchor
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1200000



def Light (a c b : Nat) (P : Board) := Neutral a c P ∧ 3≤b ∧
  (P (3*a-1) → ∀ z,a+b≤z → z<a+(c-2) → P z)

theorem neutralCopy (s : Size a c) (h : b≤c-3) (n : Light a c b P) (v : ∀ z,a+b≤z → z<a+2*(c-1) → (Q z ↔ P z))
    (k : ∀ z, Q z → P z) : Light a c b Q := by
  refine ⟨?_,n.2.1,fun p z l u=>(v _ l (by omega)).mpr (n.2.2 (k _ p) _ l u)⟩
  obtain ⟨u,l,h,e,r,t,d⟩:=n.1
  have := s.even
  exact ⟨u,l,h,e,by rw [popEq (Q:=P) (fun _ _ _=>v _ (by omega) (by omega))];exact r,
    t.byEq (by omega) (fun _ _ _=>v _ (by omega) (by omega)), fun _ j p=>d _ j (k _ p)⟩

structure One (a c h b : Nat) (P : Board) extends First a c h b P where
  light : Light a c b P

structure Second (a c y r b : Nat) (P : Board) extends Frame a c P where
  low : 2≤r
  le : r≤y
  top : y<c-2
  even : y%2=0
  evenR : r%2=0
  stock : Stock a c b P
  prefixB : ∀ i, i<r → P (a+i)
  lowC : ∀ i, i<k a c → (P (2*a+i) ↔ i<r)
  highC : ∀ i, i<c-1 → P (2*a+k a c+i) → ∀ j, j<c-2 → ¬P (a+j) → j≤i
  evenC : far a c P%2=0
  roof : ∀ i, P i → i<3*a+r
  gap : ¬P (a+y)
  first : ¬P (a+r)
  aligned : pairs P (a+2) (a+(y-2))
  pre : P (a+(y-2)) ∧ P (a+(y-1))
  shifted : pairs P (a+(y+1)) (a+b)
  strip : pairs P (3*a) (3*a+min r (y-2))
  tail : r=y → P (3*a+(y-2)) ∧ ¬P (3*a+(y-1))
  limit : y<b
  light : Light a c b P

def Family (a c : Nat) (P : Board) := (∃ h b, One a c h b P) ∨ ∃ y r b, Second a c y r b P

def secondPoint (a i j : Nat) := j=a+i+1 ∨ j=3*a+(i-1)

structure Packet (a c r b : Nat) (P : Board) extends Frame a c P where
  high : Stock a c b P
  light : Light a c b P
  prefixB : ∀ i, i<r → P (a+i)
  lowC : ∀ i, i<k a c → (P (2*a+i) ↔ i<r)
  highC : ∀ i, i<c-1 → P (2*a+k a c+i) → ∀ j, j<c-2 → ¬P (a+j) → j≤i
  evenC : far a c P%2=0
  roof : ∀ i, P i → i<3*a+r
  offset : ∀ i, i<c-1 → P (2*a+k a c+i) → r≤i

theorem One.toPacket (f : One a c h b P) : Packet a c h b P :=
  ⟨f.toFrame,f.stock,f.light,f.prefixB,f.lowC,fun i b p => (f.highC i b p).2,f.evenC,f.roof,
    fun i b p => (f.highC i b p).1⟩

theorem Second.toPacket (f : Second a c y r b P) : Packet a c r b P :=
  ⟨f.toFrame,f.stock,f.light,f.prefixB,f.lowC,f.highC,f.evenC,f.roof,
    fun i b p => f.highC i b p r (Nat.lt_of_le_of_lt f.le f.top) f.first⟩

theorem Packet.one (f : Packet a c h b P) (l : 1≤h) (v : h≤b) (o : h%2=1)
    (e : pairs P (a+h) (a+b)) (d : Domino P (3*a) (3*a+h)) :
    One a c h b P :=
  ⟨⟨f.toFrame,l,v,o,f.high,f.prefixB,f.lowC,
    fun i b p => ⟨f.offset i b p,f.highC i b p⟩,f.evenC,f.roof,e,d⟩,f.light⟩

theorem Packet.two (f : Packet a c r b P) (l : 2≤r) (w : r≤y) (v : y<b) (o : y%2=0)
    (g : r%2=0) (gap : ¬P (a+y)) (first : ¬P (a+r)) (aligned : pairs P (a+2) (a+(y-2)))
    (pre : P (a+(y-2)) ∧ P (a+(y-1)))
    (shifted : pairs P (a+(y+1)) (a+b)) (strip : pairs P (3*a) (3*a+min r (y-2)))
    (tail : r=y → P (3*a+(y-2)) ∧ ¬P (3*a+(y-1))) :
    Second a c y r b P :=
  ⟨f.toFrame,l,w,by have := f.high.stop;omega,o,g,f.high,f.prefixB,f.lowC,f.highC,f.evenC,f.roof,gap,first,aligned,pre,shifted,strip,tail,v,f.light⟩


theorem Packet.drop (s : Size a c) (f : Packet a c r b P) (t : r≤b)
    (l : 0<i) (u : i<r) (m : secondPoint a i j) (n : j≠a+b) :
    Packet a c i b (duo a c P (a+i) j) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.high.stop
  unfold secondPoint at m
  have eq : far a c (duo a c P (a+i) j)=far a c P := by
    apply popEq
    intro z v w
    rw [duoEq]; refine ⟨And.left,fun p => ⟨p,?_⟩⟩
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le v
    have := f.offset b (by omega) p
    unfold D; omega
  refine ⟨duoFrame f.toFrame (by omega) (by omega),?_,?_,?_,?_,?_,eq.symm ▸ f.evenC,?_,fun b v p => Nat.le_trans (by omega) (f.offset b v p.1.1)⟩
  · exact f.high.same s (fun z v w => duoSame (by omega) (by omega) (by omega) (by omega))
  · exact neutralCopy s f.high.stop f.light (fun z v w => duoSame (by omega) (by omega) (by omega) (by omega)) (fun _ p=>p.1.1)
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

theorem Packet.afterD (s : Size a c) (_f : Packet a c r b P)
    (t : r≤c-3) (l : 0<i) (u : i<r) (m : secondPoint a i j)
    (v : 3*a≤z) (w : z<3*a+i) :
    duo a c P (a+i) j z ↔ P z ∧ z≠j := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  unfold secondPoint at m
  rw [duoEq]; apply and_congr_right; intro _; unfold D; omega

theorem Packet.out (s : Size a c) (f : Packet a c r b P) (t : r≤c-3)
    (l : 2*a+k a c≤i) (u : i<j) (_v : j<3*a+r) (p : P i) (q : P j)
    (m : j<3*a ∨ 3*a≤i) :
    Packet a c r b (duo a c P i j) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have same : ∀ z, z<2*a+k a c → (duo a c P i j z ↔ P z) :=
    fun z l => duoSame (by omega) (by omega) (by omega) (by omega)
  refine ⟨duoFrame f.toFrame (by omega) (by omega),
    f.high.same s (fun y l r => same _ (by omega)),
    neutralCopy s f.high.stop f.light (fun z _ _=>same _ (by omega)) (fun _ p=>p.1.1),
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

theorem packetOuter (s : Size a c) (f : Packet a c r b P) (t : r≤c-3)
    (w : u≤r) (e : u%2=0) (q : pairs P (3*a) (3*a+u))
    (update : ∀ i j, 2*a+k a c≤i → i<j → j<3*a+r →
      (j<3*a ∨ 3*a≤i ∧ j<3*a+u) →
      Packet a c r b (duo a c P i j) →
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
end NearPass.Hinge.Parcel

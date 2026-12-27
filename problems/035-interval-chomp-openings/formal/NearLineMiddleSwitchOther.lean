import NearLineMiddleSwitchSplit
namespace NearPass.Switch
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing
open Anchor.Spine
theorem other (s : Size a c) (f : Packet a c r P) (t : r≤c-3)
    {u : Nat} (w : u≤r) (q : Trace P (3*a) (3*a+u) m)
    (update : ∀ i j, 2*a+k a c≤i → i<j → j<3*a+r →
      (j<3*a ∨ 3*a≤i ∧ j<3*a+u) →
      Packet a c r (duo a c P i j) →
      Trace (duo a c P i j) (3*a) (3*a+u) m → Forms a c (duo a c P i j))
    (l : 2*a+k a c≤z) (b : z<3*a+u) (p : P z) :
    Hall.Answer a c (Forms a c) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  by_cases d : z<3*a
  · obtain ⟨i,j,⟨g,h,t',p,q',_⟩,m⟩ := arrange p l d f.evenC
    exact again p q' (by omega) (by omega) (by omega) m
      (update i j g h (by omega) (.inl t') (f.out s t g h (by omega) p q' (.inl t'))
        (q.byEq (fun z v w => duoSame (by omega) (by omega) (by omega) (by omega))))
  obtain ⟨i,g,h,p,q',m,v⟩ := q.partner (by omega) b p
  exact again p q' (by omega) (by omega) (by omega) m
    (update i (i+1) (by omega) (by omega) (by omega) (.inr ⟨g,h⟩)
      (f.out s t (by omega) (by omega) (by omega) p q' (.inr g))
      (v _ (fun z j r => duoBefore (by omega) (by omega))))

theorem Dual.outer (s : Size a c) (f : Dual a c y r P)
    (j : (r<y ∧ t=r) ∨ (r=y ∧ (t=y-2 ∨ (3≤y ∧ t=y-3)) ∧ P (3*a+t)))
    (g : Trace P (3*a) (3*a+t) 2) (k1 : ∀ z,3*a+t<z → z<3*a+r → ¬P z)
    (l : 2*a+k a c≤z) (v : z<3*a+t) (p : P z) :
    Hall.Answer a c (Forms a c) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR
  have jt : t≤r := by rcases j with z|⟨_,w,_⟩ <;> omega
  apply other s f.toPacket (by omega) jt g _ l v p
  intro i j1 l u v m g d
  refine .inr (.inl ⟨y,r,g.toFrame,f.low,f.le,f.top,f.even,f.evenR,g.high,g.prefixB,g.lowC,g.highC,g.evenC,g.roof,fun p => f.gap p.1.1,fun p => f.first p.1.1,
    f.aligned.byEq (by omega) (fun z j w => duoSame (by omega) (by omega) (by omega) (by omega)),
    ⟨(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.pre.1,
     (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.pre.2⟩,
    f.shifted.byEq (by omega) (fun z j w => duoSame (by omega) (by omega) (by omega) (by omega)),
    ⟨t,?_,d,fun z b v p=>k1 _ b v p.1.1⟩,(f.full.keep s (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega)))⟩)
  rcases j with h|⟨r,e,p⟩
  · exact .inl h
  exact .inr ⟨r,e,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr p⟩

theorem Dual.pivot (s : Size a c) (f : Dual a c y r P)
    (d : r=y) (a1 : t=y-2 ∨ 3≤y ∧ t=y-3) (p : P (3*a+t))
    (b1 : Trace P (3*a) (3*a+t) 2) (b2 : ∀ z,3*a+t<z → z<3*a+r → ¬P z) (v : z=a+(y-1) ∨ z=3*a+t) :
    Hall.Answer a c (Forms a c) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR
  rcases v with rfl|rfl
  · exact .inr ⟨_,⟨p,by unfold D; omega⟩,.inl ⟨_,f.change s d a1 b1 b2⟩⟩
  refine .inr ⟨_,survives f.pre.2 (by omega) (by omega),.inl ⟨y-1,?_⟩⟩
  change One a c (y-1) (duo a c P (3*a+t) (a+(y-1)))
  rw [swapped]; exact f.change s d a1 b1 b2

#print axioms Dual.outer
end
end NearPass.Switch

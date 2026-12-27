import CoastPassBeach
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace Beach
open Narrow

variable (s:Bounds a c k n) (h:Split a c k n i P)
include s h

theorem Split.tip (l:4*a-1≤x) (u:x≤4*a) (p:P x) :
    ∃ y,cut a c P x y ∧ Split a c k n i (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.idx
  obtain ⟨y,w,v,q,d⟩ : ∃ y,4*a-1≤y ∧ y≤4*a ∧ P y ∧ x≠y := by
    by_cases m:x=4*a
    · subst x;exact ⟨_,by omega,by omega,h.sync.mp p,by omega⟩
    rw [show x=3*a+(k+n) by omega] at p
    exact ⟨_,by omega,by omega,h.sync.mpr p,by omega⟩
  let R:=duo a c P x y
  have keep (z) (r:z<4*a-1) (p:P z) : R z :=⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩
  have high (z) (l:4*a<z) : R z ↔ P z := by
    exact ⟨fun t=>t.1.1,fun t=>by have :=h.cap z t;exact ⟨⟨t,by unfold D;omega⟩,by unfold D;omega⟩⟩
  refine ⟨y,⟨q,by unfold D;omega⟩,CrestPass.kept s.toSize h.f (by omega) (by omega),
    h.idx,keep _ (by omega) h.q0,keep _ (by omega) h.q1,keep _ (by omega) h.q2,
    fun z l u=>keep _ (by omega) (h.v _ l u),?_,fun z q=>h.cap z q.1.1,
    Narrow.two (by omega) u (by omega) v p q d h.debt c,?_,?_⟩
  · apply iff_of_false <;> intro t <;> have :=t.1.2 <;> have z:=t.2 <;> unfold D at this z <;> omega
  · rw [popEq (Q:=P) (by intro z l u;exact high _ (by omega))];exact h.ex
  rw [popEq (Q:=P) (by intro z l u;exact high _ (by omega))];exact h.ey

theorem Split.above (l:4*a<x) (p:P x) :
    ∃ y,cut a c P x y ∧ Split a c k n i (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.idx
  have :=h.cap _ p
  obtain ⟨y,l',v,q,d,b⟩:∃ y,4*a<y ∧ y<5*a ∧ P y ∧ x≠y ∧
      ((x<4*a+i ∧ y<4*a+i) ∨ (4*a+k+i<x ∧ 4*a+k+i<y)) := by
    by_cases b:x<4*a+i
    · obtain ⟨y,r,v,q,d⟩:=popOther (by omega) (by omega) p h.ex
      have :=h.cap _ q
      exact ⟨y,by omega,by omega,q,by omega,by omega⟩
    obtain ⟨y,r,v,q,d⟩:=popOther (by omega) (by omega) p h.ey
    have :=h.cap _ q
    exact ⟨y,by omega,by omega,q,by omega,by omega⟩
  obtain ⟨w,g,sub⟩:=Narrow.upperPair l (by omega) l' v p q d c
  refine ⟨_,⟨q,by unfold D;omega⟩,CrestPass.kept s.toSize h.f (by omega) (by omega),h.idx,
    (w _ (by omega)).mpr h.q0,(w _ (by omega)).mpr h.q1,(w _ (by omega)).mpr h.q2,
    fun z l u=>(w _ (by omega)).mpr (h.v _ l u),by rw [w _ (by omega),w _ (by omega)];exact h.sync,
    fun z q=>h.cap z q.1.1,?_,?_,?_⟩
  · unfold Narrow.even;rw [popEq (Q:=CrestPass.hole a P)]
    · exact h.debt
    intro z l u;unfold CrestPass.hole;rw [w _ (by omega)]
  · rcases b with b|b
    · have :=sub (4*a+1) (4*a+n+1) (by omega) (by omega) (by omega) (by omega) (by omega)
      have :=h.ex;omega
    rw [popEq (Q:=P) (by intro z l u;rw [g _ (by omega)];exact and_iff_left (by omega))];exact h.ex
  rcases b with b|b
  · rw [popEq (Q:=P) (by intro z l u;rw [g _ (by omega)];exact and_iff_left (by omega))];exact h.ey
  have :=sub (4*a+k+1) (5*a) (by omega) (by omega) (by omega) (by omega) (by omega)
  have :=h.ey;omega

omit s h in
theorem Split.loss (s:Bounds a c k n) (h:Split a c k n i P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.idx
  induction t:count P (5*a) using Nat.strongRecOn generalizing P with
  | ind m ih =>
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,g⟩
    by_cases z:x≤3*a
    · exact allLow s h.f h.q0 h.q1 (h.v _ (by omega) (by omega)) _ z ⟨p,g⟩
    by_cases w:x<4*a-1
    · obtain ⟨y,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤x)
      by_cases b:y=1
      · subst y;exact ((h.low s (by omega) (by omega) h.q2).flip (by unfold D;omega)).reject ⟨p,g⟩
      by_cases r:y≤i
      · exact (h.low s (by omega) r p).reject ⟨p,g⟩
      exact h.high s (by omega) (by omega) p g
    obtain ⟨y,q,r⟩:∃ y,cut a c P x y ∧ Split a c k n i (duo a c P x y) := by
      by_cases b:4*a<x
      · exact h.above s b p
      exact h.tip s (by omega) (by omega) p
    have :=h.cap x p
    have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
    exact (recursion.mp g).2 ⟨_,q,ih _ (t ▸ dec) r rfl⟩
#print axioms Split.loss
end Beach
end
end Screen.Coast

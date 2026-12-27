import FanPassRail
namespace Rim.Fans
open Interval
noncomputable section
variable {a c i x y z u v : Nat} {P Q : Board}
variable {j : Nat}
structure Frame (a c j : Nat) (P : Board) : Prop where
  t : P (a-1)
  row : full a c P
  na : ¬P a
  bound : ∀ z, P z → z<2*a-1
  even : pop P a (2*a-1)%2=0
  lowPair : Kept P (Adj (a+1) (a+(c-1)))
  highPair : rail c j (highs a c P)

theorem Frame.pop (s : Size a c) (m : Frame a c j P) :
    low a (c-1) P%2=0 ∧ Interval.pop P (a+(c-1)) (2*a+1-c+j)%2=0 := by
  have := s.width;have := s.offset;have := s.even
  have k : j=1 ∨ j=4 := by have := m.highPair;unfold rail at this;omega
  have left : low a (c-1) P%2=0 := by
    unfold low
    rw [popAdd _ (j:=a+1) (by omega) (by omega),pop0 (r:=a+1) (by
      intro z l k p;exact m.na ((show z=a by omega) ▸ p)),Nat.zero_add]
    exact evenBlock (by omega) m.lowPair
  refine ⟨left,?_⟩
  have r := m.even
  rw [popAdd _ (j:=a+(c-1)) (by omega) (by omega),
    popAdd _ (l:=a+(c-1)) (j:=2*a+1-c+j) (by omega) (by omega)] at r
  have h := m.highPair.even s
  have e : Interval.pop P (2*a+1-c+j) (2*a-1)=Interval.pop (highs a c P) j (c-2) := by
    rw [show 2*a-1=2*a+1-c+(c-2) by omega]
    exact transPop _ _ _ (by intros;rfl)
  unfold low at left;omega

theorem Frame.next (s : Size a c) (m : Frame a c j P)
    (p : P x) (l : a<x) : ∃ y, cut a c P x y ∧ Frame a c j (duo a c P x y) := by
  have := s.width;have := s.offset;have := s.even
  have b := m.bound x p
  have k : j=1 ∨ j=4 := by have := m.highPair;unfold rail at this;omega
  have eq {y z} (ly : a<y) (h : z<2*a-1) :
      duo a c P x y z ↔ P z ∧ z≠x ∧ z≠y := by
    unfold duo cut D;rw [and_assoc];exact and_congr_right fun _ => by omega
  have go (y) (q : P y) (ly : a<y) (n : y≠x)
      (lp : Kept (duo a c P x y) (Adj (a+1) (a+(c-1))))
      (hp : rail c j (highs a c (duo a c P x y))) :
      ∃ y, cut a c P x y ∧ Frame a c j (duo a c P x y) := by
    have by0 := m.bound _ q
    have py := survives (a:=a) (c:=c) (x:=x) q n (by omega)
    exact ⟨y,py,(eq ly (by omega)).mpr ⟨m.t,by omega⟩,
      fun _ u => (eq ly (by omega)).mpr ⟨m.row _ u,by omega⟩,fun r => m.na r.1.1,
      fun _ r => m.bound _ r.1.1,(by
        have := popPair p py (by omega : a≤x) b (by omega) by0 (by omega) (by omega)
        have := m.even;omega),lp,hp⟩
  have lower {y} (v : a+(c-1)≤x) (w : a+(c-1)≤y) :
      Kept (duo a c P x y) (Adj (a+1) (a+(c-1))) := by
    intro i z r;have t := m.lowPair _ _ r;unfold Adj at r
    rw [eq (by omega) (by omega),eq (by omega) (by omega),t]
    exact and_congr_right fun _ => by omega
  have upper {y} (v : x<2*a+1-c+j) (w : y<2*a+1-c+j) (ly : a<y) :
      rail c j (highs a c (duo a c P x y)) := by
    apply m.highPair.change s
    intro z lo hi;unfold highs;rw [eq ly (by omega)]
    exact and_iff_left (by omega)
  by_cases first : x<a+(c-1)
  · obtain ⟨y,q,u,v,n,d⟩ := adjacent m.lowPair (by omega) p (by omega) first
    refine go y q (by omega) n ?_ (upper (by omega) (by omega) (by omega))
    intro i z r;have t := d i z r;unfold Adj at r
    rw [eq (by omega) (by omega),eq (by omega) (by omega)]
    exact t
  by_cases mid : x<2*a+1-c+j
  · obtain ⟨y,u,v,q,n⟩ := popOther (by omega) mid p (m.pop s).2
    exact go y q (by omega) n (lower (by omega) u) (upper mid v (by omega))
  let d := 2*a+1-c
  have ex : x=d+(x-d) := by unfold d;omega
  have px : highs a c P (x-d) := by unfold highs;exact ex ▸ p
  obtain ⟨z,hz,u,v,n,t⟩ := m.highPair.pairUp s px (by unfold d;omega) (by unfold d;omega)
  unfold d at *
  refine go (2*a+1-c+z) hz (by omega) (by omega) (lower (by omega) (by omega)) ?_
  apply t.change s
  intro i lo hi
  unfold highs holes
  rw [eq (by omega) (by omega)]
  exact and_congr_right fun _ => by omega
#print axioms Frame.next
end
end Rim.Fans

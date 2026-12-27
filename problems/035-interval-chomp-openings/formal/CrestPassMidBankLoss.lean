import CrestPassMidShed
namespace Screen.DuoPass.Middle
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast
noncomputable section
variable {a c k m i j x y z u v : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000
open FifthHigh

theorem Bank.step (s : Bounds a c k m) (h : Bank a c k m P)
    (p:P x) (l:4*a+k+3<x) : ∃ y, cut a c P x y ∧ Bank a c k m (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have u:=h.cap _ p
  by_cases b:5*a≤x
  · have t:P (5*a) ∧ P (5*a+1):=by
      rcases Nat.eq_or_lt_of_le b with v|v
      · subst x;exact ⟨p,h.sync.mp p⟩
      obtain rfl : x=5*a+1:=(by omega);exact ⟨h.sync.mpr p,p⟩
    obtain ⟨y,w,g,q,ne⟩:∃ y,5*a≤y ∧ y≤5*a+1 ∧ P y ∧ x≠y:=by
      by_cases v:x=5*a
      · exact ⟨_,by omega,by omega,t.2,by omega⟩
      exact ⟨_,by omega,by omega,t.1,v⟩
    refine ⟨y,⟨q,by unfold D;omega⟩,h.shed s p q ne l u (by omega) g ?_ (by intros;omega)⟩
    rw [duo_eq,duo_eq];unfold Gone D;omega
  have v:=h.parity;unfold Fork.tail at v
  obtain ⟨y,w,g,q,ne,j⟩:=Fork.neighbor p (by omega) (by omega) v
  refine ⟨y,⟨q,by unfold D;omega⟩,h.shed s p q ne l u (by omega) (by omega) ?_ ?_⟩
  · rw [duo_eq,duo_eq,and_iff_left (by unfold Gone D;omega),and_iff_left (by unfold Gone D;omega)]
    exact h.sync
  intro i l u e
  by_cases t:i≤3
  · omega
  unfold Fork.tail at e
  rw [Rim.popAdd _ (j:=4*a+k+i+1) (by omega) (by omega)] at v
  exact j _ (by omega) (by omega) (by omega)

theorem Bank.loss (s : Bounds a c k m) (d : ForkLaw a c k m) (h : Bank a c k m P) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  induction t : count P (5*a+2) using Nat.strongRecOn generalizing P with
  | ind v ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,z⟩
    by_cases l:x<4*a
    · exact h.before s x l d ⟨p,z⟩
    by_cases b:x=4*a
    · subst x
      exact ((h.inside s (by omega) (by omega) h.third).flip (by unfold D;omega)).reject ⟨p,z⟩
    by_cases q:x=4*a+1
    · subst x
      by_cases g:P (5*a)
      · exact (h.wet s g).reject ⟨p,z⟩
      exact (h.opening s g).reject ⟨p,z⟩
    have w:x≠4*a+2:=by intro e;subst x;exact h.miss p
    by_cases u:x≤4*a+k+2
    · exact (h.inside s (by omega) u p).reject ⟨p,z⟩
    have w:x≠4*a+k+3:=by intro e;subst x;exact h.skip p
    obtain ⟨y,r,e⟩:=h.step s p (by omega)
    have :=h.cap _ p
    have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
      (fun p=>p.1.2 (.inl rfl)) (5*a+2) (by omega)
    exact (Interval.recursion.mp z).2 ⟨_,r,ih _ (t ▸ dec) e rfl⟩

#print axioms Bank.loss

end
end Screen.DuoPass.Middle

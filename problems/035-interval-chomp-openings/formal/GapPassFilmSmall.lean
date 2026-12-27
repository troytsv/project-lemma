import GapPassFilmHinge
namespace Screen.DuoPass.Film
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable (s:Bounds a c k n) (p:Deck a c k n 2 P) (l:3≤i) (ij:i<j) (jn:j≤n)
  (q:∀ z,z≤a → (P (3*a+z) ↔ z≠2 ∧ z≠i ∧ z≠j))
  (top:∀ z,P z → 4*a+1<z → 4*a+k+j<z ∧ z≤5*a)
include s p l ij jn q top

theorem Deck.smallOne (tip:P (5*a)): Answer a c P (3*a+1) (5*a):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  refine ⟨p.q1,⟨tip,by unfold D;omega⟩,Film.four s (kept s.toSize p.f (by omega) (by omega))
    l ij jn ?_ ?_ ((p.unseat s (by omega) (by omega) tip).resolve_right (by omega))⟩
  · intro z g;unfold duo cut D;rw [q _ g];omega
  intro z g r;have ne:=g.2;have eq:=g.1.2;unfold D at ne eq;have :=top z g.1.1 (by omega);omega

theorem Deck.small:Loss a c off P:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  induction w:count P (5*a+1) using Nat.strongRecOn generalizing P with
  | ind t ih =>
    by_cases tip:P (5*a)
    case neg =>
      apply p.short s
      intro z h
      by_cases high:4*a+1<z
      · have :=top z h high;have :z≠5*a:=fun e=>tip (e ▸ h);omega
      omega
    have turn:=p.smallOne s l ij jn q top tip
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,h,d⟩
    by_cases high:4*a+1<x
    · have :=top x h high
      by_cases last:x=5*a
      · subst x;exact (turn.flip (by unfold D;omega)).reject ⟨h,d⟩
      obtain ⟨y,yl,yr,g,b⟩:=popOther (by omega) (by omega) h (p.tip s tip)
      have dec:=size_down (Q:=duo a c P x y) (fun _ t=>t.1.1) h
        (fun t=>t.1.2 (.inl rfl)) (5*a+1) (by omega)
      exact (Interval.recursion.mp d).2 ⟨y,⟨g,by unfold D;omega⟩,
        ih _ (w ▸ dec) (P:=duo a c P x y) (p.remove s h g b (by omega) (by omega) (.inl (by omega)))
          (fun z r=>(pairLow s (by omega) (by omega) (by omega)).trans (q z r))
          (fun z v=>top z v.1.1) rfl⟩
    by_cases low:x≤3*a ∨ 3*a+n<x
    · exact p.stop s (by omega) h (by omega) ⟨h,d⟩
    by_cases first:x=3*a+1
    · subst x;exact turn.reject ⟨h,d⟩
    have :x≠3*a+2:=fun e=>p.gap (e ▸ h)
    exact p.hinge s l ij jn q top tip (by omega) (by omega) h ⟨h,d⟩

#print axioms Deck.small
end
end Screen.DuoPass.Film

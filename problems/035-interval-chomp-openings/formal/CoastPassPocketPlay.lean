import CoastPassPocketB
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace Bay
open Narrow Shore Screen.DuoPass

theorem before (s:Bounds a c k n) (f:Room a c (4*a+1) P)
    (g:∀ x,1≤x → x≤n → ¬goodAt a c off P (3*a+x))
    (y) (l:y<4*a-n) : ¬goodAt a c off P y := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  by_cases r:y≤3*a
  · exact CoastPass.initial s.toSize s.e f (by omega) r
  obtain ⟨x,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤y)
  by_cases t:x≤n
  · exact g _ (by omega) t
  exact (CoastPass.center s.toSize s.e f (by omega) (by omega:n<x) (by omega)).reject

variable (s : Bounds a c k n) (h : Pocket a c k n i j r P)
include s h
theorem Pocket.play (g:i%2=0 → i≠n-2 → ¬goodAt a c off P (4*a-1)) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  induction t:count P (6*a) using Nat.strongRecOn generalizing P with
  | ind m ih =>
    have :=h.idx
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,d⟩
    by_cases low:x<4*a-n
    · exact before s h.f (fun _ l u=>h.first s l u) _ low ⟨p,d⟩
    by_cases b:x<4*a-1
    · exact h.highQ s (by omega) b ⟨p,d⟩
    by_cases a₀:x=4*a-1
    · subst x
      by_cases v:i%2=1 ∨ i=n-2
      · exact h.late s (by omega) ⟨p,d⟩
      exact g (by omega) (by omega) ⟨p,d⟩
    by_cases u:x≤5*a
    · exact h.topA s (by omega) u ⟨p,d⟩
    by_cases e:i%2=0
    · exact h.playB s e (by omega) p ⟨p,d⟩
    obtain ⟨y,q,h'⟩:=h.passB s (by omega) (by omega) p
    have :=h.cap x p
    have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p (fun p=>p.1.2 (.inl rfl)) (6*a) (by omega)
    exact (recursion.mp d).2 ⟨_,q,ih _ (t ▸ dec) h' (by intro a;omega) rfl⟩

theorem Pocket.loss (w:i%2=1 ∨ i=n-2 ∨ (j=n ∧ r<k+2) ∨ (j=n-1 ∧ r=k+2)) :
    Loss a c off P := h.play s (fun _ _=>h.late s w)
#print axioms Pocket.play
#print axioms Pocket.loss
end Bay
end
end Screen.Coast

import CoastPassPocket
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace Bay
open Narrow Shore Screen.DuoPass
variable (s : Bounds a c k n) (h : Pocket a c k n i j r P)
include s h

theorem Pocket.late (w:i%2=1 ∨ i=n-2 ∨ (j=n ∧ r<k+2) ∨ (j=n-1 ∧ r=k+2)) :
    ¬goodAt a c off P (4*a-1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  have :=h.idx;have :=h.gap
  by_cases d:i%2=1 ∨ i=n-2
  · let R:=duo a c P (4*a-1) (3*a+n)
    have q (z) (v:z≤a) : R (3*a+z) ↔ z≠n ∧ z≠k+n := by
      unfold R duo cut D;rw [and_iff_right (h.f.haveAt (3*a+z) (by omega) (by omega))];omega
    have live:R (4*a):=by rw [show 4*a=3*a+a by omega,q _ (by omega)];omega
    have p : Answer a c P (4*a-1) (3*a+n) := by
      refine ⟨h.f.haveAt _ (by omega) (by omega),⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,
        ledge (P:=R) (i:=i) s (CrestPass.kept s.toSize (h.foot s).room (by omega) (by omega))
          ⟨by omega,by omega,d.imp_right fun t=>⟨t,live⟩⟩ ?_ ?_ ?_⟩
      · intro z l;rw [q _ (by omega)];omega
      · rw [q _ (by omega)];exact iff_of_true live (by omega)
      intro z l
      by_cases b:z≤5*a
      · unfold R duo cut D;rw [h.top _ l b];omega
      exact iff_of_false (fun p=>by have :=h.cap _ p.1.1;have :=p.1.2;unfold D at this;omega) (by omega)
    exact p.reject
  apply (Cross.highH s h.f ?_).reject
  by_cases g:j=n
  · rw [popfull (by intro z l u;rw [h.top _ (by omega) (by omega)];omega)];omega
  have :=twoHoles (P:=P) (by omega:4*a+k+2≤4*a+r) (by omega:4*a+r<4*a+k+j)
      (by omega:4*a+k+j<5*a-1) (by intro z l u;rw [h.top _ (by omega) (by omega)];omega)
  omega

theorem Pocket.highQ (l:4*a-n≤x) (u:x<4*a-1) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  have :=h.idx;have :=h.gap
  apply (clipped s h.f l u ?_).reject
  rw [holeCount (P:=P) (i:=4*a+i) (by omega:4*a+1≤4*a+n) (by omega) (by omega)
      (by intro z l u;rw [h.top _ (by omega) (by omega)];omega)]
  split <;>omega

theorem Pocket.topA (l:4*a≤x) (u:x≤5*a) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  have :=h.idx;have :=h.gap
  have f:=h.foot s
  by_cases b:x=4*a
  · subst x
    by_cases g:i=2
    · exact (h.origin s (by omega) (by omega) ((h.top (4*a+3) (by omega) (by omega)).mpr (by omega)) (.inl g)).reject
    exact (h.origin s (by omega) (by omega) ((h.top (4*a+2) (by omega) (by omega)).mpr (by omega)) (.inr rfl)).reject
  by_cases g:x=4*a+1
  · subst x;exact f.head s
  rintro ⟨p,v⟩
  have :=(h.top _ (by omega) u).mp p
  by_cases t:i=2 ∨ x=4*a+2
  · exact ((h.origin s (by omega) (by omega) p t).flip (by unfold D;omega)).reject ⟨p,v⟩
  exact f.duck s (by omega) u p (.inl ((h.top _ (by omega) (by omega)).mpr (by omega))) ⟨p,v⟩
#print axioms Pocket.late
#print axioms Pocket.highQ
#print axioms Pocket.topA
end Bay
end
end Screen.Coast

import GapPassWide
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

variable (s : Bounds a c k n) (p : Lag a c k n i P)
include s p
theorem Lag.odd (l:3≤t) (u:t<n) (o:t%2=1) : Answer a c P (3*a+t) (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  refine ⟨(p.q _ (by omega)).mpr (by omega),⟨(p.top _ (by omega)).mpr (by omega),by unfold D;omega⟩,
    Narrow.lagOdd (i:=i) (j:=t) s (CrestPass.kept s.toSize p.f (by omega) (by omega))
      (by omega) (by omega) (by omega) l u o ?_ ?_⟩
  · intro z v;unfold duo cut D;rw [p.q _ (by omega)];omega
  intro z;unfold duo cut D
  by_cases v:z<a
  · rw [p.top z v];omega
  by_cases e:z=a
  · rw [e,show 4*a+a=5*a by omega];have :=p.b
    exact iff_of_true ⟨⟨this,by omega⟩,by omega⟩ (by omega)
  apply iff_of_false _ (by omega)
  intro h;have :=p.cap _ h.1.1;omega

theorem Lag.even (l:2≤t) (u:t<n) (o:t%2=0) (e:t≠i) :
    Answer a c P (3*a+t) (3*a+(k+max i t+2)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  refine ⟨(p.q _ (by omega)).mpr e,⟨(p.q _ (by omega)).mpr (by omega),by unfold D;omega⟩,
    GapPass.singleton (g:=min i t) (r:=max i t) s (CrestPass.kept s.toSize p.f (by omega) (by omega))
      (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_⟩
  · intro z v;unfold duo cut D;rw [p.q z v];omega
  intro z j;unfold duo cut D
  by_cases v:z<a
  · rw [p.top z v];omega
  apply iff_of_false _ (by omega)
  intro h;have :=p.cap _ h.1.1;omega

#print axioms Lag.odd
#print axioms Lag.even
end
end Screen.Coast.GapPass

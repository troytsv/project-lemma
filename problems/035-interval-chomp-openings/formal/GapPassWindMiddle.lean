import GapPassWindBase
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000

open CrestPass

open DuoPass.FifthHigh
namespace Wind
variable {h v b d : Nat}

variable {u:Nat} {g:Bool}
variable (s:Bounds a c k n) (p:State a c k n h r P)
include s p

theorem State.lower (b:7≤h) (l:2≤x) (d:x≠3) (u:x<h-1) :
    Answer a c P (3*a+x) (3*a+(h-1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  refine ⟨(p.low _ (by omega)).mpr (by omega),
    ⟨(p.low _ (by omega)).mpr (by omega),by unfold D;omega⟩,
    State.left s p b l d u ⟨(p.f.keep s.toSize (by omega)).keep s.toSize (by omega),?_,?_,?_,?_,?_⟩⟩
  · intro z e;apply Nat.lt_of_not_ge;intro t
    have :=p.cap _ e.1.1 t;have :=e.2;unfold D at this;omega
  · intro j t;unfold duo cut D;rw [p.row _ (by omega) (by omega)];simp <;> omega
  · intro j t;unfold duo cut D;rw [p.low _ t];simp <;> omega
  · intro j l u;unfold duo cut D;rw [p.row _ (by omega) (by omega)];omega
  intro j l u;unfold duo cut D;rw [and_assoc];exact and_congr_right fun _=>by simp <;> omega

theorem State.higher (b:7≤h) (l:5≤x) (u:x<h) :
    Answer a c P (3*a+k+x) (3*a+(r-1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  refine ⟨(p.high _ (by omega) (by omega)).mpr u,
    ⟨(p.low _ (by omega)).mpr (by omega),by unfold D;omega⟩,
    State.right s p b l u ⟨(p.f.keep s.toSize (by omega)).keep s.toSize (by omega),?_,?_,?_,?_,?_⟩⟩
  · intro z e;apply Nat.lt_of_not_ge;intro t
    have :=p.cap _ e.1.1 t;have :=e.2;unfold D at this;omega
  · intro j t;unfold duo cut D;rw [p.row _ (by omega) (by omega)];simp <;> omega
  · intro j t;unfold duo cut D;rw [p.low _ t];simp <;> omega
  · intro j l u;unfold duo cut D;rw [p.row _ (by omega) (by omega)];omega
  intro j l u;unfold duo cut D;rw [and_assoc];exact and_congr_right fun _=>by simp <;> omega

theorem State.edge (b:7≤h) (v:r=h) :
    Answer a c P (2*a+k+r) (3*a+k+4) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  refine ⟨(p.row _ (by omega) (by omega)).mpr (by omega),
    ⟨(p.high _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,
    State.endN s p b v ⟨(p.f.keep s.toSize (by omega)).keep s.toSize (by omega),?_,?_,?_,?_,?_⟩⟩
  · intro z e;apply Nat.lt_of_not_ge;intro t
    have :=p.cap _ e.1.1 t;have :=e.2;unfold D at this;omega
  · intro j t;unfold duo cut D;rw [p.row _ (by omega) (by omega)];simp <;> omega
  · intro j t;unfold duo cut D;rw [p.low _ t];simp <;> omega
  · intro j l u;unfold duo cut D;rw [p.row _ (by omega) (by omega)];omega
  intro j l u;unfold duo cut D;rw [and_assoc]
  exact and_congr_right fun w=>by
    have : j<r:=by
      by_cases g:r<j
      · exact False.elim (p.upper _ g u w)
      have :=(p.high _ l (by omega)).mp w;omega
    simp;omega
#print axioms State.lower
#print axioms State.higher
#print axioms State.edge
end Wind
end
end Screen.Coast.GapPass

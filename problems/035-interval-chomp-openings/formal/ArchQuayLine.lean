import ArchQuayTips
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Quay
open Profile CapeRead Relay
set_option maxHeartbeats 1500000
theorem cross (s : Size a c k n) (o : n%2=1) (w : 2*n≤k+1) (mid : Answer a c P (2*a+k+n) (3*a+n))
    (f : Foundation a c k n) (g : Portable a c k n)
    (h : Room a c b P) (u : 4*a+1<b) (l : 3*a<x) (r : x<4*a) :
    ∃ y, 2*a≤y ∧ y<4*a ∧ Answer a c P x y := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=s.odd
  by_cases t : x=3*a+1
  · rw [t]
    exact ⟨_,by omega,by omega,earlyHigh s g h (by omega) (by omega) (j:=1) (by omega)⟩
  by_cases b₁ : x≤3*a+k-n
  · have d:=initial s o f h (by omega) (j:=x-3*a) (by omega) (by omega)
    rw [show 3*a+(x-3*a)=x by omega] at d
    exact ⟨_,by omega,by omega,d⟩
  by_cases m : x=3*a+n
  · rw [m];exact ⟨_,by omega,by omega,mid.flip (by unfold D;omega)⟩
  by_cases b₂ : x≤3*a+k
  · have d:=late s g h (by omega) (j:=x-3*a) (by omega) (by omega)
    rw [show 3*a+(x-3*a)=x by omega] at d
    exact ⟨_,by omega,by omega,d⟩
  by_cases b₃ : x≤3*a+k+2
  · have d:=earlyHigh s g h (by omega) (by omega) (j:=x-(3*a+k)) (by omega)
    rw [show 3*a+k+(x-(3*a+k))=x by omega] at d
    have z:=d.flip (by unfold D;omega)
    exact ⟨_,by omega,by omega,z⟩
  have d:=high s o (by omega) f g h u (i:=x-(3*a+k)) (by omega) (by omega)
  rw [show 3*a+k+(x-(3*a+k))=x by omega] at d
  exact ⟨_,by omega,by omega,d⟩

theorem shield (s : Size a c k n) (o : n%2=1) (w : 2*n≤k+1) (mid : Answer a c P (2*a+k+n) (3*a+n))
    (f : Foundation a c k n) (g : Portable a c k n) (z : Support a c k n)
    (h : Room a c b P) (u : 4*a+k<b)
    (l : ∀ x, x<3*a → ¬goodAt a c off P x)
    (d : Answer a c P (2*a+1) (3*a)) (r : x≤4*a+k) (e : x≠4*a) :
    ¬goodAt a c off P x := by
  have :=s.big;have :=s.sum;have :=s.offset
  by_cases p : x<3*a
  · exact l x p
  by_cases q : x=3*a
  · rw [q];exact (d.flip (by unfold D;omega)).reject
  by_cases t : x<4*a
  · obtain ⟨_,_,_,v⟩:=cross s o w mid f g h (by omega) (by omega) t
    exact v.reject
  obtain ⟨_,_,_,_,v⟩:=extend s o f z (by omega) h u (i:=x-4*a) (by omega) (by omega)
  rw [show 4*a+(x-4*a)=x by omega] at v
  exact v.reject
#print axioms cross
#print axioms shield
end Quay
end
end Current.Wide.Arch


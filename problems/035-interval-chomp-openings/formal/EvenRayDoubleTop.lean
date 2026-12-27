import EvenRayDouble
namespace Layers.Ray
open Interval
noncomputable section
variable {a c r m i j k x y z l h p q u v d t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

open Blocks

theorem doubleTop (s : Size a c r m) (u : t≤a) (l : a≤x) :
    ¬goodAt a c off (seg (a+t)) x := by
  have := s.am; have := s.m3; have := s.ev; have := s.od; have := s.rm; have := s.mc
  rintro ⟨p,w⟩
  obtain ⟨j,rfl⟩ : ∃ j, x=a+j := ⟨x-a,by omega⟩
  unfold seg at p
  let W := cut a c (seg (a+t)) (a+j)
  have b : bot a W=a-0 := by
    unfold W; rw [intact]
    exact popfull (by intro z _ h; unfold seg; omega)
  have h : ∃ y, y≤r ∧ y≤t ∧ t≤r+y ∧ ((j<y ∧ y%2=1) ∨ (y≤j ∧ y%2=0)) := by
    by_cases k : t≤r
    · exact ⟨0,by omega⟩
    by_cases d : j<r-1
    · exact ⟨r-1,by omega⟩
    exact ⟨r-2,by omega⟩
  obtain ⟨y,q,g,k,d⟩ := h
  have e : W y := by unfold W cut seg D; omega
  have rt : right a r W y=0 := pop0 (by intro z l' h; unfold T W cut seg; omega)
  have le : left a W y%2=0 := by
    rcases d with ⟨lt,oy⟩|⟨ge,ey⟩
    · have : left a W y+1=y-0 := notch (Nat.le_refl 0) (Nat.le_refl y)
        (Nat.zero_le _) lt (by intro z _ t'; unfold T W cut seg D; omega)
      omega
    have : left a W y=y-0 := popfull (by intro z _ t'; unfold T W cut seg D; omega)
    omega
  exact (recursion.mp w).2 ⟨y,e,(testA (P:=W) ((wholeTwo s u).stay (a+j)) q (by omega) e).mpr
    (.inl ⟨by omega,le,by omega⟩)⟩

def middle (a r t x : Nat) :=
  x<a ∧ min t x%2=0 ∧ (t-(r+x))%2=0 ∧ (x≤r ∨ t≤r)

theorem double (s : Size a c r m) (u : t≤a) :
    goodAt a c off (seg (a+t)) x ↔ middle a r t x := by
  unfold middle
  by_cases k : x<a
  · by_cases l : x≤r
    · rw [doubleLow s u l]; omega
    rw [doubleHigh s u (by omega) k]; omega
  exact iff_of_false (doubleTop s u (by omega)) (by omega)

theorem doubleWin (s : Size a c r m) (u : t≤a) :
    ¬Loss a c off (seg (a+t)) := by
  have := s.am; have := s.m3; have := s.ev; have := s.od; have := s.rm
  intro w
  by_cases l : t≤r
  · exact (recursion.mp w).2 ⟨0,(doubleLow s u (by omega)).mpr (by omega)⟩
  exact (recursion.mp w).2 ⟨r,(doubleLow s u (by omega)).mpr (by omega)⟩
#print axioms double

end
end Layers.Ray

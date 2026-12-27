import EvenRayDoubleTop
namespace Layers.Ray
open Interval
noncomputable section
variable {a c r m i j k x y z l h p q u v d t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

open Blocks

theorem short (s : Size a c r m) (u : ∀ z, P z → z<a) :
    Loss a c off P ↔ bot a P%2=0 := by
  have f : Split a c r P := by
    refine ⟨field s (fun _ h => Nat.lt_of_lt_of_le (u _ h) (by omega)) ?_,?_⟩
    · intro z _ h; have := u (a+z) h; omega
    intro z _ h; have := u (a+z) h; omega
  have b : Layers.low a r P=0 := pop0 (by intro z _ _ h; have := u (a+z) h; omega)
  have d : high a r P=0 := pop0 (by intro z _ _ h; have := u (a+z) h; omega)
  rw [loss f,rule,even,odd,b,d]
  omega

theorem firstSeg (s : Size a c r m) (k : t≤a) :
    Loss a c off (seg t) ↔ t%2=0 := by
  have b : bot a (seg t)=t-0 := band (by omega) (by omega) (by intro z _ _; unfold seg; omega)
  rw [short s (by intro z h; unfold seg at h; omega),b]; omega

theorem firstOpen (s : Size a c r m) (k : t≤a) :
    goodAt a c off (seg t) x ↔ x<t ∧ t%2=1 := by
  by_cases h : x<t
  · have b : bot a (seg t)=t-0 := band (by omega) (by omega) (by intro z _ _; unfold seg; omega)
    have e := bd (by omega : x<a) (show seg t x from h) c
    rw [goodAt,and_iff_right (show seg t x from h),short s (by
       intro z j; have u := j.1; unfold seg at u; omega)]
    omega
  exact iff_of_false (fun v => h v.1) (fun v => h v.1)

def menu (a r m t x : Nat) :=
  (t<a ∧ x<t ∧ t%2=1) ∨
  (a≤t ∧ t<2*a ∧ middle a r (t-a) x) ∨
  (2*a≤t ∧ late a r m (t-2*a) x)

theorem before (s : Size a c r m) (v : t<2*a+r) :
    (Loss a c off (seg t) ↔ t<a ∧ t%2=0) ∧
    (∀ x, goodAt a c off (seg t) x ↔ menu a r m t x) := by
  have := s.m3; have := s.am
  by_cases e : t<a
  · refine ⟨(firstSeg s (by omega)).trans (and_iff_right e).symm,?_⟩
    intro x; rw [firstOpen s (by omega),menu]; omega
  by_cases h : t<2*a
  · obtain ⟨b,rfl⟩ : ∃ b, t=a+b := ⟨t-a,by omega⟩
    refine ⟨iff_of_false (doubleWin s (by omega)) (by omega),?_⟩
    intro x; rw [double s (by omega),menu,show a+b-a=b by omega]
    simp only [h,e,Nat.le_add_right,Nat.not_le_of_lt h,false_and,true_and,false_or,or_false]
  obtain ⟨b,rfl⟩ : ∃ b, t=2*a+b := ⟨t-2*a,by omega⟩
  refine ⟨iff_of_false (tripleWin s (by omega)) (by omega),?_⟩
  intro x; rw [triple s (by omega),menu,show 2*a+b-2*a=b by omega]
  simp only [h,e,Nat.le_add_right,false_and,true_and,false_or,and_false]

end
end Layers.Ray

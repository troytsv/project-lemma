import NearLineMiddleProtectedSpineLongB
namespace NearPass.SpineBand
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

def Compat (a c x y : Nat) (P : Board) :=
  duo a c P x y (2*a+k a c+1) → (duo a c P x y (3*a-5) ↔ duo a c P x y (3*a-4))

theorem pack (s : Size a c) (u : Long a c P)
    (l : 2*a+2*(c-1)≤x) (h : x<3*a-3) (p : P x) :
    ∃ y, 2*a+2*(c-1)≤y ∧ y<3*a-3 ∧ P y ∧ y≠x ∧ Compat a c x y P := by
  have := s.width;have := s.offset
  by_cases k' : P (2*a+k a c+1) ∧ P (3*a-5)
  · have d := (u.guard k'.1).mp k'.2
    by_cases t : x=3*a-5 ∨ x=3*a-4
    · obtain ⟨y,m,g,e⟩ : ∃ y, P y ∧ y≠x ∧ (x=3*a-5 ∧ y=3*a-4 ∨ x=3*a-4 ∧ y=3*a-5) := by
        rcases t with t|t
        · exact ⟨_,d,by omega,by omega⟩
        exact ⟨_,k'.2,by omega,by omega⟩
      refine ⟨y,by omega,by omega,m,g,?_⟩
      intro _;rw [duoBefore (by omega) (by omega),duoBefore (by omega) (by omega)];omega
    have even : pop P (2*a+2*(c-1)) (3*a-5)%2=0 := by
      have w := u.even
      rw [Gap.add _ (j:=3*a-5) (by omega) (by omega),popfull (l:=3*a-5) (by
        intro z l h;rcases show z=3*a-5 ∨ z=3*a-4 by omega with rfl|rfl
        · exact k'.2
        exact d)] at w
      omega
    obtain ⟨y,m,g,q,e⟩ := popOther l (by omega) p even
    refine ⟨y,m,by omega,q,e,?_⟩
    intro r;rw [duoSame (by omega) (by omega) (by omega) (by omega),
      duoSame (by omega) (by omega) (by omega) (by omega),u.guard r.1.1]
  obtain ⟨y,m,g,q,e⟩ := popOther l h p u.even
  refine ⟨y,m,g,q,e,?_⟩
  intro r
  exact iff_of_false (fun t=>k' ⟨r.1.1,t.1.1⟩)
    (fun t=>k' ⟨r.1.1,(u.guard r.1.1).mpr t.1.1⟩)

theorem keep (s : Size a c) (u : Long a c P)
    (l : 2*a+(c-2)≤x) (h : 2*a+(c-2)≤y)
    (first : pairs (duo a c P x y) (2*a+(c-2)) (2*a+2*(c-1)))
    (mid : pop (duo a c P x y) (2*a+2*(c-1)) (3*a-3)%2=0)
    (guard : Compat a c x y P)
    (last : duo a c P x y (3*a-2) ↔ duo a c P x y (3*a-1))
    (fourth : pairs (duo a c P x y) (3*a) (3*a+(c-4))) :
    Long a c (duo a c P x y) := by
  have := s.width;have := s.offset
  exact ⟨duoFrame u.toFrame (by omega) (by omega),
    fun i v=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.prefixB i v),
    fun i v=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.prefixC i v),
    fun v=>u.gap v.1.1,first,mid,guard,fun v=>u.noJ v.1.1,last,fourth,fun _ v=>u.roof _ v.1.1⟩

theorem compat (s : Size a c) (u : Long a c P)
    (v : (2*a+(c-2)≤x ∧ x<2*a+2*(c-1) ∧ 2*a+(c-2)≤y ∧ y<2*a+2*(c-1)) ∨
      (3*a-2≤x ∧ 3*a-2≤y)) : Compat a c x y P := by
  have := s.width;have := s.offset
  intro r;rw [duoSame (by omega) (by omega) (by omega) (by omega),
    duoSame (by omega) (by omega) (by omega) (by omega),u.guard r.1.1]

#print axioms pack
end
end NearPass.SpineBand

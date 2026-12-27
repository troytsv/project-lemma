import NearLineMiddlePassFinish
namespace NearPass.Table
open Interval Band
noncomputable section
variable {a c x y i j t : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

open Name Token
variable {n m : Name}


theorem allCases (s : NearRim.Size a c) (v : State a c n P) (u : Smaller a c P)
    (b : Base a c) : Loss a c off P ↔ rule n (tail a P) := by
  have := s.width;have := s.offset
  have m : rule n (tail a P) ↔
      ¬goodAt a c off P (3*a-4) ∧ ¬crossFail a c n P ∧ clearE a c P := by
    rw [b.cap v,crossIff s v u,noTail s v u]
    apply evaluate _ _ _ (v.fits s)
    · simp only [tail,decide_eq_true_eq];omega
    simp only [decide_eq_true_eq]
    intro w d
    subst n
    obtain ⟨z,j,_,p⟩ := popPoint w
    exact v.noP s (fun q => Bool.false_ne_true (v.pin.2.2.2.2.1.mp q)) j p
  constructor
  · intro h
    exact m.mpr ⟨fun q=>(recursion.mp h).2 ⟨_,q⟩,blocked h,fun _ _ q=>(recursion.mp h).2 ⟨_,q⟩⟩
  intro e
  obtain ⟨r,g,t⟩ := m.mp e
  obtain ⟨d,h,k⟩ := noExtra s v u b e g
  apply recursion.mpr
  refine ⟨fun j => j,?_⟩
  rintro ⟨x,p⟩
  have ne : x≠3*a-4 := fun j => r (j ▸ p)
  have nz : x≠3*a-3 := fun j => b.z v (j ▸ p)
  have ny : x≠3*a-2 := fun j => noY v (j ▸ p)
  have nx : x≠3*a-1 := fun j => noX s v u g (j ▸ p)
  have nd : x≠3*a+(c-2) := fun j => d (j ▸ p)
  have nh : x≠4*a-3 := fun j => h (j ▸ p)
  have nk : x≠4*a-2 := fun j => k (j ▸ p)
  have ns : x≠4*a-1 := fun j => v.skip (j ▸ p.1)
  by_cases i : x<3*a-4
  · exact b.begin v e x i p
  by_cases j : x<4*a-3
  · exact b.next v e x (by omega) j nd p
  exact t _ (by omega) p

theorem result (s : NearRim.Size a c) (b : Base a c) (v : State a c n P) :
    Loss a c off P ↔ rule n (tail a P) := by
  induction eq : count P (5*a-1) using Nat.strongRecOn generalizing P n with
  | ind _ ih =>
    exact allCases s v (fun j d=>ih _ (by omega) d rfl) b

#print axioms result

end
end NearPass.Table

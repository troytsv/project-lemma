import EvenRayWindow
namespace Layers.Ray
open Interval
noncomputable section
variable {a c r m i j k x y z l h p q u v d t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

theorem Floor.use (g : Floor a P) (u : x<2*a) (v : y<2*a)
    (z : ∀ i, 2*a≤i → D a c x i ∨ D a c y i) (w : Twin a c allPts x y) :
    Twin a c P x y := by
  have e : duo a c P x y=duo a c allPts x y := by
    funext i; apply propext; unfold duo cut
    constructor
    · rintro ⟨⟨_,d⟩,f⟩; exact ⟨⟨True.intro,d⟩,f⟩
    rintro ⟨⟨_,d⟩,f⟩
    exact ⟨⟨g _ (Nat.lt_of_not_ge fun h => (z _ h).elim d f),d⟩,f⟩
  exact ⟨g _ u,g _ v,w.2.2.1,w.2.2.2.1,by rw [e]; exact w.2.2.2.2⟩

theorem Floor.zero (g : Floor a P) (s : Size a c r m) (l : r≤j) (v : j<a) :
    Twin a c P 0 (a+j) := by
  have := s.am; have := s.m3
  exact g.use (by omega) (by omega) (fun _ u => .inl (.inr (.inr (by omega))))
    ((show Seed a r allPts from fun _ _ _ _ _ => trivial).lowZero s l v)

theorem Floor.steps (g : Floor a P) (s : Size a c r m)
    (l : 1≤i) (u : i<r) (h : i≤m ∨ i%2=1) : Twin a c P i a := by
  have := s.am; have := s.mc; have := s.m3
  exact g.use (by omega) (by omega) (by intro z d; unfold D; omega)
    ((show Seed a r allPts from fun _ _ _ _ _ => trivial).stairs s l u h)

theorem Floor.sweep (g : Floor a P) (s : Size a c r m)
    (u : r<i) (v : i<a) (par : i%2=1)
    (l : i-r≤j) (h : j<r) (w : j≤i-m) : Twin a c P i (a+j) := by
  have := s.am; have := s.mc; have := s.rm
  exact g.use (by omega) (by omega) (by intro z d; unfold D; omega)
    ((show Block a r allPts from fun _ _ => trivial).wing s u v par l h w)

theorem Floor.spine (g : Floor a P) (s : Size a c r m) (u : x<a) (w : goodAt a c off P x) :
    Check m r x := by
  have := s.am; have := s.mc; have := s.m3; have := s.ev; have := s.od; have := s.rm
  by_cases h : x=0
  · subst x; exact False.elim ((g.zero s (Nat.le_refl _) (by omega)).left.block w)
  by_cases k : x≤r
  · by_cases t : x≤m ∨ x%2=1
    · exact False.elim ((g.steps s (by omega) (by omega) t).left.block w)
    exact ⟨by omega,k,by omega⟩
  by_cases j : x%2=1
  · exact False.elim ((g.sweep (j:=x-r) s (by omega) u j (by omega) (by omega) (by omega)).left.block w)
  have twin := g.use (x:=1) (y:=x) (c:=c) (by omega) (by omega)
    (by intro z d; unfold D; omega)
    ((show Seed a r allPts from fun _ _ _ _ _ => trivial).ladder s (by omega) u (by omega))
  exact False.elim (twin.right.block w)

theorem Floor.limb (g : Floor a P) (s : Size a c r m) (l : a≤x) (u : x<2*a)
    (w : goodAt a c off P x) : x=a+r-1 := by
  have := s.am; have := s.mc; have := s.m3; have := s.ev; have := s.od; have := s.rm
  obtain ⟨j,rfl⟩ : ∃ j, x=a+j := ⟨x-a,by omega⟩
  by_cases k : r≤j
  · exact False.elim ((g.zero s k (by omega)).right.block w)
  by_cases h : j=0
  · subst j; exact False.elim ((g.steps (i:=1) s (by omega) (by omega) (by omega)).right.block w)
  by_cases f : j+1=r
  · omega
  have e : ∃ i, r<i ∧ i<a ∧ i%2=1 ∧ i-r≤j ∧ j≤i-m := by
    by_cases d : j+m≤r+1
    · exact ⟨r+1,by omega⟩
    exact ⟨j+m+j%2,by omega⟩
  obtain ⟨i,v,q,t,xj,d⟩ := e
  exact False.elim ((g.sweep s v q t xj (by omega) d).right.block w)

/-- The first candidate high-index obstruction disappears when C_{r-2} is absent. -/
theorem Floor.gate (g : Floor a P) (s : Size a c r m) (missing : ¬P (2*a+r-2)) :
    Twin a c P (a-2) (a+r-1) := by
  have := s.am; have := s.mc; have := s.m3; have := s.ev; have := s.od; have := s.rm
  refine ⟨g _ (by omega),g _ (by omega),by unfold D; omega,by unfold D; omega,?_⟩
  refine filled s (i:=a-2) (j:=r-1) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_
  · rintro z ⟨⟨p,l⟩,d⟩
    have : z≠2*a+r-2 := fun h => missing (h ▸ p)
    unfold D at l d; omega
  · intro z t; unfold duo cut D; rw [and_iff_right (g z (by omega))]; omega
  intro z t; unfold T duo cut D; rw [and_iff_right (g _ (by omega))]; omega

end
end Layers.Ray

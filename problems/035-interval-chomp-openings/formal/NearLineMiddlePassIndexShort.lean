import NearLineMiddlePassIndexPlain
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

open Anchor

theorem bridge (s : Size a c) (g : i≤a-6) (x6 : Law a c i 6)
    (x12 : Law a c i 12) : Law a c i 30 := by
  have := s.width;have := s.offset
  apply solve s rfl (by intro h;contradiction) (by decide)
    (fun h n=>False.elim (n (h.stamp.has .o rfl))) (by intro P f t;omega)
  intro P f
  have b := f.dropP (m:=28) s .y rfl rfl rfl rfl (by decide) x12
  have d := f.dropP (m:=22) s .o rfl rfl rfl rfl (by decide) x6
  exact ⟨absent f .z rfl,refute b.1,f.rejectX s rfl rfl,refute d.1,refute b.2⟩

theorem noY (s : Size a c) (g : i≤a-6) (u : k a c<i) (x5 : Law a c i 5)
    (x12 : Law a c i 12) : Law a c i 29 := by
  have := s.width;have := s.offset
  apply solve s rfl (fun _=>u) (by decide)
    (fun h n=>False.elim (n (h.stamp.has .o rfl))) (by intro P f t;omega)
  intro P f
  have b := f.dropP (m:=28) s .z rfl rfl rfl rfl (by decide) x12
  have d := f.dropP (m:=21) s .o rfl rfl rfl rfl (by decide) x5
  exact ⟨refute b.1,absent f .y rfl,f.rejectX s rfl rfl,refute d.1,refute b.2⟩

theorem noO (s : Size a c) (pr : Pen.Law a c) (g : i≤a-6) (u : k a c<i)
    (x6 : Law a c i 6) (c1 : ∀ {P}, Face a c i 23 P → Quiet a c P (2*a+1)) :
    Law a c i 23 := by
  have := s.width;have := s.offset
  apply solve s rfl (fun _=>u) (by decide)
    (fun h _=>c1 h) (by intro P f t;omega)
  intro P f
  have b := f.dropP (m:=22) s .z rfl rfl rfl rfl (by decide) x6
  have y := f.two (m:=22) s .z .y rfl rfl rfl rfl (by decide) rfl (by simp [atPoint]) (by simp [atPoint]) (viaX s pr g)
  have x := f.two (m:=22) s .z .x rfl rfl rfl rfl (by decide) rfl (by simp [atPoint]) (by simp [atPoint]) (viaY s pr g)
  exact ⟨refute b.1,refute y.2,refute x.2,absent f .o rfl,refute b.2⟩

#print axioms noO
#print axioms noY
#print axioms bridge

end
end NearPass.Index

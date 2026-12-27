import NearLineMiddlePassIndexShort
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

open Anchor

structure Peak (a c : Nat) : Prop where
  plain : VoidLaw a c (a-4) 0
  zx : VoidLaw a c (a-4) 5
  yx : VoidLaw a c (a-4) 6
  x0 : VoidLaw a c (a-4) 12
  all : VoidLaw a c (a-4) 15
  xT : Law a c (a-4) 4
  yT : Law a c (a-4) 2
  zxo : Law a c (a-4) 13
  yxo : Law a c (a-4) 14
  zyx : Law a c (a-4) 7

theorem peak16 (s : Size a c) (pr : Pen.Law a c) (k : Peak a c) :
    Law a c (a-4) 16 := by
  apply solve s rfl (by intro h;contradiction) (by decide) (fun h _=>h.c1 s pr rfl)
    (fun f _=>refute (f.dropTop s rfl rfl k.plain).2)
  intro P f
  exact ⟨absent f .z rfl,absent f .y rfl,absent f .x rfl,absent f .o rfl,
    refute (f.dropTop s rfl rfl k.plain).1⟩

theorem peak19 (s : Size a c) (pr : Pen.Law a c) (k : Peak a c)
    (r : ∀ {P}, Face a c (a-4) 19 P → pair a c P (2*a+1) (4*a-5)) :
    Law a c (a-4) 19 := by
  have := s.width;have := s.offset
  apply solve s rfl (by unfold NearPass.k;omega) (by decide)
    (fun h _=>refute (r h).1) (fun h _=>refute (r h).2)
  intro P f
  have b := f.dropP (m:=18) s .z rfl rfl rfl rfl (by decide) k.yT
  have y := f.two (m:=18) s .z .y rfl rfl rfl rfl (by decide) rfl (by simp [atPoint]) (by simp [atPoint]) (peak16 s pr k)
  exact ⟨refute b.1,refute y.2,absent f .x rfl,absent f .o rfl,refute b.2⟩

theorem peak21 (s : Size a c) (pr : Pen.Law a c) (k : Peak a c)
    (r : ∀ {P}, Face a c (a-4) 21 P → Quiet a c P (2*a+1)) :
    Law a c (a-4) 21 := by
  have := s.width;have := s.offset
  apply solve s rfl (by unfold NearPass.k;omega) (by decide)
    (fun h _=>r h) (fun f _=>refute (f.dropTop s rfl rfl k.zx).2)
  intro P f
  have b := f.two (m:=20) s .z .x rfl rfl rfl rfl (by decide) rfl (by simp [atPoint]) (by simp [atPoint]) (peak16 s pr k)
  exact ⟨refute b.1,absent f .y rfl,refute b.2,absent f .o rfl,refute (f.dropTop s rfl rfl k.zx).1⟩

theorem peak22 (s : Size a c) (pr : Pen.Law a c) (k : Peak a c) :
    Law a c (a-4) 22 := by
  apply solve s rfl (by intro h;contradiction) (by decide)
    (fun f _=>f.c1 s pr rfl) (fun f _=>refute (f.dropTop s rfl rfl k.yx).2)
  intro P f
  have b := f.two (m:=20) s .y .x rfl rfl rfl rfl (by decide) rfl (by simp [atPoint]) (by simp [atPoint]) (peak16 s pr k)
  exact ⟨absent f .z rfl,refute b.1,refute b.2,absent f .o rfl,refute (f.dropTop s rfl rfl k.yx).1⟩

theorem peak28 (s : Size a c) (k : Peak a c) : Law a c (a-4) 28 := by
  apply solve s rfl (by intro h;contradiction) (by decide)
    (fun h n=>False.elim (n (h.stamp.has .o rfl))) (fun f _=>refute (f.dropTop s rfl rfl k.x0).2)
  intro P f
  have b := f.dropP (m:=20) s .o rfl rfl rfl rfl (by decide) k.xT
  exact ⟨absent f .z rfl,absent f .y rfl,f.rejectX s rfl rfl,refute b.1,refute b.2⟩

theorem peak31 (s : Size a c) (k : Peak a c) : Law a c (a-4) 31 := by
  have := s.width;have := s.offset
  apply solve s rfl (by unfold NearPass.k;omega) (by decide)
    (fun h n=>False.elim (n (h.stamp.has .o rfl))) (fun f _=>refute (f.dropTop s rfl rfl k.all).2)
  intro P f
  have b := f.dropP (m:=23) s .o rfl rfl rfl rfl (by decide) k.zyx
  have z := f.dropP (m:=30) s .z rfl rfl rfl rfl (by decide) k.yxo
  have y := f.dropP (m:=29) s .y rfl rfl rfl rfl (by decide) k.zxo
  exact ⟨refute z.1,refute y.1,f.rejectX s rfl rfl,refute b.1,refute b.2⟩

#print axioms peak31
#print axioms peak21

end
end NearPass.Index

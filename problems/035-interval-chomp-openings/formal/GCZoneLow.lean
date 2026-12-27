import GCZoneD
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Seal.localZero (g : F a c r d m s) (f : Seal a c d m P) (e : d≠2*m) :
    win a c d m (cut a c P (2*a)) (a+(d-1)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have w := f.low g
  have t : Stock a c d m (cut a c P (2*a)) :=
    ⟨w.front.cutAt (by omega),fun y h=>(skipC (by omega) h).mpr (w.full y h),?_⟩
  · rw [standardWindow g t e (by omega) (by omega) (.inl (by omega)),
      bit0 (fun y=>y.2 (.inl rfl)),show min (d-1) d=d-1 by omega]
    unfold cs ds
    rw [pop0 (l:=d-1) (r:=d-1) (by intro; omega),
        pop0 (P:=E3 a (cut a c P (2*a))) (by
          intro z l h p; exact p.2 (by unfold D; omega))]
    decide
  intro y h z
  exact ⟨w.stock _ h z,by unfold D; omega⟩

theorem Seal.guardC (g : F a c r d m s) (f : Seal a c d m P) (u : j<d) :
    ¬lost a c d m (cut a c P (2*a+j)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have w := f.low g
  by_cases p : 1≤j
  · exact (coverPoint g w.front (k:=d) (fun i h=>w.full _ (by omega))
      (fun i l h=>w.stock _ h (.inl l)) (by omega) (by omega) (by omega) p u).blocks
  rw [show j=0 by omega,Nat.add_zero]
  by_cases e : d=2*m
  · exact (edgeGuard g e (w.ready g) (fun i h=>w.stock i (by omega) (.inr e))).blocks
  exact fun v=>(recursion.mp v).2 ⟨_,f.localZero g e⟩
end
end EvenG

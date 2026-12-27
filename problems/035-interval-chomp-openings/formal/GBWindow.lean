import GBClear
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}
theorem edgeWindow (g : FieldG a c r d m s) (k : Stock a c d m P)
    (e : d=2*m) (v : d+2≤m+i) (u : i<r) (z : i%2=1 ∨ d<i) :
    win a c d m P (a+i) ↔
    (cs a P (min i d) i + ds a P (i-m) (min i d))%2=0 ∧
    ds a P (max (i-m) (min i d)) i%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have f := k.hit g v u z
  rw [win,goodAt,and_iff_right (show P (a+i) from k.full i (by omega)),
    (fixedZero g u e).loss f ⟨_,f.toPost.size⟩,tallySpan _ (by omega),tallySpan _ (by omega),Gap.add _ (j:=3*a) (by omega) (by omega)]
  unfold cs ds C E3
  rw [←offsetPop,←offsetPop,←offsetPop,
    Gap.intervalPop P (cut a c P (a+i)) (show 2*a+min i d≤2*a+min i d by omega)
      (show 2*a+i≤3*a by omega) (by
        intro y l h; exact and_congr_right fun _=>by unfold D; omega),
    Gap.intervalPop P (cut a c P (a+i)) (show 3*a≤3*a+(i-m) by omega)
      (show 3*a+min i d≤3*a+min i d by omega) (by
        intro y l h; exact and_congr_right fun _=>by unfold D; omega),
    Gap.intervalPop P (cut a c P (a+i)) (show 3*a+min i d≤3*a+max (i-m) (min i d) by omega)
      (show 3*a+i≤3*a+i by omega) (by
        intro y l h; exact and_congr_right fun _=>by unfold D; omega)]


theorem standardWindow (g : F a c r d m s) (k : Stock a c d m P)
    (e : d≠2*m) (v : d+2≤m+i) (u : i<r) (z : i%2=1 ∨ d<i) :
    win a c d m P (a+i) ↔
    (bit P (2*a)+cs a P (min i d) i)%2=0 ∧ ds a P (i-m) i%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have f := k.hit g v u z
  have y : bit (cut a c P (a+i)) (2*a)=bit P (2*a) := by
    have j : cut a c P (a+i) (2*a) ↔ P (2*a) := ⟨fun t=>t.1, fun t=>⟨t,by unfold D; omega⟩⟩
    by_cases s : P (2*a)
    · exact (bit1 (j.mpr s)).trans (bit1 s).symm
    exact (bit0 (mt j.mp s)).trans (bit0 s).symm
  rw [win,goodAt,and_iff_right (show P (a+i) from k.full i (by omega)),
    (freeZero g u e).loss f ⟨_,f.toPost.size⟩,tallyFree g (by omega),tallySpan _ (by omega),y]
  unfold cs ds C E3
  rw [←offsetPop,←offsetPop,
    Gap.intervalPop P (cut a c P (a+i)) (show 2*a+min i d≤2*a+min i d by omega)
      (show 2*a+i≤3*a by omega) (by
        intro y l h; exact and_congr_right fun _=>by unfold D; omega),
    Gap.intervalPop P (cut a c P (a+i)) (show 3*a≤3*a+(i-m) by omega)
      (show 3*a+i≤3*a+i by omega) (by
        intro y l h; exact and_congr_right fun _=>by unfold D; omega)]

end
end EvenG

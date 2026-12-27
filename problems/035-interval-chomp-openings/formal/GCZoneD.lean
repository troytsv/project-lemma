import GCZone
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem lowB (g : FieldG a c r d m s) (k : Stock a c d m P) (e : d=2*m)
    (l : d+2≤m+i) (h : i<d) (o : i%2=1) :
    win a c d m P (a+i) ↔ ds a P (i-m) i%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  rw [edgeWindow g k e l (by omega) (.inl o),show min i d=i by omega,
    show max (i-m) i=i by omega,show cs a P i i=0 from pop0 (by intro; omega),
    Nat.zero_add,show ds a P i i=0 from pop0 (by intro; omega),and_iff_left (by decide)]

theorem Seal.lowFails (g : F a c r d m s) (f : Seal a c d m P)
    (h : i≤d) : ¬win a c d m P (a+i) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  intro w
  have v := (EvenG.listB g (f.low g) (by omega)).mp w
  have := v.1; have := v.2.2.1
  by_cases e : d=2*m
  · have t := (lowB g (f.low g) e (by omega) (by omega) (by omega)).mp w
    unfold ds at t; rw [popfull (fun j l h=>f.earlyW g e j (by omega) (by omega))] at t; omega
  have y := ((standardWindow g (f.low g) e v.1 v.2.1 v.2.2.1).mp w).1
  have b : P (2*a) := by simpa only [C, Nat.add_zero] using f.base g
  rw [bit1 b,show min i d=i by omega,show cs a P i i=0 from pop0 (by intro; omega)] at y
  omega

theorem Seal.lowHit (g : F a c r d m s) (f : Seal a c d m P) (e : d=2*m)
    (l : 2≤j) (h : j<d-1) :
    ∃ i, i<a ∧ win a c d m (cut a c P (3*a+j)) (a+i) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  let i := max (m+2) (j+1+j%2)
  have b : d+2≤m+i ∧ i<d ∧ i%2=1 ∧ i-m≤j ∧ j<i := by unfold i; omega
  have w := f.low g
  have t : Stock a c d m (cut a c P (3*a+j)) :=
    ⟨w.front.cutAt (by omega),fun y h=>(skipC (by omega) h).mpr (w.full y h),
      fun y h z=>(before (by omega)).mpr (w.stock y h z)⟩
  refine ⟨i,by omega,(lowB g t e (by omega) (by omega) (by omega)).mpr ?_⟩
  have y : ds a (cut a c P (3*a+j)) (i-m) i+1=ds a P (i-m) i := by
    apply popDrop (by omega) (by omega) (f.earlyW g e j l h)
    intro z _ v; exact and_congr_right fun _=>by unfold D; omega
  unfold ds at *
  rw [popfull (P:=E3 a P) (fun z u t=>f.earlyW g e z (by omega) (by omega))] at y; omega
end
end EvenG

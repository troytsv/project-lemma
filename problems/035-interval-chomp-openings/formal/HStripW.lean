import HStrip
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

theorem lowBTest (g : FieldG a c r d m s) (k : AllB a c d s P)
    (l : d≤m+i) (h : i<s) (o : i%2=1) :
    goodAt a c (triple a) P (a+i) ↔ ds a P (i-m) i%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  rw [testWindow g k l (by omega) (.inl o),show min i s=i by omega,
    show max (i-m) i=i by omega,show cs a P i i=0 from pop0 (by intro; omega),
    Nat.zero_add,show ds a P i i=0 from pop0 (by intro; omega),and_iff_left (by decide)]

theorem Held.lowFails (g : FieldG a c r d m s) (f : Held a c d m s P)
    (h : i≤s) : ¬goodAt a c (triple a) P (a+i) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  intro w
  have v := (listB g (f.bottom g) (by omega)).mp w
  have := v.1; have := v.2.2.1
  have e := (lowBTest g (f.bottom g) (by omega) (by omega) (by omega)).mp w
  unfold ds at e; rw [popfull (fun j l h=>f.earlyW g j (by omega) (by omega))] at e; omega

theorem Held.lowHit (g : FieldG a c r d m s) (f : Held a c d m s P)
    (l : d-2*m≤j) (h : j<s-1) :
    ∃ i, i<a ∧ goodAt a c (triple a) (cut a c P (3*a+j)) (a+i) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  let i := max (d-m) (j+1+j%2)
  have b : d≤m+i ∧ i<s ∧ i%2=1 ∧ i-m≤j ∧ j<i := by unfold i; omega
  have w := f.bottom g
  have t : AllB a c d s (cut a c P (3*a+j)) :=
    ⟨w.front.cutAt (by omega),fun y h=>(skipC (by omega) h).mpr (w.full y h),
      fun y u=>(before (by omega)).mpr (w.strip y u)⟩
  refine ⟨i,by omega,(lowBTest g t (by omega) (by omega) (by omega)).mpr ?_⟩
  have e : ds a (cut a c P (3*a+j)) (i-m) i+1=ds a P (i-m) i := by
    apply popDrop (by omega) (by omega) (f.earlyW g j l h)
    intro z _ v; exact and_congr_right fun _=>by unfold D; omega
  unfold ds at *
  rw [popfull (P:=E3 a P) (fun z u t=>f.earlyW g z (by omega) (by omega))] at e; omega

end
end EvenH

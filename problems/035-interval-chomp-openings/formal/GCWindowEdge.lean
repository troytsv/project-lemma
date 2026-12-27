import GCWindow
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem bitJ (g : F a c r d m s) :
    bit (E3 a P) (d-1)=J a (shore a d m P) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have e : shore a d m P (a-1) ↔ E3 a P (d-1) := by
    unfold shore slide E3
    rw [and_iff_right (show coast a d m (a-1) from .inr ⟨by omega,.inr (.inr (by omega))⟩),
      show 2*a+d+(a-1)=3*a+(d-1) by omega]
  unfold J
  by_cases w : E3 a P (d-1)
  · rw [bit1 w,bit1 (e.mpr w)]
  rw [bit0 w,bit0 (mt e.mp w)]

theorem Seal.prev (g : F a c r d m s) (f : Seal a c d m P) (e : d=2*m)
    (l : 0<t) (u : t<m) :
    ds a P (d+t-m) d = (m-t-1)+J a (shore a d m P) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  unfold ds
  rw [Gap.add _ (j:=d-1) (by omega) (by omega),
    popfull (fun j v h=>f.earlyW g e _ (by omega) h),
    show d-1-(d+t-m)=m-t-1 by omega,←bitJ g]
  congr 1
  have v := bitPop (E3 a P) (d-1)
  rw [show d-1+1=d by omega] at v; exact v

theorem Seal.high (g : F a c r d m s) (f : Seal a c d m P) (l : 1≤t) (h : t<m) :
    win a c d m P (a+(d+t)) ↔
    (if d=2*m then shallow a m (shore a d m P) t else deep a m (shore a d m P) t) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  split
  · rename_i e
    rw [edgeWindow g (f.low g) e (by omega) (by omega) (.inr (by omega)),
      show min (d+t) d=d by omega,show max (d+t-m) d=d+0 by omega,
      dHigh g,f.prev g e l h,f.head g h,shallow]
    omega
  rename_i e
  have b : P (2*a) := by simpa only [C, Nat.add_zero] using f.base g
  rw [standardWindow g (f.low g) e (by omega) (by omega) (.inr (by omega)),
    show min (d+t) d=d by omega,bit1 b,dFree g e l,f.head g h,deep]
  omega
end
end EvenG

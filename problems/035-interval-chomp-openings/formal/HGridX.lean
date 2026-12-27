import HFlags
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

/-- z=0 retains W₀, z=1 omits it. -/
def wind (a m i z : Nat) (P : Board) :=
  ∀ j, j≤m → (P (a+j) ↔ z≤j ∧ j<i)

theorem windCut (g : FieldG a c r d m s) (f : Crown a c d m P) (h : i<m)
    (z0 : z≤1) (v : P a ↔ z=0) :
    wind a m i z (cut a c P i) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  intro j l
  have w : P (a+j) ↔ z≤j := by
    by_cases u : j=0
    · subst j; rw [Nat.add_zero,v]; omega
    exact iff_of_true (f.band _ (by omega) l) (by omega)
  rw [cut,w]; unfold D; omega

theorem wind.shrink (g : FieldG a c r d m s) (v : wind a m i z P) (h : j<m) :
    wind a m (min i j) z (cut a c P j) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  intro y l; rw [cut,v _ l]; unfold D; omega

theorem wind.same (_g : FieldG a c r d m s) (v : wind a m i z P)
    (h : m<x) (n : x<a ∨ a+m<x) :
    wind a m i z (cut a c P x) := by
  intro j l; rw [cut,v _ l,and_iff_left (by unfold D; omega)]

theorem wind.sum (v : wind a m i z P) (h : t≤m+1) :
    Wn a P 0 t=min i t-z := by
  unfold Wn; rw [offsetPop,Gap.intervalPop (fun _=>True) _ (b:=z) (d:=min i t)
    (by omega) (by omega) ?_,popfull (by intros; trivial)]
  intro y _ u; rw [v y (by omega),true_and]; omega

theorem wind.tail (v : wind a m i z P) (z0 : z≤1) (h : i<m) :
    Wn a P 1 (m+1)=i-1 := by
  unfold Wn; rw [offsetPop,Gap.intervalPop (fun _=>True) _ (b:=1) (d:=i)
    (by omega) (by omega) ?_,popfull (by intros; trivial)]
  intro y l u; rw [v y (by omega),true_and]; omega

theorem cutX (g : FieldG a c r d m s) (h : i<t) (u : t≤m) (p : P i) :
    Xn (cut a c P i) t+1=Xn P t := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  exact popDrop (Nat.zero_le _) h p (fun _ _ l=>hkeep (by omega) (by omega))

theorem keepX (v : t≤x) : Xn (cut a c P x) t=Xn P t :=
  popEq (fun _ _ h=>before (by omega))

theorem dropW (g : FieldG a c r d m s) (v : a+l≤x) (u : x<a+t) (h : t≤m+1)
    (p : P x) : Wn a (cut a c P x) l t+1=Wn a P l t := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  apply popDrop v u p; intro y k w; exact and_congr_right fun _=>by unfold D; omega

theorem nextW (g : FieldG a c r d m s) (l : t≤m)
    (v : x=a-1) : Wn a (cut a c P x) 0 t=Wn a P 0 t := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  apply popEq; intro y k w; exact and_iff_left (by unfold D; omega)

end
end EvenH

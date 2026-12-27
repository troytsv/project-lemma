import ICalmLow
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Near.hole (g : Zone a c r d m s) (b : Near a c r d s P)
    (l : s<i) (h : i<r) : Near a c r d s (cut a c P (a+i)) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  exact ⟨⟨b.front.cutAt (by omega),fun _ v w=>⟨b.side _ v w,by unfold D; omega⟩,
    (before (by omega)).mpr b.fixed⟩,
    fun _ v=>(before (by omega)).mpr (b.west _ v),
    fun _ u v=>⟨b.saved _ u v,by unfold D; omega⟩⟩

structure Rift (a c r d s i : Nat) (P : Board) : Prop extends Near a c r d s P where
  large : s<i
  small : i<r
  pin : P (2*a)
  mark : ∀ j, s<j → j<r → (T a P j ↔ j≠i)

theorem Calm.hit (g : Zone a c r d m s) (f : Calm a c d s P)
    (l : s<i) (h : i<r) : Rift a c r d s i (cut a c P (a+i)) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  refine ⟨(f.near g).hole g l h,l,h,⟨f.pin g,by unfold D; omega⟩,?_⟩
  intro j _ u; rw [topMove (by omega) (by omega),and_iff_right (f.all g (by omega))]

theorem Rift.cost (_g : Zone a c r d m s) (b : Rift a c r d s i P) :
    hcount a r s P+1=r-(s+1) := by
  have v := popDrop (l:=s+1) (r:=r) (x:=i) (P:=allPts) (Q:=T a P)
    b.large b.small trivial (fun j l h=>by rw [b.mark j l h,and_iff_right (show allPts j from trivial)])
  rw [popfull (P:=allPts) (by intros; trivial)] at v
  exact v

theorem Rift.stop (g : Zone a c r d m s) (b : Rift a c r d s i P) :
    weak a c s P ↔ ds a P (s-1-m) (s-1)%2=0 := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  have k := b.cost g
  constructor
  · rintro ⟨t,h,p⟩
    have q := (b.smallTest g h).mp p
    unfold smallTest at q; rw [bit1 b.pin] at q
    have z : t=s-1 := by split at q <;> omega
    subst t; exact q.2.2.2.2
  intro v
  refine ⟨s-1,by omega,(b.smallTest g (by omega)).mpr ?_⟩
  unfold smallTest; rw [bit1 b.pin,ite_eq_left rfl]; omega

theorem Rift.ceiling (g : Zone a c r d m s) (b : Rift a c r d s i P) (z) (p : P z) :
    z<2*a+i ∨ 3*a+(i-m)≤z ∧ z<3*a+i := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  have := b.large; have := b.small
  have q : ¬D a c (a+i) z := fun h=>(b.mark i b.large b.small).mp
    (b.front.2.2 _ p _ (.inr (by omega)) h) rfl
  unfold D at q; omega

end
end Isle

import ILowList
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

abbrev Calm (a c d s : Nat) := Frozen a c (hole d (a-1)) (2*a+s) (hole s (a-3))

theorem Calm.all (g : Zone a c r d m s) (f : Calm a c d s P) (h : j<a) :
    T a P j := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  exact f.1.2.1 _ (by omega) (.inr (by omega))

theorem Calm.pin (g : Zone a c r d m s) (f : Calm a c d s P) : P (2*a) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  exact f.1.2.1 _ (by omega) (.inr (by omega))

theorem Calm.near (g : Zone a c r d m s) (f : Calm a c d s P) : Near a c r d s P := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  exact ⟨⟨⟨f.1.1,fun _ _=>f.1.2.1 _ (by omega),f.1.2.2⟩,
    fun _ _ h=>f.all g h,f.all g (j:=0) (by omega)⟩,fun _ _=>f.all g (by omega),
      fun _ _ _=>f.1.2.1 _ (by omega) (.inr (by omega))⟩

theorem Calm.still (g : Zone a c r d m s) (f : Calm a c d s P)
    (l : d-2*m≤j) (h : j<s-3) : E3 a P j := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  refine f.2 _ (.inr (by omega)) ?_
  rintro ⟨i,t,e⟩; unfold hole at t; omega

theorem Calm.h (g : Zone a c r d m s) (f : Calm a c d s P) :
    hcount a r s P=r-(s+1) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  exact popfull (fun _ _ u=>f.all g (by omega))

theorem Calm.safe (g : Zone a c r d m s) (f : Calm a c d s P) :
    ¬weak a c s P := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  rintro ⟨t,h,w⟩
  have v := ((f.near g).smallTest g h).mp w
  unfold smallTest at v
  rw [bit1 (f.pin g),f.h g] at v
  have b : t<s-1 := by split at v <;> omega
  have k := v.2.2.2.2; unfold ds at k
  rw [popfull (fun _ l u=>f.still g (by omega) (by omega))] at k; omega
end
end Isle

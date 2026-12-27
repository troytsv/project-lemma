import IChoice
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

structure Zone (a c r d m s : Nat) : Prop extends Shape a c r d m where
  band : s+2=d

theorem zone (p : EvenCut.Size a c) :
    Zone a c (a+1-c) (a+6-2*c) (c-1) (a+4-2*c) :=
  ⟨shape p,by have := p.wide; have := p.offset; omega⟩

structure Near (a c r d s : Nat) (P : Board) : Prop extends Anchored a c r d P where
  west : ∀ j, j≤s → T a P j
  saved : ∀ j, 1≤j → j<s → C a P j

theorem Anchored.plain (g : Zone a c r d m s) (f : Anchored a c r d P)
    (b : ∀ j, j<m → T a P j) (h : i<a) :
    win a c P i ↔ m≤i ∧ i<d ∧ bs a P 0 i%2=0 ∧ cs a P (i-m) i%2=0 := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  rw [f.rule g.toShape h,ruleA,or_iff_right]
  rintro ⟨_,q,v⟩
  unfold short bs at v
  rw [popfull (fun _ _ u=>b _ (by omega))] at v; omega

theorem Near.shut (g : Zone a c r d m s) (f : Near a c r d s P) :
    ¬underA a c P := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  rintro ⟨i,h,w⟩
  obtain ⟨l,u,b,v⟩ := (f.plain g (fun j _=>f.west j (by omega)) h).mp w
  unfold bs at b; rw [popfull (fun _ _ y=>f.west _ (by omega))] at b
  unfold cs at v; rw [popfull (fun _ j y=>f.saved _ (by omega) (by omega))] at v; omega

theorem Near.down (g : Zone a c r d m s) (f : Near a c r d s P) (l : 2*a+s≤x) :
    Near a c r d s (cut a c P x) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  exact ⟨⟨f.front.cutAt (by omega),fun j t u=>(before (by omega)).mpr (f.side j t u),
    (before (by omega)).mpr f.fixed⟩,fun j h=>(before (by omega)).mpr (f.west _ h),
    fun j p q=>(before (by omega)).mpr (f.saved _ p q)⟩

theorem Near.fixedC (g : Zone a c r d m s) (f : Near a c r d s P)
    (l : 1≤j) (u : j<s) : underA a c (cut a c P (2*a+j)) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  let i := max (m+1) (j+1+(j+1)%2)
  have p : i≤s ∧ j<i ∧ i-m≤j ∧ i%2=0 ∧ m+1≤i := by unfold i; omega
  have v : cs a (cut a c P (2*a+j)) (i-m) i + 1=cs a P (i-m) i :=
    popDrop (by omega) (by omega) (f.saved _ l u)
      (fun _ _ _=>and_congr_right fun _=>by unfold D; omega)
  refine ⟨i,by omega,(Ready.late g.toShape (f.front.cutAt (by omega)) (by omega) (by omega)).mpr ⟨?_,?_⟩⟩
  · unfold bs; rw [popfull (fun _ _ y=>(skipC (by omega) (by omega)).mpr (f.west _ (by omega)))]; omega
  unfold cs at *; rw [popfull (P:=C a P) (fun _ j' y=>f.saved _ (by omega) (by omega))] at v; omega

end
end Isle

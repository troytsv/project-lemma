import HFull
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

def E3 (a : Nat) (P : Board) (j : Nat) := P (3*a+j)
def ds (a : Nat) (P : Board) (l u : Nat) := pop (E3 a P) l u

/-- A single missing B, and the exact support restrictions it forces. -/
structure Post (a c d m i : Nat) (P : Board) : Prop where
  front : Ready a c d P
  atB : ∀ j, j<a → (T a P j ↔ j≠i)
  roof : ∀ z, 2*a≤z → P z → z<2*a+i ∨ 3*a+(i-m)≤z ∧ z<3*a+i

theorem Post.stay (p : Post a c d m i P) (l : 2*a≤x) :
    Post a c d m i (cut a c P x) :=
  ⟨p.front.cutAt (by omega),fun j h=>(skipC l h).trans (p.atB _ h),
    fun y b t=> p.roof _ b t.1⟩

theorem Post.size (p : Post a c d m i P) (z) (q : P z) : z<3*a+i := by
  by_cases v : 2*a≤z
  · have := p.roof _ v q; omega
  omega

theorem Post.count (p : Post a c d m i P) (u : x≤a) :
    bs a P 0 x=if i<x then x-1 else x := by
  split
  next l =>
    have v := popDrop (P:=fun _=>True) (Q:=T a P) (Nat.zero_le _) l True.intro (by
      intro j _ h; rw [true_and,p.atB j (by omega)])
    rw [popfull (P:=fun _=>True) (by intros; trivial)] at v
    unfold bs; omega
  next h =>
    unfold bs; rw [popfull (fun j _ t=>(p.atB _ (by omega)).mpr (by omega))]; omega

theorem Post.top (p : Post a c d m i P) (u : i<r) (l : r≤j) (h : j<a) : T a P j :=
  (p.atB j h).mpr (by omega)

theorem Post.bound (p : Post a c d m i P) (h : j<a) (v : C a P j) : j<i := by
  have := p.roof (2*a+j) (by omega) v; omega

theorem Post.nextB (g : FieldG a c r d m s) (p : Post a c d m i P)
    (l : m≤i) (u : i<r) (h : j<a) (q : T a P j) :
    Hwin a c (cut a c P (a+j)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  by_cases b : j=0 ∨ r≤j
  · exact fixB g p.front (fun _ => p.top u) h b
  have f := p.front.cutAt (Nat.le_add_right a j)
  have ne := (p.atB j h).mp q
  refine atY g f ((topMove h (by omega)).mpr ⟨(p.atB _ (by omega)).mpr (by omega),by omega⟩)
    (fun k e v=>(topMove h v).mpr ⟨p.top u e v,by omega⟩) ?_ ?_
  · have v := popDrop (Q:=T a (cut a c P (a+j))) (Nat.zero_le _)
      (show j<a-2 by omega) q (fun t _ w=>topMove h (by omega))
    have t := p.count (x:=a-2) (by omega)
    rw [ite_eq_left (show i<a-2 by omega)] at t
    unfold bs at *; omega
  unfold cs
  rw [pop0 (by
    intro y e v z
    have := p.bound (j:=y) (by omega) z.1
    have := z.2; unfold D at this; omega)]

theorem post (g : FieldG a c r d m s) (k : AllB a c d s P) (l : m≤i) (u : i<r) :
    Post a c d m i (cut a c P (a+i)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨k.front.cutAt (by omega),?_,?_⟩
  · intro j h; rw [topMove (by omega) h,and_iff_right (k.full j h)]
  intro z b p; have := p.2; unfold D at this; omega

end
end EvenH

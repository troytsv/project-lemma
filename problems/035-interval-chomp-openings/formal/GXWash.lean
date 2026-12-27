import GXBase
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Wash.leadCount (g : F a c r d m s) (b : Wash a c r d m i P) (_h : t<m) :
    lead m P t+(if i<t then 1 else 0)=t := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have hi := b.limit
  unfold lead
  split
  · have v := popDrop (l:=0) (r:=min t (m-2)) (x:=i) (P:=allPts) (Q:=P) (by omega)
      (by omega) trivial (by
        intro j _ w; rw [b.head j (by omega),and_iff_right (show allPts j from trivial)])
    rw [popfull (P:=allPts) (by intros; trivial)] at v; omega
  rw [popfull (fun z _ v=>(b.head z (by omega)).mpr (by omega))]; omega

theorem Wash.lower (g : F a c r d m s) (b : Wash a c r d m i P)
    (l : 1≤t) (h : t<m) (v : i≠0 ∨ 2≤t) {z : Nat}
    (u : a+t-m≤z) (w : z<a+t) : P z ↔ z<a+i := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have hi := b.limit
  exact ⟨fun p=>by have := b.cap z p; omega,fun p=>b.full z
    (by unfold shelf; split <;> omega) p⟩

theorem Wash.lowerCount (g : F a c r d m s) (b : Wash a c r d m i P)
    (l : 1≤t) (h : t<m) (v : i≠0 ∨ 2≤t) :
    swath a m P t=m+min t i-t := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  unfold swath
  rw [Gap.add _ (j:=a+min t i) (by omega) (by omega),
    popfull (fun z u w=>(b.lower g l h v u (by omega)).mpr (by omega)),
    pop0 (by intro z u w p; have := (b.lower g l h v (by omega) w).mp p; omega)]
  omega

theorem Wash.live (g : F a c r d m s) (b : Wash a c r d m i P) :
    wake a d m P ↔ i%2=1 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have hi := b.limit
  constructor
  · rintro ⟨t,l,h,v⟩
    rw [ite_eq_right b.free,deep] at v
    have z := b.leadCount g h
    have w := v.1
    split at z <;> rw [b.lowerCount g l h (by omega)] at v <;> have := v.2 <;> omega
  intro u
  refine ⟨i+1,by omega,by omega,?_⟩
  rw [ite_eq_right b.free,deep,b.lowerCount g (by omega) (by omega) (by omega)]
  have z := b.leadCount g (t:=i+1) (by omega)
  rw [ite_eq_left (by omega)] at z; omega
end
end EvenG

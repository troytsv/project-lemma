import GXWash
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Wash.pairCount (g : F a c r d m s) (b : Wash a c r d m i P)
    (h : j<m-2) (l : 2≤t) (v : t<m) (w : min i j<t) :
    swath a m (cut a c P j) t=m+min i j-t := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have y (z) (u : a+t-m≤z) (q : z<a+t) : cut a c P j z ↔ z<a+min i j := by
    unfold cut; rw [b.lower g (by omega) v (.inr l) u q]; unfold D; omega
  unfold swath
  rw [Gap.add _ (j:=a+min i j) (by omega) (by omega),
    popfull (fun z u d=>(y _ u (by omega)).mpr d),
    pop0 (by intro z u d p; have := (y _ (by omega) d).mp p; omega)]
  omega

theorem Wash.pair (g : F a c r d m s) (b : Wash a c r d m i P)
    (h : j<m-2) (p : P j) : wake a d m (cut a c P j) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have hi := b.limit; have z := (b.head _ h).mp p
  let t := if (min i j)%2=0 then m-2 else (min i j)+1
  have l : 2≤t ∧ t<m ∧ min i j<t := by unfold t; split <;> omega
  refine ⟨t,by omega,l.2.1,?_⟩
  rw [ite_eq_right b.free,deep,b.pairCount g h l.1 l.2.1 l.2.2]
  have e := leadDrop g h p l.2.1
  have q := b.leadCount g l.2.1
  have alt : (min i j%2=0 ∧ t=m-2) ∨ (min i j%2=1 ∧ t=min i j+1) := by
    unfold t; split <;> omega
  split at e <;> split at q <;> omega

theorem leadLate (_g : F a c r d m s) (h : m-2≤x) :
    lead m (cut a c P x) t=lead m P t := by
  unfold lead
  rw [show pop (cut a c P x) 0 (min t (m-2))=pop P 0 (min t (m-2)) from
    popEq (fun _ _ _=>before (by omega))]

theorem damage (g : F a c r d m s) (e : d≠2*m) (h : t<m) (l : 1≤t) (p : P x)
    (j : a+t-m≤x) (k : x<a+t)
    (u : lead m P t%2=1) (q : swath a m P t%2=1) :
    wake a d m (cut a c P x) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨t,l,h,?_⟩
  rw [ite_eq_right e,deep,leadLate g (by omega)]
  have w := popDrop (Q:=cut a c P x) j k p
    (by intro z y v; exact and_congr_right fun _=>by unfold D; omega)
  unfold swath at *; omega
end
end EvenG

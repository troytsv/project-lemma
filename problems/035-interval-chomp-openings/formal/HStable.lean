import HBound
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}

theorem Wings.stable (g : Frame a c r d) (s : Wings a c r d P) (h : x<a) :
    low a r (cut a c P x)=low a r P ∨ high a r (cut a c P x)=high a r P := by
  by_cases e : ∃ i, i<r ∧ T a P i ∧ x≤i
  · obtain ⟨i,u,t,k⟩ := e
    right; apply popEq
    intro j v b; rw [hitHigh g.toRange (by omega) h v b]
    exact ⟨fun q => q.1,fun q => ⟨q,by have := s.separate i u t j v b q; omega⟩⟩
  left; apply popEq
  intro i _ u; rw [hitLow g.toRange h u]
  exact ⟨fun q => q.1,fun q => ⟨q,Nat.lt_of_not_ge fun w => e ⟨i,u,q,w⟩⟩⟩

theorem Wings.hinge (g : Frame a c r d) (s : Wings a c r d P)
    (p : P x) (l : r<x) (u : x<a) (safe : ¬triple a (cut a c P x))
    (v : j<a) (q : T a P j) : j≤x := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven
  have := s.row.1 x p; unfold deck hole at this
  by_cases e : j≤x
  · exact e
  have h1 := force (x:=a-3) g s.row q v (.inr (by omega)) (by omega) (by omega) (by omega)
  have h2 := force (x:=a-2) g s.row q v (.inr (by omega)) (by omega) (by omega) (by omega)
  have h3 : ¬P (a-1) := fun f => s.missing ⟨h1,h2,f⟩
  apply False.elim
  apply safe
  unfold triple
  rw [hkeep u (by omega),hkeep u (by omega),hkeep u (by omega)]
  simp only [h3,h2,h1,true_and,false_and,not_false_eq_true]
  omega

theorem Wings.sameHigh (g : Frame a c r d) (s : Wings a c r d P)
    (p : P x) (h : x<a) (safe : ¬triple a (cut a c P x))
    (pa : high a r (cut a c P x)%2=high a r P%2)
    (u : topEnd a r P j) (w : topEnd a r (cut a c P x) z) : z=j := by
  obtain ⟨l,v,q,f⟩ := u
  obtain ⟨e,b,t,hz⟩ := w
  have le : z≤j := Nat.le_of_not_gt fun o => f _ o b t.1
  by_cases small : x≤r
  · have := (hitHigh g.toRange small h e b).mp t
    exact Nat.le_antisymm le (Nat.le_of_not_gt fun k =>
      hz _ k v ((hitHigh g.toRange small h l v).mpr ⟨q,by omega⟩))
  have hj := Wings.hinge g s p (by omega) h safe v q
  by_cases k : j=x
  · subst x
    have eq : high a r (cut a c P j)+1=high a r P := by
      apply popDrop l v q; intro i m n
      unfold T
      rw [cut,g.compare h n]
      apply and_congr_right; intro d'
      have := Wings.hinge g s p (by omega) h safe n d'
      have := g.pos; omega
    omega
  have keep : T a (cut a c P x) j := ⟨q,fun d => by
    have := (g.compare h v).mp d; omega⟩
  exact Nat.le_antisymm le (Nat.le_of_not_gt fun o => hz _ o v keep)

theorem blocked (g : Frame a c r d) (s : Wings a c r d P) (p : P x)
    (w : criterion a r P) (safe : ¬triple a (cut a c P x)) :
    ¬criterion a r (cut a c P x) := by
  intro m
  by_cases h : x<a
  · have := bd h p c
    have := Wings.stable g s h
    rcases w with e|o
    · unfold even at e; unfold criterion even finalOdd at m; omega
    rcases m with e|t
    · unfold finalOdd at o; unfold even at e; omega
    obtain ⟨_,i,b,j,u,v,d1⟩ := o
    obtain ⟨_,i',y,z,n,k,d2⟩ := t
    have := Wings.sameHigh g s p h safe (by omega) v k
    have q := (hitLow g.toRange h n.1).mp n.2.1
    have := u.le q.1
    have := n.le ((hitLow g.toRange h u.1).mpr ⟨u.2.1,by omega⟩)
    omega
  obtain ⟨j,rfl⟩ : ∃ j, x=a+j := ⟨x-a,by omega⟩
  have := s.size _ p
  unfold criterion even finalOdd at w m
  by_cases k : j<r
  · have := ld g.toRange k (show T a P j from p); omega
  have := hd g.toRange (by omega) (by omega) (show T a P j from p); omega

end
end EvenH

import FanPassFour
namespace Rim.Fans
open Interval
noncomputable section
variable {a c i x y z u v : Nat} {P Q : Board}
theorem Ttest (s : Size a c) (g : Legal a c P) (b : i<a-c) (r : rows a c i P) :
    Lose a c (cut a c P (a-1)) ↔ disjoint a c i P := by
  have := s.width;have := s.offset
  rw [bare s (step g _) (gone _ _ _ _) b (rowsT s b r)]
  unfold disjoint
  rw [grSame (by omega)]
  unfold low far
  rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]
  refine or_congr Iff.rfl (and_congr_right fun _ => and_congr_right fun _ => ?_)
  apply exists_congr;intro u
  apply exists_congr;intro v
  have lo : least a i (cut a c P (a-1)) u ↔ least a i P u := by
    unfold least;apply and_congr_right;intro l
    exact and_congr ⟨fun e => e.1,fun e => survives e (by omega) (by omega)⟩
      (forall_congr' fun z => imp_congr_right fun _ =>
        not_congr ⟨fun e => e.1,fun e => survives e (by omega) (by omega)⟩)
  rw [lo];apply and_congr_right;intro _
  apply and_congr_left;intro _
  unfold last;apply and_congr_right;intro _;apply and_congr_right;intro _
  exact and_congr ⟨fun e => e.1,fun e => survives e (by omega) (by omega)⟩
    (forall_congr' fun z => imp_congr_right fun _ => imp_congr_right fun _ =>
      not_congr ⟨fun e => e.1,fun e => survives e (by omega) (by omega)⟩)

theorem last.unique (h : last a c i P v) (k : last a c i P u) : v=u := by
  by_cases q : v=u
  · exact q
  by_cases b : u<v
  · exact False.elim (k.2.2.2 _ b h.2.1 h.2.2.1)
  exact False.elim (h.2.2.2 _ (by omega) k.2.1 k.2.2.1)

theorem last.keep (h : last a c i P v) (p : cut a c P x (2*a+1-c+v)) :
    last a c i (cut a c P x) v :=
  ⟨h.1,h.2.1,p,fun j u w q => h.2.2.2 j u w q.1⟩

theorem last.double (h : last a c i P v) (p : duo a c P x y (2*a+1-c+v)) :
    last a c i (duo a c P x y) v :=
  (h.keep p.1).keep p

theorem last.clear (s : Size a c) (h : last a c i P v) (q : far a c i (cut a c P x)%2=1)
    (k : x<a-c) : x≤v := by
  have := s.width;have := s.offset
  obtain ⟨y,l,r,p⟩ := popPoint (P:=cut a c P x) (l:=2*a+1-c+i) (r:=2*a-1)
    (by unfold far at q;omega)
  have d := p.2;unfold D at d
  by_cases ex : x≤v
  · exact ex
  exact False.elim (h.2.2.2 (y-(2*a+1-c)) (by omega) (by omega)
    (by rw [Nat.add_sub_of_le (by omega)];exact p.1))

structure EvenTip (a c i v : Nat) (P : Board) : Prop where
  size : 2≤i ∧ i<c-2 ∧ i%2=0
  t : P (a-1)
  m : miss a c i P
  p : P a
  d : P (2*a)
  r : rows a c i P
  l : Kept P (Adj (a+1) (a+(i-1)))
  j : Kept P (Adj (2*a+1) (2*a+(i-1)))
  gap : ¬P (a+(i-1)) ∧ ¬P (2*a+(i-1))
  f : far a c i P%2=1
  b : last a c i P v
  e : v%2=0

theorem doubleParity {l : Nat} (h : 2≤i ∧ i%2=0)
    (p : P l) (b : Kept P (Adj (l+1) (l+(i-1)))) (n : ¬P (l+(i-1))) :
    pop P l (l+i)%2=1 := by
  have k := evenBlock (by omega) b
  rw [popAdd _ (j:=l+1) (by omega) (by omega),
    popAdd _ (l:=l+1) (j:=l+(i-1)) (by omega) (by omega),
    popfull (r:=l+1) (by intro z l0 l1; rwa [show z=l by omega]),
    pop0 (l:=l+(i-1)) (by intro z _ _;rwa [show z=l+(i-1) by omega])]
  omega

theorem EvenTip.low (h : EvenTip a c i v P) : Fans.low a i P%2=1 :=
  doubleParity ⟨h.size.1,h.size.2.2⟩ h.p h.l h.gap.1

theorem EvenTip.top (h : EvenTip a c i v P) : Fans.top a i P%2=1 :=
  doubleParity ⟨h.size.1,h.size.2.2⟩ h.d h.j h.gap.2
#print axioms Ttest
end
end Rim.Fans

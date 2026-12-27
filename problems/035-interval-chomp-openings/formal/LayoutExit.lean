import LayoutPair

namespace Rim
open Interval
noncomputable section

variable {a c t x y : Nat} {P : Board}

theorem Path.extremes (s : Start a c t) (u : Path a c t P) :
    P a ∧ P (a+1) ∧ P (a+2) ∧ P (2*a) := by
  have := s.width; have := s.offset
  exact ⟨u.hold a (by unfold fixed; omega),u.hold _ (by unfold fixed; omega),
    u.hold _ (by unfold fixed; omega),u.hold _ (.inr (.inr (.inr rfl)))⟩

theorem Path.edgeTwo (s : Start a c t) (u : Path a c t P) : edge a P=2 := by
  obtain ⟨p,q,_⟩ := u.extremes s
  unfold edge
  rw [bit1 p,bit1 q]

theorem Path.anchor (s : Start a c t) (u : Path a c t P) (l : c≤x) (r : x<a+4-2*c)
    (e : rim a y) (h : y=a ∨ c+1≤x) : Good a c (duo a c P x y) := by
  have hc := s.offset; have ha := s.width; have t1 := s.lt; have t2 := s.rt
  have y1 := e.1; have y2 := e.2
  have p := u.hold x (by unfold fixed; omega)
  have q : cut a c P x y := survives (u.hold y (by unfold fixed; omega)) (by omega) (by omega)
  have d : Deck a c (duo a c P x y) := by
    refine ⟨(u.toFloor.after s.toSize (lowerFlag s.toSize (by omega) (by omega))).after
      s.toSize (lowerFlag s.toSize (by omega) (by omega)),?_⟩
    intro z b
    have v := u.zone s b.1.1
    have nv := b.1.2; have mv := b.2
    unfold D at nv mv
    omega
  apply ground s.toSize
  refine ⟨d,?_⟩
  have g := u.nOdd s
  have f := (u.oEven s).1
  have z := u.zOdd s
  have e2 := u.edgeTwo s
  have bt : toe a P=1 := bit1 (u.extremes s).2.2.1
  have ez : Z a c (cut a c P x) = Z a c P := by
    apply popEq
    intro z i j
    refine ⟨fun b => b.1,fun b => ?_⟩
    have := u.zone s b
    exact survives b (by omega) (by omega)
  have et : toe a (cut a c P x) = toe a P := sameToe s.toSize (by omega) (by omega)
  have eh : edge a (cut a c P x) = edge a P := sameEdge s.toSize (by omega) (by unfold rim; omega)
  have edgeOK := lessEdge s.toSize e q
  have nEq : N c (duo a c P x y)=N c (cut a c P x) := cPop (by omega) (by omega)
  have oEq : O a c (duo a c P x y)=O a c (cut a c P x) := stayO s.toSize (by omega)
  have zEq : Z a c (duo a c P x y)=Z a c (cut a c P x) := cPop (by omega) (by omega)
  have tEq : toe a (duo a c P x y)=toe a (cut a c P x) := sameToe s.toSize (by omega) (by omega)
  unfold table
  rw [nEq,oEq,zEq,ez,tEq,et]
  unfold duo
  by_cases j : c=x
  · have cn := nStep s.toSize (by omega) (by omega) p
    have co : O a c (cut a c P x)=O a c P := cPop (by omega) (by omega)
    apply Line.three <;> omega
  have cn : N c (cut a c P x)=N c P := cPop (by omega) (by omega)
  have co : O a c (cut a c P x)+1=O a c P := dPop (by omega) (by omega) r p
  apply Line.four <;> omega

theorem Path.special (s : Start a c t) (u : Path a c t P) :
    Good a c (duo a c P 1 (2*a)) := by
  have hc := s.offset; have ha := s.width; have t1 := s.lt; have t2 := s.rt
  have f := u.toFloor
  obtain ⟨b,k⟩ := pin1 s.toSize f
  rw [bit1 (u.extremes s).1] at k
  have f5 : front (duo a c P 1 (2*a))=5 := (frontEq s.toSize (by omega)).trans b
  have q : back a (duo a c P 1 (2*a))=15 :=
    (backEq s.toSize (by omega) (by omega)).trans k
  have n : N c (duo a c P 1 (2*a))=N c P :=
    Eq.trans (cPop (by omega) (by omega)) (cPop (by omega) (by omega))
  have o : O a c (duo a c P 1 (2*a))=O a c P :=
    Eq.trans (cPop (by omega) (by omega)) (cPop (by omega) (by omega))
  have w : W a c (duo a c P 1 (2*a))=W a c P := by
    apply popEq
    intro y l r
    rw [duo_eq]
    apply and_iff_left_of_imp
    intro py
    have z := u.zone s py
    unfold Gone D
    omega
  apply terminal s.toSize
  refine ⟨⟨?_,.inr f5,by rw [n]; exact u.nOdd s⟩,by omega,.inl ⟨.inr (.inl q),?_⟩,?_,?_⟩
  · intro x p
    have v := u.zone s p.1.1
    have v1 := p.1.2; have v2 := p.2
    unfold D at v1 v2
    unfold middle high
    omega
  · rw [o]; exact (u.oEven s).1
  · rw [w]; exact u.wEven s
  rw [o]; exact fun _ => (u.oEven s).2

end
end Rim

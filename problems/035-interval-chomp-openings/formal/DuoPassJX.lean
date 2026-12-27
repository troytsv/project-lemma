import DuoPassJState
namespace Screen.DuoPass.Y.Jump
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}

theorem Position.eraser (s : Bounds a c k m) (g : Position a c k m j t P) :
    ∃ z, m<z ∧ z<a ∧ P (3*a+z) ∧
      (cut a c P (3*a+z) (4*a) ↔ cut a c P (3*a+z) (3*a+k+m)) ∧
      ∀ y, 4*a+k+3≤y → y<5*a → P y → D a c (3*a+z) y := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e;have :=s.odd
  have :=g.l;have :=g.u;have :=g.o;have :=g.e;have :=g.tl;have :=g.tu

  by_cases h : P (4*a) ↔ P (3*a+k+m)
  · refine ⟨m+1,by omega,by omega,g.mid s _ (by omega) (by omega),?_,by intro y l u _;unfold D;omega⟩
    unfold cut D;rw [h];exact and_congr_right fun _=>by omega
  rcases g.lay with r|⟨i,r⟩
  · exact False.elim (h (r.same s))
  have e : i=m := by
    by_cases v : m=i
    · exact v.symm
    exact False.elim (h (by rw [show 4*a=3*a+k+m+1 by omega];exact (r.hi m (by omega) (by omega) s.e v).symm))
  subst i
  have q : ¬P (4*a) := by rw [show 4*a=3*a+k+(m+1) by omega];exact r.high
  refine ⟨k+m,by omega,by omega,r.band _ (by omega) (by omega),?_,?_⟩
  · rw [←Nat.add_assoc (3*a)];exact iff_of_false (fun b=>q b.1) (fun b=>b.2 (.inl rfl))
  intro y l u p;rw [r.unique s g l u p];unfold D;omega

theorem Position.onX (s : Bounds a c k m) (g : Position a c k m j t P)
    (l : 4*a<x) (u : x≤4*a+t) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e;have :=s.odd
  have :=g.l;have :=g.u;have :=g.o;have :=g.e;have :=g.tl;have :=g.tu

  obtain ⟨z,e,v,q,w,h⟩:=g.eraser s
  rintro ⟨p,d⟩
  apply (recursion.mp d).2
  refine ⟨3*a+z,⟨q,by unfold D;omega⟩,?_⟩
  change Loss a c off (duo a c P x (3*a+z));rw [swapped]
  refine Narrow.xMatch s (kept s.toSize g.f (by omega) (by omega))
    ⟨⟨g.q0,by unfold D;omega⟩,by unfold D;omega⟩
    ⟨⟨g.q1,by unfold D;omega⟩,by unfold D;omega⟩ ?_ ?_ ?_
    (Narrow.oddPlus (by omega) (by omega) q l (leftOne g.debt g.q1) c) ?_
  · change (cut a c P (3*a+z) (4*a) ∧ ¬D a c x (4*a)) ↔ (cut a c P (3*a+z) (3*a+k+m) ∧ ¬D a c x (3*a+k+m))
    rw [w]
    exact and_congr_right fun _=>by unfold D;omega
  · intro y py
    by_cases t : y≤4*a+m
    · omega
    have b :=g.top _ py.1.1
    exact False.elim (py.1.2 (h y (by omega) (by omega) py.1.1))
  · have b := popDrop (Q:=duo a c P (3*a+z) x)
      (show 4*a+1≤x by omega) (show x<4*a+m+1 by omega) p (by
        intro y l u;rw [duo_eq];unfold Gone D;exact and_congr_right fun _=>by omega)
    have :=g.xOdd s;omega
  apply maxTwo (i:=z) (j:=z)
  intro y l u py
  by_cases b : y=z
  · exact .inl b
  exact False.elim (py ⟨⟨g.mid s _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩)
#print axioms Position.onX

end
end Screen.DuoPass.Y.Jump


import DuoPassWBlock
import ZeroPassClose2
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Screen.Coast.Narrow
set_option maxRecDepth 5000
open Dawn
namespace Wing



open ZeroRead.Spur
variable {t L : Nat}

theorem offEven (s : Bounds a c k m) (h : Desk a c 1 P) (l : 4≤i) (u : i<m) (e : i%2=0)
    (y : ¬P (4*a+k+3)) (v : pop P (4*a+k+3) (4*a+k+i)%2=0)
    (xs : pop P (4*a+3) (4*a+k+3)%2=0) : ¬goodAt a c off P (3*a+(k+i)) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e
  let R:=duo a c P (3*a+(k+i)) (3*a+(k+(i+1)))
  have f : Room a c (3*a) P:=⟨h.f.toReady,fun t l u=>h.f.haveAt _ l (by omega)⟩
  have q (j) (u : j<a) : R (3*a+j) ↔ j≠k+i ∧ j≠k+(i+1) := by
    unfold R;rw [duo_eq,and_iff_right (h.f.haveAt _ (by omega) (by omega))];unfold Gone D;omega
  have cap (x) (r : R x) (l : 4*a≤x) :
      x=4*a+1 ∨ (4*a+3≤x ∧ x≠4*a+k+3 ∧ x<4*a+k+m) := by
    have z : x≠4*a+k+3 := by intro w;subst x;exact y r.1.1
    have d:=h.stop _ r.1.1;have :=r.1.2;unfold D at this
    obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le l
    by_cases b : t<3
    · have :=(h.small t b).mp r.1.1;omega
    omega
  have debt : hs a R%2=1 := by
    unfold hs
    rw [grow _ (by omega),bit1 (show hole a R a by intro p;have :=cap _ p (by omega);omega),
      Incline.double (i:=k+i) (x:=k+(i+1)) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by intro t l u;rw [CrestPass.hole,q _ u];omega)]
  have p : Block a c k m (i+1) R := by
    refine ⟨kept s.toSize f (by omega) (by omega),fun j l=>(q _ (by omega)).mpr (by omega),
      by omega,by omega,by omega,fun t=>t.2 (.inl rfl),fun j l u=>(q _ (by omega)).mpr (by omega),
      ⟨⟨(h.small _ (by omega)).mpr rfl,by unfold D;omega⟩,by unfold D;omega⟩,cap,debt,?_,?_⟩
    · rw [popEq (Q:=P) (by intro t l u;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
      exact xs
    rw [Rim.popAdd _ (j:=4*a+k+i) (by omega) (by omega),
      pop0 (l:=4*a+k+i) (by intro t l u p;exact p.1.2 (by unfold D;omega)),Nat.add_zero,
      popEq (Q:=P) (by intro t l u;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
    exact v
  exact (h.f.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega) (p.loss s)).reject

#print axioms offEven
end Wing
end
end Screen.DuoPass.FifthHigh

import DuoPassShore
import CoastPassExitA
import DuoPassOddHead
namespace Screen.Coast.Narrow.Shore
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

def Head (a n : Nat) (P : Board) :=
  ∀ z,2≤z → z≤n → P (4*a+z) → (∀ r,2≤r → r<z → ¬P (4*a+r)) → z%2=0

theorem Lower.fromRight (s : Bounds a c k n) (h : Lower a c P)
    (l : 2≤j) (u : j≤n) (evenY : pop P (4*a+k+j+1) (5*a+1)%2=0) :
    ¬goodAt a c off P (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  by_cases e : pop P (4*a+2) (4*a+j)%2=0
  · exact (h.pass s l u (by omega : n<n+1) (by omega) (.inl rfl) e).reject
  obtain ⟨x,w,v,p,first⟩ := popMin (show pop P (4*a+2) (4*a+j)≠0 by omega)
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤x)
  have low (r) (l : 2≤r) (v : r<i) : ¬P (4*a+r) := first _ (by omega) (by omega)
  by_cases o : i%2=0
  · apply h.exitP s _ (by omega) (by omega)
    intro z l u q b
    by_cases d : z<i
    · exact False.elim (low z l d q)
    by_cases d : i<z
    · exact False.elim (b i (by omega) d p)
    rwa [show z=i by omega]
  rw [grow _ (by omega : 4*a+k+j+1≤5*a)] at evenY
  by_cases b : P (5*a)
  case neg =>
    rw [bit0 b] at evenY
    exact h.evenTail s (by omega) u b (by omega)
  rw [bit1 b] at evenY
  let R:=duo a c P (3*a+j) (5*a)
  have keep (z) (d : 3*a≤z) (t : z≤4*a) (ne : z≠3*a+j) : R z :=
    ⟨⟨h.q _ d t,by unfold D;omega⟩,by unfold D;omega⟩
  rintro ⟨q,g⟩
  refine (recursion.mp g).2 ⟨5*a,⟨b,by unfold D;omega⟩,Narrow.oddHead (P:=R) s
    (CrestPass.kept s.toSize h.f (by omega) (by omega)) (keep _ (by omega) (by omega) (by omega))
    (keep _ (by omega) (by omega) (by omega)) ?_ ⟨j,l,u,fun w=>w.1.2 (.inl rfl)⟩
    ⟨i,by omega,by omega,by omega,⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩,
    fun r l u t=>low _ l u t.1.1⟩ ?_ ?_ ?_ (.inl (iff_of_true
      (keep _ (by omega) (by omega) (by omega)) (keep _ (by omega) (by omega) (by omega))))⟩
  · intro z t
    have :=h.cap _ t.1.1
    have d:=t.1.2;have w:=t.2;unfold D at d w;unfold segment;omega
  · rw [Rim.popAdd _ (j:=4*a+j) (by omega) (by omega),
      pop0 (l:=4*a+j) (by intro z l u p;exact p.1.2 (by unfold D;omega)),
      popEq (Q:=P) (by intro z l u;exact ⟨fun t=>t.1.1,fun t=>⟨⟨t,by unfold D;omega⟩,by unfold D;omega⟩⟩)]
    omega
  · rw [Rim.popAdd _ (j:=4*a+k+j+1) (by omega) (by omega),
      pop0 (l:=4*a+k+1) (by intro z l u p;exact p.1.2 (by unfold D;omega)),
      popEq (Q:=P) (by intro z l u;exact ⟨fun t=>t.1.1,fun t=>⟨⟨t,by unfold D;omega⟩,by unfold D;omega⟩⟩)]
    omega
  rw [popSingle (x:=j) (by omega) (by omega) (show CrestPass.hole a R j from fun p=>p.1.2 (.inl rfl))]
  intro z l u p
  exact Classical.byContradiction fun w=>p (keep _ (by omega) (by omega) (by omega))

#print axioms Lower.fromRight

end
end Screen.Coast.Narrow.Shore

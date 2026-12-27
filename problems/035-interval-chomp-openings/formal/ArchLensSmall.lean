import ArchLensBalance
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Lens
open Profile CapeRead Relay Cape Mast
set_option maxHeartbeats 1800000
/-- Only extrema and parity of H after j, and parity of the first j cells above 4a. -/
def square (a k j : Nat) (P : Pos) :=
  pop P (3*a+k+(j+1)) (4*a)%2=pop P (4*a) (4*a+j)%2 ∧
    ¬(pop P (3*a+k+(j+1)) (4*a)%2=1 ∧ Low P (3*a+k+(j+1)) (4*a) true ∧
      High P (3*a+k+(j+1)) (4*a) false)

theorem trayAt (s : Size a c k n) (p : Room a c b P) (u : 3*a+j≤b)
    (l : 2≤j) (r : j<n) (t : j%2=0) :
    Tray a c k n j (cut a c P (2*a+j)) := by
  have :=s.offset;have :=s.sum;have :=s.wide
  refine ⟨p.toReady.keep s (by omega),l,r,t,?_,?_,?_⟩
  · intro z d;exact Nat.lt_of_not_ge fun h=>d.2 (.inr (.inr (by omega)))
  · intro z d e;unfold cut D;rw [and_iff_right (p.haveAt _ d (by omega))];omega
  intro z d e
  by_cases v : z<3*a+j
  · exact iff_of_true ⟨p.haveAt _ (by omega) (by omega),by unfold D;omega⟩ v
  exact iff_of_false (fun q=>q.2 (by unfold D;omega)) v

theorem smallD (s : Size a c k n) (o : n%2=1) (w : 2*n≤k+1) (f : Foundation a c k n)
    (g : Portable a c k n) (v : Mirrors a c k n)
    (p : Room a c b P) (u : 3*a+j≤b) (l : 2≤j) (r : j<n) (t : j%2=0) :
    goodAt a c off P (2*a+j) ↔ square a k j P := by
  have :=s.offset;have :=s.sum;have :=s.wide
  have h:=trayAt s p u l r t
  let Q:=cut a c P (2*a+j)
  have e (z) (l : 3*a+k+(j+1)≤z) (r : z<4*a+j) : Q z ↔ P z :=
    and_iff_left (by unfold D;omega)
  have y : info a k Q (j+1)=info a k P (j+1) := by
    have a₁ : Low Q (3*a+k+(j+1)) (4*a) true ↔ Low P (3*a+k+(j+1)) (4*a) true := by
      constructor
      · intro t i b d u g
        exact t i b d ((e i b (by omega)).mpr u) (fun z j w q=>g z j w q.1)
      intro t i b d u g
      exact t i b d u.1 (fun z j w q=>g z j w ((e z j (by omega)).mpr q))
    have a₂ : High Q (3*a+k+(j+1)) (4*a) false ↔ High P (3*a+k+(j+1)) (4*a) false := by
      constructor
      · intro t i b d u g
        exact t i b d ((e i b (by omega)).mpr u) (fun z j w q=>g z j w q.1)
      intro t i b d u g
      exact t i b d u.1 (fun z j w q=>g z j w ((e z (by omega) (by omega)).mpr q))
    unfold info view
    rw [popEq (Q:=P) (fun z u h=>e z u (by omega))]
    split <;>simp [a₁,a₂]
  rw [goodAt,and_iff_right (p.haveAt _ (by omega) (by omega)),h.exact s o w f g v,
    reflect,h.topCount s,front,y,popEq (P:=Q) (Q:=P) (l:=3*a+k+(j+1)) (r:=4*a)
      (fun z b e₀=>e z b (by omega)),popEq (P:=Q) (Q:=P) (l:=4*a) (r:=4*a+j)
      (fun z b e₀=>e z (by omega) e₀)]
  unfold square info
  simp only [←hit,Bool.not_eq_true]
#print axioms smallD
end Lens
end
end Current.Wide.Arch


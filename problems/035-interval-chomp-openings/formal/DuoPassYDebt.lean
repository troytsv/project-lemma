import DuoPassYDecode
namespace Screen.DuoPass.Y
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000


namespace Cycle

open Screen.Coast
variable {W : Board} {r l : Nat}

def mark (j z : Nat) := if j=z ∨ j=z+1 then 1 else 0

def debt (k m j i : Nat) :=
  if (3≤j ∧ j≤m ∧ j≤i+1) ∨ (k+4≤j ∧ j≤k+i) then 1 else 0

theorem pay (l : 3≤i) (u : i<m) (s : m+1<k) (j : Nat) (tj : j≤m ∨ k+4≤j) :
    debt k m j i=debt k m j (i-2)+mark j i+mark j (k+(i-1)) := by
  unfold debt mark
  repeat' (split <;> try omega)

theorem boundary (h : 10≤m) (v : 3*m≤k+1)
    (g : (j=0 ∧ b=0) ∨ (b=1 ∧ (3≤j ∧ j≤m ∨ k+4≤j ∧ j≤k+m+1))) :
    b=debt k m j (m-3)+mark j (k+m)+mark j (m-1)+mark j (k+(m-2)) := by
  have z := pay (k:=k) (m:=m) (i:=m-1) (by omega) (by omega) (by omega) j (by omega)
  rw [show m-1-2=m-3 by omega, show m-1-1=m-2 by omega] at z
  suffices b=debt k m j (m-1)+mark j (k+m) by omega
  unfold debt mark
  repeat' (split <;> try omega)

theorem toll (h : W (3*a+j) ∨ j=0) (l : 3≤i)
    (e : W (3*a+i) ↔ W (3*a+i+1))
    (p : P (3*a+i) ↔ W (3*a+i) ∧ i≠j) (q : P (3*a+i+1) ↔ W (3*a+i+1) ∧ i+1≠j) :
    cost (ink P (3*a+i+1)) (ink P (3*a+i)) = mark j i := by
  by_cases x : j=i
  · subst j
    have z := h.resolve_right (by omega)
    rw [onB.mpr (q.mpr ⟨e.mp z,by omega⟩), offB.mpr (mt p.mp (by omega))]
    simp [cost,mark]
  by_cases y : j=i+1
  · subst j
    have z := h.resolve_right (by omega)
    rw [Nat.add_assoc] at q e
    rw [onB.mpr (p.mpr ⟨e.mpr z,by omega⟩),Nat.add_assoc,offB.mpr (mt q.mp (by omega))]
    simp [cost,mark]
  have b : P (3*a+i) ↔ P (3*a+i+1) := by rw [p,q,e];simp [Ne.symm x,Ne.symm y]
  unfold ink; rw [propext b]; simp [cost,mark,x,y]

theorem inBand (l : 3≤i) (u : i<m)
    (r : Covers a k m W)
    (g : ∀ z, 3≤z → z≤a → (P (3*a+z) ↔ W (3*a+z) ∧ (z≠m+1 ∨ b=0)))
    (v : m+1<k) (z : k+m+1=a) :
    (ink P (3*a+(i+1))=true ∧ ink P (3*a+i)=true) ∨
    (ink P (3*a+k+i)=true ∧ ink P (3*a+k+(i-1))=true) := by
  obtain ⟨j,t,b,f⟩ := r
  simp only [onB,Nat.add_assoc]
  by_cases d : j≤i
  · exact .inl ⟨(g _ (by omega) (by omega)).mpr ⟨f _ (by omega) (by omega),by omega⟩,
        (g _ (by omega) (by omega)).mpr ⟨f _ (by omega) (by omega),by omega⟩⟩
  exact .inr ⟨(g _ (by omega) (by omega)).mpr ⟨f _ (by omega) (by omega),by omega⟩,
        (g _ (by omega) (by omega)).mpr ⟨f _ (by omega) (by omega),by omega⟩⟩

#print axioms pay
#print axioms toll
end Cycle

end
end Screen.DuoPass.Y


import DuoPassJShort
import DuoPassJCount
namespace Screen.DuoPass.Y.Jump
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}


theorem base (s : Bounds a c k m) : Base a c k m := by
  have :=s.l;have :=s.sum;have :=s.offset;have :=s.e;have :=s.odd;have :=s.w
  constructor
  · rintro j P ⟨f,q0,q1,cap⟩ t _
    exact Narrow.bare s f q0 cap (.inr (t.same s)) (leftZero (t.parity s) q1)
      (maxTwo (i:=1) (j:=2) (fun z l u d=>False.elim (d (t.mid z (by omega) (by omega)))))
  · rintro j P W x ⟨f,q0,q1,cap⟩ t l u p h ⟨i,b,e,d,_⟩
    have par := dropTwo p (t.mid (m+1) (by omega) (by omega)) l (by omega) (by omega) (by omega) (by omega) h
    refine Narrow.bare s f q0 cap (.inr ?_) (leftZero (by have :=t.parity s;omega) q1) ?_
    · rw [show 4*a=3*a+a by omega, Nat.add_assoc (3*a) k, h _ (by omega) (by omega),h _ (by omega) (by omega),
        show 3*a+a=4*a by omega,←Nat.add_assoc (3*a) k,t.same s]
      simp [show a≠x by omega,show k+m≠x by omega,show a≠m+1 by omega,show k+m≠m+1 by omega]
    apply maxTwo (i:=x) (j:=m+1)
    intro z b u p;unfold CrestPass.hole at p
    rw [h _ (by omega) (by omega),and_iff_right (t.mid _ (by omega) (by omega))] at p;omega
  intro j P W x sf t v neq full h
  have :=t.odd;have :=t.lower;have :=t.upper
  have mid (z) (b : m<z) (u : z≤k) : P (3*a+z) :=
    (h _ (by omega) (by omega)).mpr ⟨t.mid _ b (by omega),by omega,by omega⟩
  have hi (z) (l : 1≤z) (u : z≤m+1) : P (3*a+k+z) ↔ k+z≠x ∧ z≠j+1 := by
    rw [Nat.add_assoc,h _ (by omega) (by omega),and_iff_right (full _ (by omega) (by omega))]
    omega
  have lo (z) (l : 2≤z) (b : z≤m) : P (3*a+z) ↔ W (3*a+z) := by
    rw [h _ l (by omega)]; exact and_iff_left (by omega)
  by_cases b : j+1=m
  · obtain ⟨f,q0,q1,cap⟩:=sf
    refine Narrow.bare s f q0 cap (.inr ?_) (leftZero ?_ q1)
      (maxTwo (i:=1) (j:=2) (fun z l u d=>False.elim (d (mid z (by omega) (by omega)))))
    · rw [show 4*a=3*a+k+(m+1) by omega,hi _ (by omega) (by omega),hi _ (by omega) (by omega)];omega
    rw [dropTwo (full x (by omega) (by omega)) (full (k+j+1) (by omega) (by omega))
      (by omega) (by omega) (by omega) (by omega) neq h]
    have :=t.parity s;omega
  refine Word.check s sf ((lo _ (by omega) (by omega)).mpr t.q2) false t.lower (by omega) t.odd
    (mt (lo _ (by omega) (by omega)).mp t.miss) ((lo _ (by omega) (by omega)).mpr t.nextP)
    ?_ mid ?_ ?_ ?_ (by simp)
  · intro z l u o v
    rw [Nat.add_assoc (3*a),lo _ (by omega) (by omega),lo _ (by omega) (by omega),←Nat.add_assoc]
    exact t.lo _ l (by omega) o v
  · intro z l u;rw [hi z l (by omega)];simp [show k+z≠x by omega]
  · rw [show 4*a=3*a+k+(m+1) by omega,hi _ (by omega) (by omega),hi _ (by omega) (by omega)];omega
  intro _
  rw [lo _ (by omega) (by omega),lo _ (by omega) (by omega)]
  have g:=t.lo (m-1) (by omega) (by omega) (by omega) (by omega)
  rwa [Nat.add_assoc,show m-1+1=m by omega] at g

#print axioms base

end
end Screen.DuoPass.Y.Jump


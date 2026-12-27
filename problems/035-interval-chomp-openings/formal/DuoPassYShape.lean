import DuoPassYRise
import DuoPassFifth
namespace Screen.DuoPass.Y
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000


open Layers Screen.Coast
variable {r u v : Nat}

theorem shape (s : Params a c r m) (h : 10≤m) (w : 3*m≤r)
    (l : 2≤i) (b : i≤m) (g : (v≤i ∧ i%2=0) ∨ (i<v ∧ v≤m ∧ i%2=1))
    (f : ∀ z, P z ↔ Physical.Board a c z ∧
      ((z≤4*a ∧ z≠3*a+1 ∧ z≠3*a+i) ∨ (5*a-m+i≤z ∧ z<5*a ∧ z≠5*a-m-1+v))) :
    Loss a c off P := by
  have := s.length; have := s.cm; have := s.em
  let R : Board := fun z => Physical.Board a c z ∧ z≤4*a ∧ z≠3*a+1 ∧ z≠3*a+i
  let T : Board := fun z => 5*a-m+i≤z ∧ z<5*a ∧ z≠5*a-m-1+v
  have ph (z) (p : 2*a≤z) : Physical.Board a c z := by
    rw [show z=2*a+(z-2*a) by omega]; exact fullAfter (complete s) (by omega) _
  have eq : P=augment R T := by
    funext z; apply propext
    rw [f]; unfold augment R T
    by_cases t : Physical.Board a c z
    · simp [t]
    have : z<2*a := by exact Nat.lt_of_not_ge (mt (ph z) t)
    simp [t]; omega
  have room : Room a c (3*a) R := by
    refine frontRoom (bounds s h w).region (by omega) ⟨fun z x => x.1,?_,?_⟩
    · intro z p v; exact ⟨v,by omega⟩
    rintro z ⟨_,r⟩ y p d
    unfold D at d; exact ⟨p,by omega⟩
  have c' : Core a c m i R := by
    refine ⟨room,l,b,?_,⟨ph _ (by omega),by omega⟩,fun _ p => p.2.1⟩
    intro j j'
    unfold R; rw [and_iff_right (ph _ (by omega))]; omega
  rw [eq]
  apply rise (bounds s h w) c'
  · intro z t; unfold T at t; omega
  rw [show 4*a+(a-c)+i+1=5*a-m+i by omega]
  rcases g with q|q
  · rw [popfull (by intro z t u; unfold T; omega)]; omega
  have d := popDrop (P:=fun _ => True) (Q:=T) (l:=5*a-m+i) (r:=5*a) (x:=5*a-m-1+v)
    (by omega) (by omega) trivial (by intro z t u; simp [T,t,u])
  rw [popfull (fun _ _ _ => trivial)] at d
  omega

theorem outerTwo (s : Params a c r m) (h : 10≤m) (w : 3*m≤r) :
    Loss a c off (clip (5*a) (duo a c (bare a c) (3*a+2) (3*a+1))) := by
  have := s.length; have := s.cm
  apply shape s h w (i:=2) (v:=1) (by omega) (by omega) (by omega)
  intro z; unfold clip duo cut bare board nil D
  by_cases q : Physical.Board a c z <;> simp [q] <;> omega

theorem innerOne (s : Params a c r m) (h : 10≤m) (w : 3*m≤r)
    (e : joints m u v) (l : 3≤i) (b : i≤m) (g : i%2=0 ↔ v≤i) :
    Loss a c off (clip (5*a) (duo a c (upon a c (strand a m u v)) (3*a+i) (3*a+1))) := by
  have := s.length; have := s.cm; unfold joints at e
  apply shape s h w (i:=i) (v:=v) (by omega) b (by omega)
  intro z; unfold clip duo cut upon strand D
  by_cases q : Physical.Board a c z <;> simp [q] <;> omega

#print axioms outerTwo
#print axioms innerOne

end
end Screen.DuoPass.Y


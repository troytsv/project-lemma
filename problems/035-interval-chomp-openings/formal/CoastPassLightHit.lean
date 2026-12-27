import CoastPassLightLower
namespace Screen.DuoPass.Y.Jump
open Interval Current.Wide.Arch Screen.Coast Screen.Coast.Narrow
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k m i j r x y z t b : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000


theorem Foam.close (s : Bounds a c k m) (h : Foam a c k m j P)
    (x y : Nat) (l : 2≤x) (u : x≤a) (b : m≤y) (w : y≤k+j+1) :
    Short a c (duo a c P (3*a+x) (3*a+y)) ∧
    (∀ z, 2≤z → z≤a → (duo a c P (3*a+x) (3*a+y) (3*a+z) ↔ P (3*a+z) ∧ z≠x ∧ z≠y)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.frame.lower;have :=h.frame.upper;have :=h.frame.odd
  refine ⟨⟨CrestPass.kept s.toSize h.f (by omega) (by omega),
    ⟨⟨h.q0,by unfold D;omega⟩,by unfold D;omega⟩,fun t=>h.q1 t.1.1,?_⟩,?_⟩
  · intro z p;have :=h.cap _ p.1.1;have g:=p.2;unfold D at g;omega
  intro z l u;rw [duo_eq];unfold Gone D;exact and_congr_right fun _=>by omega

theorem Foam.hit (s : Bounds a c k m) (h : Foam a c k m j P)
    (d : Base a c k m) (x : Nat) (l : 2≤x) (u : x<k+m) :
    ¬goodAt a c off P (3*a+x) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.frame.lower;have :=h.frame.upper;have :=h.frame.odd
  rintro ⟨p,g⟩
  by_cases w : ∃ z, P z ∧ 4*a<z ∧ ¬D a c (3*a+x) z
  · obtain ⟨z,q,r,t⟩:=w
    have :=h.cap _ q
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a+k≤z)
    unfold D at t
    have arc := h.restore s i (by omega) (by omega) q
    have v :=h.close s x (m+1) l (by omega) (by omega) (by omega)
    apply (recursion.mp g).2
    exact ⟨3*a+(m+1),⟨h.frame.mid _ (by omega) (by omega),by unfold D;omega⟩,
      d.hit v.1 h.frame l u p v.2 ⟨i,by omega,by omega,by omega,arc⟩⟩
  exact h.drop s d p (by omega) (fun z q l=>Classical.byContradiction (fun t=>w ⟨z,q,l,t⟩)) g

theorem Foam.same (s : Bounds a c k m) (h : Foam a c k m j P) :
    P (4*a) ↔ P (3*a+(k+m)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.frame.lower;have :=h.frame.upper;have :=h.frame.odd
  have w:=h.frame.hi m (by omega) (by omega) s.e
  rw [show 3*a+k+m+1=4*a by omega,Nat.add_assoc] at w
  exact w.symm

theorem Foam.edge (s : Bounds a c k m) (h : Foam a c k m j P)
    (d : Base a c k m) (x : Nat) (w : x=k+m ∨ x=a) (r : P (4*a+k+m)) :
    ¬goodAt a c off P (3*a+x) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.frame.lower;have :=h.frame.upper;have :=h.frame.odd
  obtain ⟨i,l,u,_⟩:=h.live s r (by omega)
  have arc :=h.restore s m (by omega) (by omega) r
  have high (z) (l : k<z) (u : z≤a) : P (3*a+z) := by
    by_cases e : z=a
    · rw [show 3*a+z=4*a by omega]
      exact (h.same s).mpr (arc _ (by omega) (by omega))
    exact arc _ (by omega) (by omega)
  have v :=h.close s x (k+j+1) (by omega) (by omega) (by omega) (by omega)
  rintro ⟨_,g⟩
  apply (recursion.mp g).2
  exact ⟨3*a+(k+j+1),⟨high _ (by omega) (by omega),by unfold D;omega⟩,
    d.edge v.1 h.frame w (by omega) high v.2⟩

#print axioms Foam.hit
#print axioms Foam.edge
end
end Screen.DuoPass.Y.Jump

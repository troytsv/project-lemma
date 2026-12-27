import FanFifthGuard
namespace Screen.DuoPass.FanFifth
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000

structure Split (a c k m i : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  d : i=4 ∨ i=m-3
  q : ∀ z, z<a → (P (3*a+z) ↔ z≠i ∧ z≠k+m)
  top : P (4*a)
  stop : ∀ z, P (4*a+z) → z<i ∨ k+i<z ∧ z<k+m
  left : pop P (4*a+1) (4*a+i)%2=0
  right : pop P (4*a+k+i+1) (4*a+k+m)%2=0

def SideLaw (a c k m : Nat) := ∀ i P, Split a c k m i P → Loss a c off P

def EndLaw (a c k m : Nat) := ∀ d P, (d=m-3 ∨ d=m-1) → Room a c (3*a) P →
  (∀ j, j<a → (P (3*a+j) ↔ j≠k+m)) →
  (∀ j, P (4*a+j) ↔ j<k+m ∧ j≠2 ∧ j≠k+4 ∧ j≠d ∧ j≠d+1) → Loss a c off P

theorem start (s : Params a c r m) (h : 10≤m) (w : 3*m≤r) (e : joints m u v)
    (p : (i=4 ∧ u=m ∧ 5≤v ∧ v<m) ∨ (i=m-3 ∧ v=4 ∧ u≤m-4)) (g : SideLaw a c (a-c) m) :
    ¬Loss a c off (ext a c m u v (4*a-1)) := by
  have := s.length;have := s.cm;have := s.em
  have b:=e;unfold joints at b
  let k:=a-c
  have ck:c+k=a:=by unfold k;omega
  let R:=cut a c (ext a c m u v (4*a-1)) (3*a+i)
  have pv:ext a c m u v (4*a-1) (3*a+i):=
    occupied s (by unfold strand;omega) (by omega) (by omega) (by unfold D;omega)
  have enter (z) (d:2*a≤z) : Physical.Board a c z := by
    rw [show z=2*a+(z-2*a) by omega]; exact fullAfter (complete s) (by omega) _
  have lower (z) (d:z<a) : R (3*a+z) ↔ z≠i ∧ z≠k+m := by
    unfold R ext clip cut D upon strand
    simp only [enter _ (by omega : 2*a≤3*a+z),and_true];omega
  have upper (z) : R (4*a+z) ↔ (z<i ∧ z≠2 ∧ z≠u) ∨ (k+i<z ∧ z<k+m ∧ z≠k+v) := by
    unfold R ext clip cut D upon strand
    simp only [enter _ (by omega : 2*a≤4*a+z),and_true];omega
  intro t;apply (recursion.mp t).2
  refine ⟨_,pv,g i R ⟨room s h e (by omega) (by omega),by omega,lower,
    (upper 0).mpr (by omega),fun z q=>by have :=(upper z).mp q;omega,?_,?_⟩⟩
  · let T : Board := fun z=>z≠4*a+2
    have d := popDrop (P:=fun _=>True) (Q:=T) (l:=4*a+1) (r:=4*a+i) (x:=4*a+2)
      (by omega) (by omega) trivial (by intro z _ _; simp [T])
    rw [popfull (P:=fun _=>True) (by intros;trivial)] at d
    rcases p with p|p
    · rw [popEq (Q:=T)];omega
      intro z l h
      obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a≤z)
      rw [upper];unfold T;omega
    have f:=popDrop (P:=T) (Q:=R) (l:=4*a+1) (r:=4*a+i) (x:=4*a+u)
      (by omega) (by omega) (by unfold T;omega) (by
        intro z l h
        obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a≤z)
        rw [upper];unfold T;omega)
    omega
  change pop R (4*a+k+i+1) (4*a+k+m)%2=0
  rcases p with p|p
  · have d:=popDrop (P:=fun _=>True) (Q:=R) (l:=4*a+k+i+1) (r:=4*a+k+m) (x:=4*a+k+v)
      (by omega) (by omega) trivial (by
        intro z l h
        obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a≤z)
        rw [upper,true_and];omega)
    rw [popfull (P:=fun _=>True) (by intros;trivial)] at d;omega
  rw [popfull];omega
  intro z l h
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a≤z)
  rw [upper];omega

#print axioms start
end
end Screen.DuoPass.FanFifth

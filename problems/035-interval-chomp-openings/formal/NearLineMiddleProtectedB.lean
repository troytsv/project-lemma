import NearLineMiddleProtectedC
namespace NearPass.Guarded
open Interval NearRim Band Hall
noncomputable section
variable {a c i j t b l m r x y z : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

def SameB (a i j : Nat) (P Q : Board) :=
  ∀ z, z<a → (Q (a+z) ↔ P (a+z) ∧ z≠i ∧ z≠j)

theorem bPair (s : Size a c) (u : Core a c r P) (p : P (a+i)) (q : P (a+j))
    (l : i<a) (h : j<a) (n : i≠j) :
    let Q := duo a c P (a+i) (a+j)
    Frame a c Q ∧ (∀ z, Q z → z<2*a+(c-2)) ∧ above a Q+2=above a P ∧ SameB a i j P Q ∧
      ∀ z, 2*a≤z → (Q z ↔ P z ∧ z<2*a+i ∧ z<2*a+j) := by
  have := s.width; have := s.offset
  intro Q
  refine ⟨duoFrame u.toFrame (by omega) (by omega),fun z p => u.bound z p.1.1,
    duoCount p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c,?_,?_⟩
  · intro z t; unfold Q; rw [duoBefore (by omega) (by omega)]; simp
  intro z i'
  unfold Q; rw [duoEq]; apply and_congr_right; intro t
  have := u.bound _ t; unfold D; omega

theorem bTrim (s : Size a c) (u : Core a c r P) (p : P (a+i)) (q : P (a+j))
    (l : i<a) (h : j<a) (n : i≠j) (k : 0<t) (z : t≤r) (m : t≤i) (b : t≤j)
    (short : ∀ z, 2*a+t≤z → P z → z≥2*a+i ∨ z≥2*a+j) :
    Core a c t (duo a c P (a+i) (a+j)) ∧ T a (duo a c P (a+i) (a+j)) a=t := by
  have := s.width; have := s.offset; have := u.le
  obtain ⟨f,g,_,_,e⟩ := bPair s u p q l h n
  have lo : ∀ y, y<t → duo a c P (a+i) (a+j) (2*a+y) := by
    intro y k; exact (e _ (by omega)).mpr ⟨u.before y (by omega),by omega⟩
  have hi : ∀ y, 2*a+t≤y → ¬duo a c P (a+i) (a+j) y := by
    intro y l v; have h := (e y (by omega)).mp v; have g := short y l h.1; omega
  refine ⟨⟨f,g,k,by omega,lo,hi _ (by omega)⟩,?_⟩
  unfold T
  rw [Gap.add _ (j:=2*a+t) (by omega) (by omega),
    pop0 (l:=2*a+t) (by intro y i _; exact hi y i),
    popfull (by intro y i j; rw [←Nat.add_sub_of_le i]; exact lo _ (by omega))]; omega

theorem bKeep (s : Size a c) (u : Core a c r P) (p : P (a+i)) (q : P (a+j))
    (l : i<a) (h : j<a) (n : i≠j) (m : r≤i) (b : r≤j)
    (keep : ∀ z, 2*a≤z → P z → z<2*a+i ∧ z<2*a+j) :
    Core a c r (duo a c P (a+i) (a+j)) ∧ T a (duo a c P (a+i) (a+j)) a=T a P a := by
  obtain ⟨f,g,_,_,e⟩ := bPair s u p q l h n
  refine ⟨⟨f,g,u.pos,u.le,?_,fun h => u.absent h.1.1⟩,?_⟩
  · intro y k; exact (e _ (by omega)).mpr ⟨u.before _ k,by omega⟩
  exact popEq (by intro y i _; rw [e y i]; exact ⟨And.left,fun p => ⟨p,keep _ i p⟩⟩)

theorem returnB (s : Size a c) (p : P (a+j)) (_i' : i<a) (j' : j<a) (k : i≠j)
    (f : I (duo a c P (a+i) (a+j))) : Answer a c I (cut a c P (a+i)) :=
  by have := s.width; exact .inr ⟨_,survives p (by omega) (by omega),f⟩

theorem mixed (s : Size a c) (hh : HallLaw a c) (v : Core a c r P)
    (b : above a P%2=1) (e : T a P a%2=1)
    (i' : c-2≤i) (k : i<a) (p : P (a+i)) :
    Loss a c off (duo a c P (a+i) (2*a)) := by
  have := s.width; have := s.offset
  have q : cut a c P (a+i) (2*a) := survives v.c0 (by omega) (by omega)
  have bb : above a (cut a c P (a+i))+1=above a P := dPop (by omega) (by omega) (by omega) p
  have cc : T a (cut a c P (a+i)) a=T a P a := by
    apply popEq; intro z j l; rw [takeBC s v k _ j]
    exact ⟨And.left,fun w => ⟨w,by have := v.bound _ w; omega⟩⟩
  have ec : T a (duo a c P (a+i) (2*a)) a+1=T a (cut a c P (a+i)) a :=
    dPop (by omega) (by omega) (by omega) q
  refine hh.near (duoFrame v.toFrame (by omega) (by omega)) ?_
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (v.b0 s))
    (fun w => w.2 (.inl rfl)) ?_ (by omega)
  · intro z w; have := v.bound _ w.1.1; unfold NearPass.k; omega
  rw [show above a (duo a c P (a+i) (2*a))=above a (cut a c P (a+i)) from
    cPop (by omega) (by omega)]; omega

#print axioms bTrim
#print axioms mixed
end
end NearPass.Guarded

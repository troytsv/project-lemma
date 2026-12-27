import CoastPassXOdd
import CoastPassLagShape
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem holeCount (P : Board) {L R t i : Nat} (l : L≤t) (u : t≤R) (e : L≤i)
    (f : ∀ z, L≤z → z<R → (P z ↔ z<t ∧ z≠i)) :
    pop P L R = t-L-(if i<t then 1 else 0) := by
  by_cases b : i<t
  · have g := popDrop (P:=fun z=>z<t) (Q:=P) e (by omega : i<R) b f
    rw [Tandem.stripCount (fun z=>z<t) (Nat.le_refl _) l u (by intros;omega)] at g
    rw [ite_eq_left b];omega
  rw [ite_eq_right b,Nat.sub_zero]
  exact Tandem.stripCount _ (Nat.le_refl _) l u (by intro z a d;rw [f z a d];omega)

structure Shift (a n i j t : Nat) (P : Board) : Prop where
  il : 4≤i
  ij : i<j
  ev : i%2=0
  l : 3≤j
  u : j+3≤n
  o : j%2=1
  e : (t<i ∧ t%2=1) ∨ (i≤t ∧ t%2=0)
  tl : 1≤t
  tu : t<j
  low : ∀ z, z≤t → P (3*a+z)
  pinned : P (3*a+i)
  paired : ∀ z, 2≤z → z<j → ((z<i ∧ z%2=0) ∨ (i<z ∧ z%2=1)) →
      (P (3*a+z) ↔ P (3*a+z+1))
  upper : ∀ z, j≤z → z<a → (P (3*a+z) ↔ z≠j ∧ z≠n-1 ∧ z≠a-1)
  top : ∀ z, P (4*a+z) ↔ z≤t ∧ z≠i
  debt : pop (CrestPass.hole a P) 1 (a+1)%2=1

theorem Shift.cardX (v : Shift a n i j t P) :
    pop P (4*a+1) (4*a+n+1)%2=1 := by
  have :=v.l;have :=v.u;have :=v.o;have :=v.tl;have :=v.tu;have :=v.e
  have :=v.il;have :=v.ij;have :=v.ev
  rw [holeCount P (by omega : 4*a+1≤4*a+t+1) (by omega) (by omega : 4*a+1≤4*a+i) (by
    intro z l u;obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤z)
    rw [v.top];omega)]
  split <;> omega

theorem Shift.alone (sz : Bounds a c k n) (v : Shift a n i j t P)
    (l : 3*a<x) (r : 4*a<y) :
    pop (CrestPass.hole a (duo a c P x y)) (n+1) (k+1) ≤ 2 := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  have :=v.l;have :=v.u;have :=v.o;have :=v.tl;have :=v.tu;have :=v.e
  have :=v.il;have :=v.ij;have :=v.ev
  apply CrestPass.maxTwo (i:=n+1) (j:=x-3*a)
  intro z b d e
  apply Classical.byContradiction;intro fail
  exact e ⟨⟨(v.upper z (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩

theorem Shift.onX (sz : Bounds a c k n) (v : Shift a n i j t P)
    (f : Room a c (3*a) P) (x : Nat) (b : 4*a<x) : ¬goodAt a c off P x := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  have :=v.l;have :=v.u;have :=v.o;have :=v.tl;have :=v.tu;have :=v.e
  have :=v.il;have :=v.ij;have :=v.ev
  rintro ⟨p,h⟩
  have x' : x≤4*a+t := by
    obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (show 4*a≤x by omega)
    have :=(v.top r).mp p;omega
  have q : P (4*a) := by have g:=v.top 0;rw [Nat.add_zero] at g;rw [g];omega
  have no : ¬P (3*a+k+n) := by rw [Nat.add_assoc,v.upper _ (by omega) (by omega)];omega
  apply (recursion.mp h).2
  refine ⟨4*a,⟨q,by unfold D;omega⟩,?_⟩
  change Loss a c off (duo a c P x (4*a))
  rw [swapped]
  refine xMatch sz (CrestPass.kept sz.toSize f (by omega) (by omega))
    ⟨⟨v.low 0 (by omega),by unfold D;omega⟩,by unfold D;omega⟩
    ⟨⟨v.low 1 (by omega),by unfold D;omega⟩,by unfold D;omega⟩
    (iff_of_false (fun g=>g.1.2 (.inl rfl)) (fun g=>no g.1.1)) ?_ ?_
    (oddPlus (by omega) (by omega) q b (v.debt) c)
    (v.alone sz (by omega) b)
  · intro z p
    by_cases rz : z≤4*a
    · exact .inl rz
    obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤z)
    have :=(v.top r).mp p.1.1
    omega
  have e:=popDrop (Q:=duo a c P (4*a) x)
    (by omega : 4*a+1≤x) (by omega : x<4*a+n+1) p (by
      intro z l u;rw [duo_eq];unfold Gone D;exact and_congr_right fun _=>by omega)
  have :=v.cardX
  omega

theorem Shift.onQ (sz : Bounds a c k n) (v : Shift a n i j t P)
    (f : Room a c (3*a) P) (r : Nat) (b : 2≤r) (w : r≤a)
    (d : (r≤i ∧ r%2=0) ∨ (i<r ∧ r%2=1) ∨ t<r) : ¬goodAt a c off P (3*a+r) := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  have :=v.l;have :=v.u;have :=v.o;have :=v.tl;have :=v.tu;have :=v.e
  have :=v.il;have :=v.ij;have :=v.ev
  rintro ⟨p,h⟩
  have q :=(v.top 1).mpr (by omega)
  apply (recursion.mp h).2
  refine ⟨4*a+1,⟨q,by unfold D;omega⟩,?_⟩
  change Loss a c off (duo a c P (3*a+r) (4*a+1))
  refine xEven sz (CrestPass.kept sz.toSize f (by omega) (by omega))
    ⟨⟨v.low 0 (by omega),by unfold D;omega⟩,by unfold D;omega⟩
    ⟨⟨v.low 1 (by omega),by unfold D;omega⟩,by unfold D;omega⟩ ?_ ?_
    (oddPlus (by omega) (by omega) p (by omega) (v.debt) c)
    (v.alone sz (by omega) (by omega))
  · intro z p
    by_cases rz : z≤4*a
    · exact .inl rz
    obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤z)
    have :=(v.top r).mp p.1.1
    have u:=p.2;unfold D at u
    omega
  rw [holeCount _ (by omega : 4*a+2≤4*a+min r (t+1)) (by omega) (by omega : 4*a+2≤4*a+i) (by
    intro z l u;obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤z)
    rw [duo_eq,v.top];unfold Gone D;omega)]
  split <;> omega

#print axioms Shift.onX
#print axioms Shift.onQ
end
end Screen.Coast.Narrow

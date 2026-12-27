import CoastPassXOdd
import CoastPassShift
import DuoPassJGuardAlt
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

structure Bridge (a n i j t : Nat) (P : Board) : Prop where
  il : 4≤i
  ij : i<j
  ev : i%2=0
  l : 3≤j
  u : j<n
  o : j%2=1
  e : (t<i ∧ t%2=1) ∨ (i≤t ∧ t%2=0)
  tl : 1≤t
  tu : t<j
  low : ∀ z, z≤t → P (3*a+z)
  pinned : P (3*a+i)
  paired : ∀ z, 2≤z → z<j → ((z<i ∧ z%2=0) ∨ (i<z ∧ z%2=1)) →
      (P (3*a+z) ↔ P (3*a+z+1))
  upper : ∀ z, j≤z → z<a → (P (3*a+z) ↔ z≠j ∧ z≠n+1)
  top : ∀ z, P (4*a+z) ↔ 1≤z ∧ z≤t ∧ z≠i
  debt : pop (CrestPass.hole a P) 1 (a+1)%2=1

theorem Bridge.cardX (v : Bridge a n i j t P) :
    pop P (4*a+1) (4*a+n+1)%2=1 := by
  have :=v.l;have :=v.u;have :=v.o;have :=v.tl;have :=v.tu;have :=v.e
  have :=v.il;have :=v.ij;have :=v.ev
  rw [holeCount P (by omega : 4*a+1≤4*a+t+1) (by omega) (by omega : 4*a+1≤4*a+i) (by
    intro z l u;obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤z)
    rw [v.top];omega)]
  split <;> omega

theorem Bridge.alone (sz : Bounds a c k n) (v : Bridge a n i j t P)
    (l : 3*a<x) (r : 4*a<y) :
    pop (CrestPass.hole a (duo a c P x y)) (n+1) (k+1) ≤ 2 := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  have :=v.l;have :=v.u;have :=v.o;have :=v.tl;have :=v.tu;have :=v.e
  have :=v.il;have :=v.ij;have :=v.ev
  apply CrestPass.maxTwo (i:=n+1) (j:=x-3*a)
  intro z b d e
  apply Classical.byContradiction;intro fail
  exact e ⟨⟨(v.upper z (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩

theorem Bridge.onX (sz : Bounds a c k n) (v : Bridge a n i j t P)
    (f : Room a c (3*a) P) (x : Nat) (b : 4*a<x) : ¬goodAt a c off P x := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  have :=v.l;have :=v.u;have :=v.o;have :=v.tl;have :=v.tu;have :=v.e
  have :=v.il;have :=v.ij;have :=v.ev
  rintro ⟨p,h⟩
  have x' : x≤4*a+t := by
    obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (show 4*a≤x by omega)
    have :=(v.top r).mp p;omega
  have q : P (3*a+k+n) := by rw [Nat.add_assoc];exact (v.upper _ (by omega) (by omega)).mpr (by omega)
  have no : ¬P (4*a) := by have g:=v.top 0;rw [Nat.add_zero] at g;rw [g];omega
  apply (recursion.mp h).2
  refine ⟨3*a+k+n,⟨q,by unfold D;omega⟩,?_⟩
  change Loss a c off (duo a c P x (3*a+k+n))
  rw [swapped]
  refine xMatch sz (CrestPass.kept sz.toSize f (by omega) (by omega))
    ⟨⟨v.low 0 (by omega),by unfold D;omega⟩,by unfold D;omega⟩
    ⟨⟨v.low 1 (by omega),by unfold D;omega⟩,by unfold D;omega⟩
    (iff_of_false (fun g=>no g.1.1) (fun g=>g.1.2 (.inl rfl))) ?_ ?_
    (oddPlus (by omega) (by omega) q b (v.debt) c)
    (v.alone sz (by omega) b)
  · intro z p
    by_cases rz : z≤4*a
    · exact .inl rz
    obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤z)
    have :=(v.top r).mp p.1.1
    omega
  have e:=popDrop (Q:=duo a c P (3*a+k+n) x)
    (by omega : 4*a+1≤x) (by omega : x<4*a+n+1) p (by
      intro z l u;rw [duo_eq];unfold Gone D;exact and_congr_right fun _=>by omega)
  have :=v.cardX
  omega

theorem Bridge.onQ (sz : Bounds a c k n) (v : Bridge a n i j t P)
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

theorem Bridge.peel (sz : Bounds a c k n) (v : Bridge a n i j t P)
    (r : Nat) (l : 3≤r) (u : r≤t) (e : (r<i ∧ r%2=1) ∨ (i<r ∧ r%2=0)) :
    Bridge a n i j (r-2) (duo a c P (3*a+r) (3*a+(r-1))) := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  have :=v.l;have :=v.u;have :=v.o;have :=v.tl;have :=v.tu;have :=v.e
  have :=v.il;have :=v.ij;have :=v.ev
  refine ⟨v.il,v.ij,v.ev,v.l,v.u,v.o,by omega,by omega,by omega,?_,?_,?_,?_,?_,?_⟩
  · intro z b
    exact ⟨⟨v.low z (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  · exact ⟨⟨v.pinned,by unfold D;omega⟩,by unfold D;omega⟩
  · intro z b d w
    rw [duo_eq,duo_eq,v.paired z b d w]
    unfold Gone D
    exact and_congr_right fun _=>by omega
  · intro z b d
    rw [duo_eq,v.upper z b d]
    unfold Gone D;omega
  · intro z
    rw [duo_eq,v.top];unfold Gone D;omega
  have a':=toggle (a:=a) (by omega) (by omega) (v.low _ u) c
  have b':=toggle (a:=a) (by omega) (by omega)
    (show cut a c P (3*a+r) (3*a+(r-1)) from ⟨v.low _ (by omega),by unfold D;omega⟩) c
  unfold duo;have :=v.debt;omega

theorem Bridge.loss (sz : Bounds a c k n)
    (v : Bridge a n i j t P) (f : Room a c (3*a) P) :
    Loss a c off P := by
  induction t using Nat.strongRecOn generalizing P with
  | ind t ih =>
    have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
    have :=v.l;have :=v.u;have :=v.o;have :=v.tl;have :=v.tu;have :=v.e
    have :=v.il;have :=v.ij;have :=v.ev
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,h⟩
    by_cases l : x≤3*a
    · exact allLow sz f (v.low 0 (by omega)) (v.low 1 (by omega))
        ((v.upper _ (by omega) (by omega)).mpr (by omega)) x l ⟨p,h⟩
    by_cases u : 4*a<x
    · exact v.onX sz f x u ⟨p,h⟩
    obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
    by_cases q : r=1
    · subst r
      exact Screen.DuoPass.Y.Jump.mixedGuard sz f v.il v.ij v.ev v.u v.o (v.low 0 (by omega))
        v.pinned v.paired v.upper (fun z q=>by have :=(v.top z).mp q;omega) ⟨p,h⟩
    have r' : r≤a := by omega
    by_cases w : (r≤i ∧ r%2=0) ∨ (i<r ∧ r%2=1) ∨ t<r
    · exact v.onQ sz f r (by omega) r' w ⟨p,h⟩
    apply (recursion.mp h).2
    refine ⟨3*a+(r-1),⟨v.low _ (by omega),by unfold D;omega⟩,?_⟩
    exact ih _ (by omega : r-2<t) (v.peel sz r (by omega) (by omega) (by omega))
      (CrestPass.kept sz.toSize f (by omega) (by omega))


#print axioms Bridge.loss
end
end Screen.Coast.Narrow



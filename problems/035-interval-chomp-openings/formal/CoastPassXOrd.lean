import CoastPassXDebt
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem oddPlus (l : 3*a<x) (u : x≤4*a) (p : P x) (h : 4*a<y)
    (d : pop (CrestPass.hole a P) 1 (a+1)%2=1) (c : Nat) :
    pop (CrestPass.hole a (duo a c P x y)) 1 (a+1)%2=0 := by
  rw [popEq (Q:=CrestPass.hole a (cut a c P x))]
  · rw [←toggle l u p c];omega
  intro i e r
  unfold CrestPass.hole
  exact not_congr ⟨fun p=>p.1,fun p=>⟨p,by unfold D;omega⟩⟩

theorem Archway.alone (sz : Bounds a c k n) (v : Archway a n j t P)
    (l : 3*a<x) (r : 4*a<y) :
    pop (CrestPass.hole a (duo a c P x y)) (n+1) (k+1) ≤ 2 := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  have :=v.l;have :=v.u;have :=v.o;have :=v.tl;have :=v.tu;have :=v.e
  apply CrestPass.maxTwo (i:=n+1) (j:=x-3*a)
  intro z b d e
  apply Classical.byContradiction;intro fail
  exact e ⟨⟨(v.upper z (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩

theorem Archway.onX (sz : Bounds a c k n) (v : Archway a n j t P)
    (f : Room a c (3*a) P) (x : Nat) (b : 4*a<x) : ¬goodAt a c off P x := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  have :=v.l;have :=v.u;have :=v.o;have :=v.tl;have :=v.tu;have :=v.e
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
    (oddPlus (by omega) (by omega) q b (v.debt sz) c)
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
  have :=v.cardX sz
  omega

theorem Archway.onQ (sz : Bounds a c k n) (v : Archway a n j t P)
    (f : Room a c (3*a) P) (r : Nat) (b : 2≤r) (w : r<a)
    (d : r=2 ∨ r%2=1 ∨ t<r) : ¬goodAt a c off P (3*a+r) := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  have :=v.l;have :=v.u;have :=v.o;have :=v.tl;have :=v.tu;have :=v.e
  rintro ⟨p,h⟩
  have q :=(v.top 1).mpr (by omega)
  apply (recursion.mp h).2
  refine ⟨4*a+1,⟨q,by unfold D;omega⟩,?_⟩
  change Loss a c off (duo a c P (3*a+r) (4*a+1))
  refine xEven sz (CrestPass.kept sz.toSize f (by omega) (by omega))
    ⟨⟨v.low 0 (by omega),by unfold D;omega⟩,by unfold D;omega⟩
    ⟨⟨v.low 1 (by omega),by unfold D;omega⟩,by unfold D;omega⟩ ?_ ?_
    (oddPlus (by omega) (by omega) p (by omega) (v.debt sz) c)
    (v.alone sz (by omega) (by omega))
  · intro z p
    by_cases rz : z≤4*a
    · exact .inl rz
    obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤z)
    have :=(v.top r).mp p.1.1
    have u:=p.2;unfold D at u
    omega
  have g (i) (l : 2≤i) (u : i≤n) :
      duo a c P (3*a+r) (4*a+1) (4*a+i) ↔ 3≤i ∧ i≤t ∧ i<r := by
    rw [duo_eq,v.top];unfold Gone D;omega
  let m:=4*a+max 3 (min (t+1) r)
  have lm : 4*a+3≤m := by unfold m;omega
  have um : m≤4*a+n+1 := by unfold m;omega
  rw [Rim.popAdd _ (by omega : 4*a+2≤4*a+3) (by omega),
    pop0 (by
      intro z l u;rw [show z=4*a+2 by omega,g 2 (by omega) (by omega)];omega),
    Rim.popAdd _ lm um, popfull (by
      intro z l u;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤z)
      rw [g i (by omega) (by omega)];unfold m at u;omega),
    pop0 (by
      intro z l u;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤z)
      rw [g i (by omega) (by omega)];unfold m at l;omega)]
  unfold m;omega

#print axioms Archway.onQ
#print axioms Archway.onX
end
end Screen.Coast.Narrow

import CoastPassXOdd
import DuoPassJDefs
import DuoPassYPairsCount
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

structure Backway (a n j t : Nat) (P : Board) : Prop where
  l : 3≤j
  u : j+3≤n
  o : j%2=1
  e : t%2=0
  tl : 2≤t
  tu : t<j
  low : ∀ z, z≤t → P (3*a+z)
  paired : ∀ z, 3≤z → z<j → z%2=1 → (P (3*a+z) ↔ P (3*a+z+1))
  upper : ∀ z, j≤z → z<a → (P (3*a+z) ↔ z≠j ∧ z≠n-1 ∧ z≠a-1)
  top : ∀ z, P (4*a+z) ↔ z≤t ∧ z≠2

theorem Backway.debt (sz : Bounds a c k n) (v : Backway a n j t P) :
    pop (CrestPass.hole a P) 1 (a+1)%2=1 := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  have :=v.l;have :=v.u;have :=v.o;have :=v.tl
  have f := Screen.DuoPass.Y.pairedCount (CrestPass.hole a P) 3 ((j-3)/2) (by
    intro i u
    unfold CrestPass.hole
    rw [←Nat.add_assoc (3*a) (3+2*i)]
    exact not_congr (v.paired _ (by omega) (by omega) (by omega)))
  rw [show 3+2*((j-3)/2)=j by omega] at f
  have z : pop (CrestPass.hole a P) j a = 3 := by
    have h (x) (l : j≤x) (u : x<a) : CrestPass.hole a P x ↔ x=j ∨ x=n-1 ∨ x=a-1 := by
      unfold CrestPass.hole;rw [v.upper _ l u];omega
    have q :=popDrop (P:=CrestPass.hole a P) (Q:=fun x=>x=n-1 ∨ x=a-1)
      (Nat.le_refl j) (by omega : j<a) ((h j (by omega) (by omega)).mpr (.inl rfl))
      (by intro i l u;rw [h _ l u];omega)
    have d:=popDrop (P:=fun x=>x=n-1 ∨ x=a-1) (Q:=fun x=>x=a-1)
      (by omega : j≤n-1) (by omega : n-1<a) (.inl rfl) (by intro i l u;omega)
    rw [popSingle (x:=a-1) (P:=fun x=>x=a-1) (by omega) (by omega) rfl (by intro _ _ _;exact id)] at d
    omega
  have q : ¬CrestPass.hole a P a := by
    unfold CrestPass.hole
    rw [show 3*a+a=4*a+0 by omega,v.top];omega
  rw [grow _ (by omega),bit0 q,Rim.popAdd _ (by decide : 1≤3) (by omega),
    pop0 (by intro i l u h;exact h (v.low i (by omega))),Rim.popAdd _ (by omega : 3≤j) (by omega),z]
  omega

theorem Backway.cardX (_sz : Bounds a c k n) (v : Backway a n j t P) :
    pop P (4*a+1) (4*a+n+1)+1=t := by
  have :=v.tl;have :=v.tu;have :=v.u
  have h:=popDrop (P:=fun z=>z≤4*a+t) (Q:=P) (x:=4*a+2)
    (by omega : 4*a+1≤4*a+2) (by omega : 4*a+2<4*a+n+1) (by omega)
    (by
      intro z l u
      obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤z)
      rw [v.top];omega)
  rw [Rim.popAdd (fun z=>z≤4*a+t) (by omega : 4*a+1≤4*a+t+1) (by omega), popfull (P:=fun z=>z≤4*a+t) (by intro z l u;omega),
    pop0 (P:=fun z=>z≤4*a+t) (by intro z l u;omega)] at h
  exact h.trans (by omega)

#print axioms Backway.debt
#print axioms Backway.cardX
theorem Backway.alone (sz : Bounds a c k n) (v : Backway a n j t P)
    (l : 3*a<x) (r : 4*a<y) :
    pop (CrestPass.hole a (duo a c P x y)) (n+1) (k+1) ≤ 2 := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  have :=v.l;have :=v.u;have :=v.o;have :=v.tl;have :=v.tu;have :=v.e
  apply CrestPass.maxTwo (i:=n+1) (j:=x-3*a)
  intro z b d e
  apply Classical.byContradiction;intro fail
  exact e ⟨⟨(v.upper z (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩

theorem Backway.onX (sz : Bounds a c k n) (v : Backway a n j t P)
    (f : Room a c (3*a) P) (x : Nat) (b : 4*a<x) : ¬goodAt a c off P x := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  have :=v.l;have :=v.u;have :=v.o;have :=v.tl;have :=v.tu;have :=v.e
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
    (oddPlus (by omega) (by omega) q b (v.debt sz) c)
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
  have :=v.cardX sz
  omega

theorem Backway.onQ (sz : Bounds a c k n) (v : Backway a n j t P)
    (f : Room a c (3*a) P) (r : Nat) (b : 2≤r) (w : r≤a)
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

#print axioms Backway.onQ
#print axioms Backway.onX
end
end Screen.Coast.Narrow





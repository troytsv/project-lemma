import ZeroPassPaired
import CoastPassXMatch
import CoastPassUniversal
namespace Screen.DuoPass.FifthHigh.Third
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast
noncomputable section
variable {a c k m i j x y z u v : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

private theorem stockParity (s : Bounds a c k m) (l : 3≤j) (u : j≤m-3)
    (q : ∀ z,z≤a → (P (3*a+z) ↔ z≠j ∧ z<k+m-1)) : Narrow.even a P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  unfold Narrow.even
  rw [Rim.popAdd _ (j:=k+m-1) (by omega) (by omega)]
  rw [popSingle (x:=j) (by omega) (by omega)
    (by rw [CrestPass.hole,q _ (by omega)];omega)
    (by intro z b t p;rw [CrestPass.hole,q _ (by omega)] at p;omega),
    popfull (by intro z b t;rw [CrestPass.hole,q _ (by omega)];omega)]
  omega

private theorem innerPair (s : Bounds a c k m) (l : 3≤j) (u : j≤m-3)
    (f : Room a c (3*a) P)
    (q : ∀ z,z≤a → (P (3*a+z) ↔ z≠j ∧ z<k+m-1))
    (top : ∀ z,P z → 4*a<z → (z<4*a+j) ∨ (4*a+k+j<z ∧ z<5*a-2))
    (y : pop P (4*a+k+j+1) (5*a-2)%2=0)
    (b : 2≤i) (d : i<j) :
    Answer a c P (3*a+i) (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let R := duo a c P (3*a+i) (3*a+1)
  have t : ∀ z,z≤a → (R (3*a+z) ↔ z≠j ∧ z<k+m-1 ∧ z≠i ∧ z≠1) := by
    intro z h;unfold R;rw [duo_eq,q z h];unfold Gone D;omega
  have p := (q i (by omega)).mpr (by omega)
  have e := (q 1 (by omega)).mpr (by omega)
  refine ⟨p,⟨e,by unfold D;omega⟩,
    paired (P:=R) s (kept s.toSize f (by omega) (by omega))
      ((t 0 (by omega)).mpr (by omega))
      (by rw [t _ (by omega)];omega)
      (fun z b d=>(t _ (by omega)).mpr (by omega)) ?_
      (Narrow.two (by omega) (by omega) (by omega) (by omega) p e (by omega)
        (stockParity s l u q) c) ?_ ?_ ?_⟩
  · intro z p b;have :=top _ p.1.1 b;have :=p.2;unfold D at this;omega
  · rw [popEq (Q:=P) (by
      intro z b d;unfold R;rw [duo_eq];apply and_iff_left_of_imp;intro p
      have :=top _ p (by omega);unfold Gone D;omega)]
    rw [Rim.popAdd _ (j:=4*a+k+j+1) (by omega) (by omega),
        pop0 (r:=4*a+k+j+1) (by intro z b d p;have :=top _ p (by omega);omega),
        Rim.popAdd _ (l:=4*a+k+j+1) (j:=5*a-2) (by omega) (by omega),
        pop0 (l:=5*a-2) (by intro z b d p;have :=top _ p (by omega);omega)]
    omega
  · rw [show 4*a=3*a+a by omega,t _ (by omega),t _ (by omega)];omega
  intro p;have :=top _ p.1.1 (by omega);omega

private theorem outerPair (s : Bounds a c k m) (l : 3≤j) (u : j≤m-3)
    (f : Room a c (3*a) P)
    (q : ∀ z,z≤a → (P (3*a+z) ↔ z≠j ∧ z<k+m-1))
    (top : ∀ z,P z → 4*a<z → (z<4*a+j) ∨ (4*a+k+j<z ∧ z<5*a-2))
    (x : pop P (4*a+1) (4*a+j)%2=0)
    (b : j<i) (d : i<k+m-1) (p : P (3*a+i)) :
    ¬goodAt a c off P (3*a+i) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have r : ∃ v,m<v ∧ v≤k ∧ i≠v := by
    by_cases e : i=m+1
    · exact ⟨m+2,by omega⟩
    exact ⟨m+1,by omega⟩
  obtain ⟨v,bv,cv,n⟩:=r
  let R := duo a c P (3*a+i) (3*a+v)
  have t : ∀ z,z≤a → (R (3*a+z) ↔ z≠j ∧ z<k+m-1 ∧ z≠i ∧ z≠v) := by
    intro z h;unfold R;rw [duo_eq,q z h];unfold Gone D;omega
  have e := (q v (by omega)).mpr (by omega)
  rintro ⟨_,h⟩
  apply (Interval.recursion.mp h).2
  refine ⟨3*a+v,⟨e,by unfold D;omega⟩,
    Narrow.xMatch (P:=R) s (kept s.toSize f (by omega) (by omega))
      ((t 0 (by omega)).mpr (by omega))
      ((t 1 (by omega)).mpr (by omega)) ?_ ?_ ?_
      (Narrow.two (by omega) (by omega) (by omega) (by omega) p e (by omega)
        (stockParity s l u q) c) ?_⟩
  · rw [show 4*a=3*a+a by omega,Nat.add_assoc (3*a) k m,t _ (by omega),t _ (by omega)];omega
  · intro z g;have :=top _ g.1.1;have :=g.2;unfold D at this;omega
  · rw [popEq (Q:=P) (by
      intro z b d;unfold R;rw [duo_eq];apply and_iff_left_of_imp;intro p
      have :=top _ p (by omega);unfold Gone D;omega)]
    rw [Rim.popAdd _ (j:=4*a+j) (by omega) (by omega),
        pop0 (l:=4*a+j) (by intro z b d p;have :=top _ p (by omega);omega)]
    omega
  apply maxTwo (i:=i) (j:=v)
  intro z b d p;rw [CrestPass.hole,t _ (by omega)] at p;omega

theorem shearDryLow (s : Bounds a c k m) (l : 3≤j) (u : j≤m-3)
    (f : Room a c (3*a) P)
    (q : ∀ z,z≤a → (P (3*a+z) ↔ z≠j ∧ z<k+m-1))
    (top : ∀ z,P z → 4*a<z → (z<4*a+j) ∨ (4*a+k+j<z ∧ z<5*a-2))
    (x : pop P (4*a+1) (4*a+j)%2=0)
    (y : pop P (4*a+k+j+1) (5*a-2)%2=0) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  induction t : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind n ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨z,p,h⟩
    by_cases b : z≤3*a
    · exact Narrow.allLow s f ((q 0 (by omega)).mpr (by omega))
        ((q 1 (by omega)).mpr (by omega)) ((q _ (by omega)).mpr (by omega)) z b ⟨p,h⟩
    by_cases d : z≤4*a
    · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤z)
      have := (q _ (by omega)).mp p
      by_cases e : i=1
      · subst i;exact ((innerPair s l u f q top y (i:=2) (by omega) (by omega)).flip
          (by unfold D;omega)).reject ⟨p,h⟩
      by_cases e : i<j
      · exact (innerPair s l u f q top y (by omega) e).reject ⟨p,h⟩
      exact outerPair s l u f q top x (by omega) (by omega) p ⟨p,h⟩
    have bnd := top _ p (by omega)
    have mte : ∃ v,P v ∧ z≠v ∧ ((4*a<v ∧ v<4*a+j ∧ z<4*a+j) ∨
        (4*a+k+j<v ∧ v<5*a-2 ∧ 4*a+k+j<z)) := by
      rcases bnd with g|g
      · obtain ⟨v,v1,v2,w,e⟩:=popOther (by omega) g p x
        exact ⟨v,w,by omega,.inl (by omega)⟩
      obtain ⟨v,v1,v2,w,e⟩:=popOther (by omega) g.2 p y
      exact ⟨v,w,by omega,.inr (by omega)⟩
    obtain ⟨v,w,e,g⟩:=mte
    obtain ⟨m,r,both⟩:=Narrow.upperPair (a:=a) (by omega) (by omega) (by omega) (by omega) p w e c
    have dec := size_down (Q:=duo a c P z v) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
    apply (Interval.recursion.mp h).2
    refine ⟨v,⟨w,by unfold D;omega⟩,?_⟩
    change Loss a c off (duo a c P z v)
    refine ih _ (t ▸ dec) (kept s.toSize f (by omega) (by omega))
      (fun i h=>(m _ (by omega)).trans (q i h)) (fun _ p=>top _ p.1.1) ?_ ?_ rfl
    · rcases g with g|g
      · have :=both (4*a+1) (4*a+j) (by omega) (by omega) (by omega) (by omega) (by omega);omega
      rw [popEq (Q:=P) (by intro u j k;rw [r _ (by omega),and_iff_left (by omega)])]
      exact x
    rcases g with g|g
    · rw [popEq (Q:=P) (by intro u j k;rw [r _ (by omega),and_iff_left (by omega)])]
      exact y
    have :=both (4*a+k+j+1) (5*a-2) (by omega) (by omega) (by omega) (by omega) (by omega);omega

#print axioms shearDryLow

end
end Screen.DuoPass.FifthHigh.Third



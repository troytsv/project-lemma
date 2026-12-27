import EdgeFifthLineFree
namespace Screen.DuoPass.EdgeFifth.Solo
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Current.Wide.Arch.CoastPass
noncomputable section
variable {a c k m i j u v l b x y : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

structure Shift (a c k m u : Nat) (P : Board) : Prop extends Line a c k m u P where
  odd : mass a k P (m-2)%2=1
  present : P (3*a+3)
  absent : ¬P (3*a+4)
  twin : ∀ z, 5≤z → z+1<u → z%2=1 → (P (3*a+z) ↔ P (3*a+(z+1)))

def free (k m u l i : Nat) := (l≤i ∧ i<u) ∨ (k+u<i ∧ i≤k+(m-2))

theorem Line.keptPair (s : Bounds a c k m) (p : Line a c k m u P)
    (px : P (3*a+i)) (py : P (3*a+j)) (ix : rear k m u i) (jy : rear k m u j)
    (ne : i≠j) (odd : mass a k P (m-2)%2=1) :
    let R := Interval.duo a c P (3*a+i) (3*a+j)
    cut a c P (3*a+i) (3*a+j) ∧ Line a c k m u R ∧ mass a k R (m-2)%2=1 ∧
    ∀ z, z≤m → (R (3*a+z) ↔ P (3*a+z) ∧ z≠i ∧ z≠j) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=p.low;have :=p.high
  have d : cut a c P (3*a+i) (3*a+j) := by
    unfold rear at ix jy
    exact ⟨py,by unfold D;omega⟩
  have q:=p.keep s ix
  refine ⟨d,q.keep s jy,?_,?_⟩
  · have x:=p.shrink s ix px
    have y:=q.shrink s jy d
    unfold Interval.duo;omega
  intro z t
  unfold rear at ix jy
  unfold Interval.duo cut D
  rw [and_assoc];apply and_congr_right;intro _;omega

theorem choose {d : Nat} (l₀ : 3≤d) (od : d%2=1)
    (p : P (3*a+i)) (t : ∀ z, d≤z → z+1<u → z%2=1 → (P (3*a+z) ↔ P (3*a+(z+1))))
    (o : l%2=1) (h : l≤u) (_e : u≤l+1) (v : d≤i) (b : i<l) :
    ∃ j, P (3*a+j) ∧ rear k m u j ∧ i≠j ∧ d≤j ∧
      ∀ z, d≤z → z+1<u → z%2=1 → (z≠i ∧ z≠j ↔ z+1≠i ∧ z+1≠j) := by
  by_cases c : i%2=1
  · refine ⟨i+1,(t _ v (by omega) c).mp p,.inl (by omega),by omega,by omega,?_⟩
    intro z x y g;omega
  obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  refine ⟨i,(t _ (by omega) (by omega) (by omega)).mpr p,.inl (by omega),by omega,by omega,?_⟩
  intro z x y g;omega

theorem otherFree (s : Bounds a c k m) (p : P (3*a+i)) (v : free k m u l i)
    (h : 3≤l) (b : l≤u) (hi : u≤m-2)
    (count : (pop P (3*a+l) (3*a+u)+pop P (3*a+k+u+1) (3*a+k+(m-2)+1))%2=0) :
    ∃ j, P (3*a+j) ∧ free k m u l j ∧ i≠j := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  apply Classical.byContradiction
  intro no
  have only (z) (g : P z) (w : (3*a+l≤z ∧ z<3*a+u) ∨ (3*a+k+u+1≤z ∧ z<3*a+k+(m-2)+1)) : z=3*a+i := by
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤z)
    have : i=j := Classical.byContradiction fun d=>no ⟨j,g,by unfold free;omega,d⟩
    omega
  rcases v with v|v
  · rw [popSingle (by omega) (by omega) p (fun z x y g=>only z g (.inl ⟨x,y⟩)),
      pop0 (fun z x y g=>by have :=only z g (.inr ⟨x,y⟩);omega)] at count
    contradiction
  rw [pop0 (fun z x y g=>by have :=only z g (.inl ⟨x,y⟩);omega),
    popSingle (by omega) (by omega) p (fun z x y g=>only z g (.inr ⟨x,y⟩))] at count
  contradiction

theorem Lane.mate (s : Bounds a c k m) (p : Lane a c k m u P) (v : rear k m u i)
    (h : P (3*a+i)) (e : 2<u) :
    ∃ j, cut a c P (3*a+i) (3*a+j) ∧ Lane a c k m u (Interval.duo a c P (3*a+i) (3*a+j)) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=p.low;have :=p.high
  obtain ⟨l,ll,ol,lu,ul⟩ : ∃ l, 3≤l ∧ l%2=1 ∧ l≤u ∧ u≤l+1 :=
    ⟨u-((u+1)%2),by omega⟩
  obtain ⟨j,py,jy,d,same⟩ : ∃ j, P (3*a+j) ∧ rear k m u j ∧ i≠j ∧
      ∀ z, 3≤z → z+1<u → z%2=1 → (z≠i ∧ z≠j ↔ z+1≠i ∧ z+1≠j) := by
    by_cases f : free k m u l i
    · obtain ⟨j,q,g,d⟩:=otherFree s h f ll lu p.high (p.unpaired s ll ol lu ul)
      unfold free at f g
      refine ⟨j,q,by unfold rear;omega,d,?_⟩
      intro z x y b;omega
    unfold free at f
    unfold rear at v
    obtain ⟨j,q,g,d,_,r⟩:=choose (m:=m) (k:=k) (d:=3) (by omega) (by omega) h p.twin ol lu ul (by omega) (by omega)
    exact ⟨j,q,g,d,r⟩
  obtain ⟨cut,q,w,r⟩:=p.toLine.keptPair s h py v jy d p.odd
  refine ⟨j,cut,q,w,?_⟩
  intro z b g t
  rw [r _ (by omega),r _ (by omega),p.twin z b g t,same z b g t]
#print axioms Lane.mate
end
end Screen.DuoPass.EdgeFifth.Solo

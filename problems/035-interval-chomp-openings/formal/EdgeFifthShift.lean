import EdgeFifthShiftTwo
namespace Screen.DuoPass.EdgeFifth.Solo
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Current.Wide.Arch.CoastPass
noncomputable section
variable {a c k m i j u v l b x y : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

theorem Shift.extra (s : Bounds a c k m) (p : Shift a c k m u P)
    (v : 5≤l) (o : l%2=1) (h : l≤u) :
    ∃ j, free k m u l j ∧ P (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=p.low;have :=p.high;have :=s.e
  apply Classical.byContradiction
  intro no
  have q : pop P (3*a+5) (3*a+l)%2=0 := by
    rw [show 3*a+l=3*a+5+2*((l-5)/2) by omega]
    apply Y.pairedCount
    intro j b
    rw [Nat.add_assoc (3*a),Nat.add_assoc (3*a) _ 1]
    exact p.twin _ (by omega) (by omega) (by omega)
  have r : pop P (3*a+3) (3*a+5)=1 := by
    apply popSingle (by omega) (by omega) p.present
    intro z l u w
    rcases show z=3*a+3 ∨ z=3*a+4 by omega with d|rfl
    · exact d
    exact False.elim (p.absent w)
  have eq (z) : free k m u l z → ¬P (3*a+z) := fun f w=>no ⟨z,f,w⟩
  have odd:=p.odd
  unfold mass at odd
  rw [Rim.popAdd _ (j:=3*a+5) (by omega) (by omega),
      Rim.popAdd _ (j:=3*a+l) (by omega) (by omega : 3*a+l≤3*a+(m-2)+1),
      Rim.popAdd _ (j:=3*a+u) (by omega) (by omega : 3*a+u≤3*a+(m-2)+1),
      Rim.popAdd _ (j:=3*a+k+u+1) (by omega) (by omega : 3*a+k+u+1≤3*a+k+(m-2)+1),
      popfull (l:=3*a+u) (r:=3*a+(m-2)+1) (by
        intro z t w
        obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤z)
        exact p.center _ (by omega) (by omega)),
      popfull (l:=3*a+k+3) (r:=3*a+k+u+1) (by
        intro z t w
        obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤z)
        exact p.center _ (by omega) (by omega)),
      pop0 (l:=3*a+l) (by
        intro z t w
        obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤z)
        exact eq _ (.inl (by omega))),
      pop0 (l:=3*a+k+u+1) (by
        intro z t w
        obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤z)
        exact eq _ (.inr (by omega)))] at odd
  omega

theorem Shift.freeThree (s : Bounds a c k m) (p : Shift a c k m u P)
    (lo : 5≤l) (o : l%2=1) (h : l≤u) (v : u≤l+1)
    (r : free k m u l j) (py : P (3*a+j)) :
    Answer a c P (3*a+3) (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=p.low;have :=p.high
  unfold free at r
  obtain ⟨cut,q,w,t⟩:=p.toLine.keptPair s p.present py (.inl (by omega))
    (by unfold rear;omega) (by omega) p.odd
  refine ⟨p.present,cut,Lane.loss s ⟨q,w,?_⟩⟩
  intro z a1 b e
  rw [t _ (by omega),t _ (by omega)]
  by_cases g : z=3
  · subst z
    exact iff_of_false (fun v=>v.2.1 rfl) (fun v=>p.absent v.1)
  rw [p.twin _ (by omega) b e]
  apply and_congr_right;intro _;omega

theorem Shift.loss (s : Bounds a c k m) (p : Shift a c k m u P) : Loss a c off P := by
  induction t : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind n ih =>
    have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=p.low;have :=p.high
    have low : 5≤u := by
      by_cases l : 5≤u
      · exact l
      exact False.elim (p.absent (p.center _ (by omega) (by omega)))
    obtain ⟨l,ll,ol,lu,ul⟩ : ∃ l, 5≤l ∧ l%2=1 ∧ l≤u ∧ u≤l+1 :=
      ⟨u-((u+1)%2),by omega⟩
    refine p.toLine.done s p.odd (fun h=>(p.toLine.presentTwo s h p.present p.odd).reject) ?_
    intro i v h
    by_cases e : i=3
    · subst i
      obtain ⟨j,r,q⟩:=p.extra s ll ol lu
      exact (p.freeThree s ll ol lu ul r q).reject
    have d : i≠4 := by intro w;subst i; exact p.absent h
    by_cases e : free k m u l i
    · exact ((p.freeThree s ll ol lu ul e h).flip (by unfold D;omega)).reject
    unfold free at e
    have h1:=v
    unfold rear at h1
    obtain ⟨j,q,g,d,lo,same⟩:=choose (m:=m) (k:=k) (d:=5) (by omega) (by omega) h p.twin
      ol lu ul (by omega) (by omega)
    obtain ⟨cut,r,w,z⟩:=p.toLine.keptPair s h q v g d p.odd
    have dec :=size_down (Q:=Interval.duo a c P (3*a+i) (3*a+j))
      (fun _ q=>q.1.1) h (fun q=>q.1.2 (.inl rfl)) (5*a) (by omega)
    apply Answer.reject (y:=3*a+j)
    refine ⟨h,cut,ih _ (t ▸ dec) ⟨r,w,(z 3 (by omega)).mpr ⟨p.present,by omega⟩,
      fun v=>p.absent v.1.1,?_⟩ rfl⟩
    intro b y v l
    rw [z _ (by omega),z _ (by omega),p.twin b y v l,same b y v l]
#print axioms Shift.loss
end
end Screen.DuoPass.EdgeFifth.Solo

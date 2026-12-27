import DuoPassWLeft
import DuoPassWRight
import ZeroPassClose2
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Screen.Coast.Narrow
set_option maxRecDepth 5000
open Dawn
namespace Wing



open ZeroRead.Spur
variable {t L : Nat}

theorem Block.extend (s : Bounds a c k m) (p : Block a c k m L P)
    (l : L<j) (u : j<m) (e : j%2=0) :
    cut a c P (3*a+(k+j)) (3*a+(k+(j+1))) ∧
    Block a c k m (j+1) (duo a c P (3*a+(k+j)) (3*a+(k+(j+1)))) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=p.lo;have :=s.e
  let R:=duo a c P (3*a+(k+j)) (3*a+(k+(j+1)))
  have r : cut a c P (3*a+(k+j)) (3*a+(k+(j+1))):=⟨p.run _ (by omega) (by omega),by unfold D;omega⟩
  have ke (y) (l : 4*a≤y) (u : y<5*a) : R y ↔ P y := by
    unfold R;rw [duo_eq];apply and_iff_left_of_imp;intro q
    have b : y<4*a+k+L := by
      apply Nat.lt_of_not_ge;intro b
      exact p.gap (p.f.toReady.down s.toSize (by omega) q (by unfold D;omega))
    unfold Gone D;omega
  refine ⟨r,kept s.toSize p.f (by omega) (by omega),
    fun t v=>⟨⟨p.q _ v,by unfold D;omega⟩,by unfold D;omega⟩,by omega,by omega,by omega,
    fun q=>q.2 (.inl rfl),fun t r w=>⟨⟨p.run _ (by omega) w,by unfold D;omega⟩,by unfold D;omega⟩,
    (ke _ (by omega) (by omega)).mpr p.one,fun x t=>p.top _ t.1.1,?_,?_,?_⟩
  · unfold duo;rw [dual s r (by omega) (by omega),dual s (p.run _ l (by omega)) (by omega) (by omega)]
    have :=p.debt;omega
  · rw [popEq (Q:=P) (by intro y l u;apply ke <;> omega)]
    exact p.left
  rw [popEq (Q:=P) (by intro y l u;apply ke <;> omega)]
  exact p.right

theorem Block.later (s : Bounds a c k m) (p : Block a c k m L P)
    (q : P x) (l : 4*a+3≤x) :
    ∃ y,cut a c P x y ∧ Block a c k m L (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=p.hi
  have :=p.top _ q (by omega)
  obtain ⟨y,h,b,v,j⟩:∃ y, 4*a+3≤y ∧ y<5*a ∧ P y ∧ y≠x ∧
      (x<4*a+k+3 ↔ y<4*a+k+3) := by
    by_cases g : x<4*a+k+3
    · obtain ⟨y,h,b,v,j⟩:=popOther l g q p.left
      exact ⟨y,h,by omega,v,j,by omega⟩
    obtain ⟨y,h,b,v,j⟩:=popOther (by omega : 4*a+k+3≤x) (by omega : x<5*a) q p.right
    exact ⟨y,by omega,b,v,j,by omega⟩
  have d:=j.1;have o:=j.2
  refine ⟨y,⟨v,by unfold D;omega⟩,kept s.toSize p.f (by omega) (by omega),
    fun t g=>⟨⟨p.q _ g,by unfold D;omega⟩,by unfold D;omega⟩,p.lo,p.hi,p.odd,
    fun t=>p.gap t.1.1,fun t r w=>⟨⟨p.run _ r w,by unfold D;omega⟩,by unfold D;omega⟩,
    ⟨⟨p.one,by unfold D;omega⟩,by unfold D;omega⟩,fun _ t=>p.top _ t.1.1,?_,?_,?_⟩
  · unfold duo;rw [extra (by omega),extra (by omega)];exact p.debt
  · exact Fork.keepLeft q v d.symm l h (by omega) (by omega) o p.left
  exact Fork.keepRight q v d.symm (by omega) b (by omega) (by omega) o p.right

theorem Block.loss (s : Bounds a c k m) (p : Block a c k m L P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  induction n : count P (5*a) using Nat.strongRecOn generalizing P L with
  | ind v ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,q,d⟩
    by_cases b : x≤3*a
    · exact allLow s p.f (p.q 0 (by omega)) (p.q 1 (by omega)) (p.q (k-1) (by omega)) _ b ⟨q,d⟩
    by_cases t : 4*a≤x
    · rcases p.top x q t with rfl|⟨l,_,u⟩
      · exact ((p.pair s (by omega : 2≤2) (by omega)).flip (by unfold D;omega)).reject ⟨q,d⟩
      obtain ⟨y,r,w⟩:=p.later s q l
      have a':=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) q
        (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
      exact (Interval.recursion.mp d).2 ⟨_,r,ih _ (n ▸ a') w rfl⟩
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
    by_cases e : j=1
    · subst j;exact p.first s ⟨q,d⟩
    by_cases h : j≤3
    · exact (p.pair s (by omega) h).reject ⟨q,d⟩
    by_cases h : j≤m-2
    · exact p.lower s (by omega) h ⟨q,d⟩
    by_cases h : j≤k+3
    · exact p.middle s (by omega) h ⟨q,d⟩
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : k≤j)
    by_cases v : i=m
    · subst i;exact p.last s ⟨q,d⟩
    by_cases a' : L<i ∧ i%2=0
    · obtain ⟨r,w⟩:=p.extend s a'.1 (by omega) a'.2
      have g:=size_down (Q:=duo a c P (3*a+(k+i)) (3*a+(k+(i+1)))) (fun _ p=>p.1.1) q
        (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
      exact (Interval.recursion.mp d).2 ⟨_,r,ih _ (n ▸ g) w rfl⟩
    exact (p.high s (by omega) (by omega) (by omega) q).reject ⟨q,d⟩

#print axioms Block.loss
end Wing
end
end Screen.DuoPass.FifthHigh

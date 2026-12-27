import UpperPassBandOut
namespace UpperPass
open Interval Rim Rim.Fans
noncomputable section
variable {a c k m x y z i j l r e t u v : Nat} {P Q : Board}

theorem Code.cell (b : Code a k m P z) (t : slot a k m i x) (n : i≠15) :
    bit P x=z/2^i%2 := by
  have d := b.read t n
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] at d
  rcases digit P x with ⟨e,p⟩|⟨e,p⟩
  · rw [e,d.mpr p]
  have := mt d.mp p
  omega

theorem Band.totalB (s : Band a c k m P) :
    Bcount a P%2 = (pop P (a+k) (a+k+5)+1)%2 := by
  have := s.s.arith
  have h : pop P a (a+k)=k := lowFull s.pre
  have t : pop P (a+k+5) (a+k+8)=3 := by
    rw [popfull (by
      intro t l u
      have q := s.trio (t-(2*a+1-c)) (by omega) (by omega)
      unfold H at q; rwa [Nat.add_sub_of_le (by omega)] at q)]
    omega
  have r : pop P (a+k+8) (2*a-1)%2=0 := by
    apply evenBlock (by omega)
    intro x y h
    unfold Adj at h
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a+1-c≤x by omega)
    rw [show y=2*a+1-c+(i+1) by omega]
    exact s.pairs i (by omega) (by omega) (by omega)
  unfold Bcount
  rw [popAdd _ (j:=a+k) (by omega) (by omega),popAdd _ (l:=a+k) (j:=a+k+5) (by omega) (by omega),
    popAdd _ (l:=a+k+5) (j:=a+k+8) (by omega) (by omega)]
  omega

theorem Code.pieces (b : Code a k m P z) (s : Band a c k m P) :
    (Five.odd5 (z%32) ↔ Bcount a P%2=0) ∧
    (Five.odd5 (z%32%4) ↔ pop P (a+k) (a+k+2)%2=1) ∧
    (Five.odd5 (z/64%32%4) ↔ pop P (2*a+k-1) (2*a+k+1)%2=1) ∧
    (Five.odd5 (z/64%32%8) ↔ pop P (2*a+k-1) (2*a+k+2)%2=1) := by
  have := s.s.arith
  have h (t : Nat) :
      pop P t t=0 ∧
      pop P t (t+2)=bit P t+bit P (t+1) ∧
      pop P t (t+3)=bit P t+bit P (t+1)+bit P (t+2) ∧
      pop P t (t+5)=bit P t+bit P (t+1)+bit P (t+2)+bit P (t+3)+bit P (t+4) := by
    have h : pop P t t=0 := pop0 (by omega)
    simp only [pop,h,true_and,Nat.zero_add,ite_eq_left (Nat.le_refl _),ite_eq_left (Nat.le_add_right _ _)]
  have p := h (a+k)
  have q := h (2*a+k-1)
  rw [s.totalB,p.2.2.2,p.2.1,show 2*a+k+1=2*a+k-1+2 by omega,show 2*a+k+2=2*a+k-1+3 by omega,q.2.1,q.2.2.1]
  rw [b.cell (i:=0) (x:=a+k) (by unfold slot; omega) (by decide),
    b.cell (i:=1) (x:=a+k+1) (by unfold slot; omega) (by decide),
    b.cell (i:=2) (x:=a+k+2) (by unfold slot; omega) (by decide),
    b.cell (i:=3) (x:=a+k+3) (by unfold slot; omega) (by decide),
    b.cell (i:=4) (x:=a+k+4) (by unfold slot; omega) (by decide),
    b.cell (i:=6) (x:=2*a+k-1) (by unfold slot; omega) (by decide),
    b.cell (i:=7) (x:=2*a+k-1+1) (by unfold slot; omega) (by decide),
    b.cell (i:=8) (x:=2*a+k-1+2) (by unfold slot; omega) (by decide)]
  have peel (t : Nat) : Five.odd5 t ↔
      ((t.testBit 0).toNat+(t.testBit 1).toNat+(t.testBit 2).toNat+(t.testBit 3).toNat+(t.testBit 4).toNat)%2=1 := by
    simp only [Nat.toNat_testBit,Five.odd5,beq_iff_eq,Nat.reducePow,Nat.div_one]
  rw [show 32=(2:Nat)^5 by decide,show 64=(2:Nat)^6 by decide,show 4=(2:Nat)^2 by decide,show 8=(2:Nat)^3 by decide]
  simp only [peel,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow, Nat.reduceAdd, Nat.reduceLT,decide_true, decide_false, Bool.true_and,Bool.false_and, Bool.toNat_false,Nat.add_zero]
  simp only [Nat.toNat_testBit,Nat.reducePow, Nat.div_one, iff_self, and_true]
  have flip (x : Nat) : x%2=1 ↔ (x+1)%2=0 := by omega
  exact flip _
  
theorem codeFlag (b : Code a k m P z) (s : Band a c k m P) :
    Five.immediate z ↔ burden a k P := by
  obtain ⟨u,d,l,r⟩ := b.pieces s
  have := s.s.arith
  have x := b.read (i:=0) (x:=a+k) (by unfold slot; omega) (by decide)
  have y := b.read (i:=1) (x:=a+k+1) (by unfold slot; omega) (by decide)
  have w := b.read (i:=5) (x:=2*a-1) (by unfold slot; omega) (by decide)
  simp only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,Nat.reducePow,Nat.div_one] at x y w
  have front : z%32%2=1 ↔ P (a+k) := by rw [←x]; omega
  have both : z%32%4=3 ↔ P (a+k) ∧ P (a+k+1) := by rw [←x,←y]; omega
  have gone : z/32%2=0 ↔ ¬P (2*a-1) := by rw [←w]; omega
  have op (a : Bool) : (!a) = true ↔ ¬ a = true := by cases a <;> decide
  simp only [Five.immediate,Bool.or_eq_true,Bool.and_eq_true,op,beq_iff_eq,
    front,both,gone,w,u,d,l,r,burden,alarm]
  have complement (n : Nat) : (¬n%2=1) ↔ n%2=0 := by omega
  have complement' (n : Nat) : (¬n%2=0) ↔ n%2=1 := by omega
  simp only [complement,complement',and_assoc,or_assoc]

end
end UpperPass

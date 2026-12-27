module

public import Proof.Shell

@[expose] public section

namespace Thin.Fold.Design
variable {r m a k i : Int} (D : Design r m a)

theorem available (l : 0≤k) (h : k≤r) (li : 1≤i) (hi : i≤m-2) :
    D.needed k i + (D.T.size k i + D.B.size (r-k) i) = 2 := by
  have := D.sizes
  unfold needed
  rw [D.vacancies _ _ li hi,D.vacancies _ _ li hi,show r-1-(k-1)=r-k by omega,
    show r-1-k=r-k-1 by omega]
  by_cases z : k=0
  · subst k
    rw [D.T.top D.upper li hi,D.B.below li hi (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    have b : ¬D.B.hole (r-0) i := by
      have := D.B.edges;unfold Cap.hole;omega
    rw [show bit (D.B.hole (r-0) i)=0 from ite_eq_right b]
    omega
  by_cases e : k=r
  · subst k
    rw [D.T.below li hi (by omega),show r-r=0 by omega,D.B.top D.upper li hi,
      ite_eq_left (by omega),ite_eq_right (by omega)]
    have b : ¬D.T.hole r i := by
      have := D.T.edges;unfold Cap.hole;omega
    rw [show bit (D.T.hole r i)=0 from ite_eq_right b]
    omega
  rw [D.T.below li hi (by omega),D.B.below li hi (by omega),
    ite_eq_left (by omega),ite_eq_left (by omega)]
  omega

theorem stripCount (l : 0≤k) (h : k≤r) (li : 0≤i) (hi : i<m) :
    D.needed k i + (D.T.size k i + D.B.size (r-k) i + D.side k i) = 2 := by
  have := D.sizes
  unfold side
  by_cases z : i=0
  · subst i
    unfold needed
    rw [(D.lowSide (k-1)).1,(D.lowSide k).1,D.T.leftSide D.lower D.upper l,
      D.B.leftSide D.lower D.upper (by omega),D.topL,D.botL,
      ite_eq_left rfl,ite_eq_right (show (0:Int)≠m-1 by omega)]
    simp only [show r-k=0 ↔ k=r by omega]
    have := D.L.degree k l h
    omega
  rw [ite_eq_right z]
  by_cases b : i=m-1
  · subst i
    unfold needed
    rw [(D.lowSide (k-1)).2,(D.lowSide k).2,D.T.rightSide D.lower D.upper l,
      D.B.rightSide D.lower D.upper (by omega),D.topR,D.botR,ite_eq_left rfl]
    simp only [show r-k=0 ↔ k=r by omega]
    have := D.R.degree k l h
    omega
  rw [ite_eq_right b]
  have := D.available l h (i:=i) (by omega) (by omega)
  omega

theorem allPaid (k i : Int) (hp : Gnd r m a (k,i)) :
    Tally (D.fixed (k,i)) (2-D.needed k i) := by
  by_cases f : i<m
  · have b := D.stripCount hp.1 hp.2.1 hp.2.2.1 f
    change D.needed k i + (D.T.size k i + D.B.size (r-k) i + D.side k i) = 2 at b
    exact (D.reserve.sum (D.hCount k i) (D.outerDegree k i hp.2.2.1 f)).eqv
      (fun _ => Iff.rfl) (by omega)
  have e : m≤(k,i).2 := Int.le_of_not_gt f
  have ns (j : Int) : ¬D.slot j i := fun h => f (D.slotFits h).2.2.2
  apply (D.reserve.sum (D.hOuter e) (D.outside hp e)).eqv (fun _ => Iff.rfl)
  simp [needed,bit,ns]

end Thin.Fold.Design

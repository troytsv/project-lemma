import ZeroPassAim
namespace Screen.DuoPass.FifthHigh.ZeroRead
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

variable {L : Nat}

theorem High.read (sz : Bounds a c k m) (h : High a c k m n L P) (d : i<m) (l : 1≤i) :
    joint a k (final a c k m L n P) i =
      node (ink (final a c k m L n P) (3*a+i)) (!(decide (L%2≠n) && decide (i=L+1))) := by
  have :=sz.w;have :=sz.l;have :=sz.sum;have :=sz.offset
  rw [joint,Nat.add_assoc (2*a) k,Nat.add_assoc (3*a) k,
      onB.mpr ((h.lastD sz (i:=i) (by omega)).mpr (by omega)),
      onB.mpr ((h.lastD sz (i:=k+i) (by omega)).mpr (by omega))]
  unfold node
  simp only [Joint.mk.injEq,true_and]
  refine ⟨?_,trivial⟩
  apply Bool.eq_iff_iff.mpr
  rw [onB,h.lastH sz l (by omega)]
  simp
  omega

theorem High.readLast (sz : Bounds a c k m) (h : High a c k m n L P) :
    joint a k (final a c k m L n P) m=⟨true,true,decide (n=0),decide (n=0)⟩ := by
  have :=sz.l;have :=sz.w;have :=sz.sum;have :=sz.offset;have :=h.up
  rw [joint,Nat.add_assoc (2*a) k,Nat.add_assoc (3*a) k,
    onB.mpr ((h.lead sz (i:=m) (by omega)).mpr (h.after _ (by omega) (by omega))),
    onB.mpr ((h.lastD sz (i:=m) (by omega)).mpr (by omega))]
  simp only [Joint.mk.injEq,true_and]
  constructor <;> apply Bool.eq_iff_iff.mpr <;> rw [onB,decide_eq_true_eq]
  · rw [h.lastH sz (i:=m) (by omega) (by omega)]
    omega
  rw [h.lastD sz (i:=k+m) (by omega)]
  omega

theorem High.trace (sz : Bounds a c k m) (h : High a c k m n L P) :
    Thread a k L (m-1) (final a c k m L n P) (decide (L%2≠n)) := by
  have :=h.low;have :=h.up;have :=sz.l;have :=sz.w
  refine ⟨h.low,by omega,mt (h.lead sz (by omega)).mp h.q1,mt (h.lead sz (by omega)).mp h.last,
    (fun i l u=>(h.lead sz (by omega)).mpr (h.after i l (by omega))),?_,fun _ l u=>h.read sz (by omega) l⟩
  have eq : shortfall a (final a c k m L n P) m=shortfall a P m := by
    unfold shortfall
    exact popEq (fun z l u=>not_congr (h.lead sz (by omega)))
  have t :=h.even
  have g:=growS a (final a c k m L n P) (m-1)
  rw [show m-1+1=m by omega] at g
  rw [←eq,g,onB.mpr ((h.lead sz (i:=m) (by omega)).mpr (h.after _ (by omega) (by omega))),
    show space true=0 by rfl,Nat.add_zero] at t
  exact t

theorem shoot (sz : Bounds a c k m) (h : High a c k m n L P)
    (p : n=1 → Head a j P ∧ j<m) :
    goodAt a c off P (3*a+aim k m L n) := by
  have :=sz.l;have :=sz.w;have :=sz.sum;have :=sz.offset;have :=h.up
  let W := final a c k m L n P
  refine ⟨h.legal sz,check sz (lane L n) (P:=W)
    (h.f.keep sz.toSize (by omega : 2*a≤3*a+aim k m L n))
    (by rw [show 2*a=2*a+0 by omega];exact (h.lastD sz (by omega)).mpr (by omega))
    (by rw [show 3*a=3*a+0 by omega];exact (h.lead sz (by omega)).mpr h.q0)
    (h.stop sz) (h.mid sz) ?_⟩
  intro r d
  have b:=h.trace sz
  have v:=h.readLast sz
  rw [show m-1=3+2*r+2 by omega] at b
  rw [show joint a k (final a c k m L n P) m=joint a k (final a c k m L n P) (3+2*r+3) by rw [d]] at v
  have :=h.flag
  rcases Nat.eq_zero_or_pos n with z|z
  · subst n
    rw [show decide (L%2≠0)=decide (L%2=1) by apply Bool.eq_iff_iff.mpr;simp] at b
    have eq : (lane L 0).start = if L%2=0 then 16 else 7 := by unfold lane;split <;> rfl
    rw [eq]
    exact lastStrike r b (by omega) v
  have hn:n=1:=by omega
  subst n
  have ⟨j₀,l⟩:=p rfl
  have t : Head a j W := ⟨j₀.even,j₀.pos,(h.lead sz (by omega)).mpr j₀.live,
    fun i b u=>mt (h.lead sz (by omega)).mp (j₀.holes _ b u)⟩
  rw [show decide (L%2≠1)=decide (L%2=0) by apply Bool.eq_iff_iff.mpr;simp] at b
  have eq : (lane L 1).start = if L%2=0 then 7 else 16 := by
    unfold lane; split <;> split <;> first | rfl | omega
  rw [eq]
  exact lastNorth r b t (by omega) (by omega) v

#print axioms shoot

end
end Screen.DuoPass.FifthHigh.ZeroRead

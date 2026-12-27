import ZeroPassRim
namespace Screen.DuoPass.FifthHigh.ZeroRead
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

def node (q h : Bool) : Joint := ⟨q,true,h,true⟩

def simple (a k : Nat) (P : Board) (t : Nat) : Prop :=
  ∀ i, 1≤i → i≤t → joint a k P i=node (ink P (3*a+i)) true

theorem easy (mode : Test) {v : Bool} (r : Nat) (lo : simple a k P (3+2*r))
    (p : mode.short=false → Head a j P) (q : ¬ P (3*a+1))
    (g : mode=.coreQ ∨ mode=.highQ ∨ mode=.rimQ)
    (h : (s,shortfall a P (3+2*r)%2,v) ∈ mode.states)
    (d : mode.short=false → 3+2*r<j → v=true) :
    CrestRead.inside (joint a k P) Profile.right r s=1 := by
  refine flow mode r (b:=v) p q ?_ ?_ d
  · intro i l u;rw [lo _ l u]
    rcases g with rfl|rfl|rfl <;> cases ink P (3*a+i) <;> decide
  have e : pop (CrestPass.hole a P) (k+1) (k+(3+2*r)+1)=0 := by
    apply pop0
    intro i l w a₀
    obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega : k≤i)
    have m:=congrArg Joint.h (lo z (by omega) (by omega))
    apply a₀
    rw [← Nat.add_assoc]
    exact onB.mp m
  rwa [weight,e,Nat.add_zero,←shortfall]

structure Thread (a k L t : Nat) (P : Board) (extra : Bool) : Prop where
  low : 2≤L
  top : L≤t
  q1 : ¬P (3*a+1)
  lastQ : ¬P (3*a+L)
  after : ∀ i, L<i → i≤t → P (3*a+i)
  even : shortfall a P t%2=0
  pattern : ∀ i, 1≤i → i≤t →
    joint a k P i=node (ink P (3*a+i)) (!(extra && decide (i=L+1)))

variable {L : Nat} {extra : Bool}

theorem Thread.early (h : Thread a k L t P extra) (u : i≤L) :
    simple a k P i := by
  intro z l w;rw [h.pattern _ l (by have :=h.top;omega)]
  simp [show z≠L+1 by omega]

theorem Thread.same (h : Thread a k L (t+2) P extra) (b : L≤t) :
    Thread a k L t P extra := by
  have p:=h.after (t+1) (by omega) (by omega)
  have q:=h.after (t+2) (by omega) (by omega)
  have e:=h.even
  rw [growS,growS,onB.mpr q,onB.mpr p,show space true=0 by rfl,Nat.add_zero] at e
  exact ⟨h.low,b,h.q1,h.lastQ,fun _ l u=>h.after _ l (by omega),e,
    fun _ l u=>h.pattern _ l (by omega)⟩

theorem Thread.free (h : Thread a k L t P extra) (u : L<i) (l : i≤t) :
    joint a k P i=node true (!(extra && decide (i=L+1))) := by
  rw [h.pattern _ (by omega) l,onB.mpr (h.after _ u l)]

theorem Thread.blank (h : Thread a k L t P extra) (u : L+1<i) (l : i≤t) :
    joint a k P i=node true true := by
  rw [h.free (by omega) l];simp [show i≠L+1 by omega]

theorem Thread.last (h : Thread a k L t P extra) : joint a k P L=node false true := by
  rw [h.early (i:=L) (by omega) L (by have :=h.low;omega) (by omega),offB.mpr h.lastQ]

end
end Screen.DuoPass.FifthHigh.ZeroRead

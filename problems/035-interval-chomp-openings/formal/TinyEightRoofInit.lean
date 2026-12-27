import TinyEightRoofChart
namespace Interval.Eight.Roof
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 120000
variable {a g m n i j k l z x y t r e h s : Nat} {P Q:Board}
variable {d K N p : Nat}

def cell (g K N p m index z:Nat) : Bool :=
  if m<2^31 then finish g m 0 == p.testBit index
  else if p.testBit index then reference K N m z
  else reply g K N m z

def scanStart (g d y K N p D:Nat) :=
  Jet.every (fun t=>Jet.every (fun i=> !allowed d y i t ||
    cell g K N p (plan d y i t) (128*t+i) ((D >>> (13*(128*t+i)))%8192)) 128) (2^d+2^y-1)

def Roots (g d y K N p:Nat) : Prop := ∀ i t,i<128 → t<2^d+2^y-1 → allowed d y i t →
  ∃ z,cell g K N p (plan d y i t) (128*t+i) z

theorem accept (D:Nat) (check:scanStart g d y K N p D) : Roots g d y K N p := by
  intro i t u v h
  unfold scanStart at check
  have c:=Jet.get check v
  have q:=Jet.get c u
  rw [h,Bool.not_true,Bool.false_or] at q
  exact ⟨_,q⟩

theorem solve (lo:31≤a) (o:a%2=1) (hg:g=3∨g=4) (c:Basic a g)
    (ap:approved g K N r) (w:cell g K N p m i z) (b:Row a P m) :
    Loss a 8 (Regular.mark a g) P ↔ p.testBit i := by
  unfold cell at w
  split at w
  · rename_i l
    rw [close lo o hg c b.1 (.inl ⟨rfl,b.2⟩) l,beq_iff_eq.mp w]
  split at w
  · rw [reference,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at w
    exact iff_of_true (policy lo o hg c K N ap b ⟨_,w⟩) (by assumption)
  exact iff_of_false (useReply lo o hg c K N b w (fun _ s k=>policy lo o hg c K N ap s k)) (by assumption)

theorem play (o:a%2=1) (hg:g=3∨g=4) (c:Basic a g)
    (ap:approved g K N r) (f:Roots g d y K N p) (b:Start a d y P) :
    goodAt a 8 (Regular.mark a g) P (a+y) ↔ p.testBit (128*tick a d y P + window a y P) := by
  obtain ⟨_,w⟩:=f _ _ b.windowLt (Start.tickLt (a:=a) (g:=d) (y:=y) (P:=P)) b.permit
  have:=b.lo;have:=b.mode;have:=b.range
  exact (and_iff_right (b.full _ (by omega))).trans (solve b.lo o hg c ap w b.start)
end
end Interval.Eight.Roof

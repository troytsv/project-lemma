import RotorBoard
import RotorStartSound
import TinyFiveJoin
namespace Interval.Rotor.Start
open Verify Scan
variable {F:Form} {a k b t i j p q r : Nat}
variable {B D : Matrix} {family : Nat → Matrix}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

theorem whole_word (ha:Fits F a) (hi:i<a) :
    Represents F a (cut a F.c (Physical.Board a F.c) (k*a+i)) (word F a k i) := by
  intro p j hj
  unfold cut word;rw [square ha hj,removal ha hi hj];omega

theorem good_word (ha:Fits F a) (hi:i<a) (l:1≤k) (u:k≤F.last)
    (hole:k=1→i+F.c≤a) (late:k=F.last→i+F.delay≤a) :
    Good F a k (word F a k i) := by
  refine ⟨l,u,?_,?_,⟨i,hi,?_,late⟩,?_⟩
  · intro j _
    have :=cap_le (F:=F) (a:=a) (i:=i) (j:=j)
    unfold word;omega
  · intro j _ e w
    have :=cap_pos (F:=F) (a:=a) (i:=i) (j:=j) (by omega)
    unfold word;omega
  · unfold word;rw [cap_self,Nat.add_zero]
  intro x y lt b
  obtain ⟨d,f⟩:=cap_bounds ha hi lt b
  unfold word;omega

def Labels (F:Form) (family:Nat→Matrix) : Prop :=
  ∀ k,1≤k→k≤F.last→∃ D,check F k (family k) D=true

theorem verdict (ha:Fits F a) (rule:WordRule F a (predicts F family a))
    (ok:Labels F family) (hi:i<a) (l:1≤k) (u:k≤F.last)
    (hole:k=1→i+F.c≤a) (late:k=F.last→i+F.delay≤a) :
    JournalSix.opening a F.c (k*a+i) ↔ k+2=F.last ∧ i+F.delay=a+1 := by
  obtain ⟨D,v⟩:=ok k l u
  rw [physicalOpen ha.region,goodAt,and_iff_right ((square ha hi).mpr ⟨l,hole⟩),
    loss_iff ha rule (good_word ha hi l u hole late) (whole_word ha hi)]
  exact accepted ha hi hole late v

theorem valid (ha:Fits F a) (hl:4≤F.last) (hd:2≤F.delay)
    (rule:WordRule F a (predicts F family a)) (ok:Labels F family) (x:Nat) :
    JournalSix.opening a F.c x ↔ x=(F.last-1)*a-(F.delay-1) := by
  have :=F.delayBound;have :=ha.2.1;have :=ha.pos
  let r:=F.last-2
  let j:=a+1-F.delay
  have col:j<a ∧ j+F.delay=a+1:=by unfold j;omega
  have row:2≤r ∧ r+2=F.last:=by unfold r;omega
  have target:r*a+j=(F.last-1)*a-(F.delay-1):=by
    rw [show F.last-1=r+1 by omega,Nat.add_mul,Nat.one_mul];omega
  have win:JournalSix.opening a F.c (r*a+j):=
    (verdict ha rule ok col.1 (by omega) (by omega) (by omega) (by omega)).mpr ⟨row.2,col.2⟩
  rw [←target]
  refine ⟨fun v=>?_,fun b=>b.symm ▸ win⟩
  have range:x<r*a+j+2*a:=by
    apply Nat.lt_of_not_ge;intro e
    exact clash ha.region win (by omega) (.inr (.inr e)) v
  obtain ⟨k,i,u,rfl⟩:=coords ha x
  have endPt : k*a+i<F.last*a+j := by
    rw [←row.2,Nat.add_mul];omega
  have b:=(row_mono u col.1).mp endPt
  have legal:=(physicalOpen ha.region).mp v
  obtain ⟨l,g⟩:=(square ha u).mp legal.1
  obtain ⟨f,h⟩:=(verdict ha rule ok u l (by omega) g (by omega)).mp v
  rw [show k=r by omega,show i=j by omega]

#print axioms verdict
#print axioms valid
end Interval.Rotor.Start

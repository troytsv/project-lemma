import EightQuietVAttack
import EightQuietVCalc
namespace Interval.Eight.Little
open Cube
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 2200000
variable {a g w t j d y i n v u h s x e r b : Nat} {P Q:Board}

theorem State.range (b:State a v u e n P) (o:a%2=1) (hg:g=3∨g=4) :
    near g v u n ↔ ∃ y,y<width v ∧ Loss a 8 (Regular.mark a g) (cut a 8 P y) := by
  have h:=b.limits;unfold width at h ⊢
  constructor
  · rintro (⟨y,l,p⟩|⟨i,l,p⟩)
    · exact ⟨_,by omega,(b.firstAt o hg l).mpr p⟩
    exact ⟨i+7,by omega,(b.secondAt o hg (by omega) (by unfold width;omega)).mpr p⟩
  rintro ⟨y,l,p⟩
  by_cases k:y<7
  · exact .inl ⟨_,k,(b.firstAt o hg k).mp p⟩
  refine .inr ⟨y-7,by omega,?_⟩
  rw [show y-7+7=y by omega];exact (b.secondAt o hg (by omega) l).mp p

theorem State.bulk (b:State a v u e n P) (o:a%2=1) (hg:g=3∨g=4) :
    mid g v u e ↔ ∃ y,width v≤y ∧ y≤a-7 ∧ Loss a 8 (Regular.mark a g) (cut a 8 P y) := by
  have h:=b.limits;have lo:=b.lo
  have e0:pop P (a+6) (a+width v)=span u v:=by
    have k:=b.count
    rw [Chain.stock,Rim.popAdd _ (by omega:a+6≤a+width v) (by omega),←b.eeq] at k;omega
  constructor
  · rintro (q|⟨d,q⟩)
    · exact ⟨_,Nat.le_refl _,by omega,(b.centerAt o hg (Nat.le_refl _) (by omega)).mpr (by rwa [e0])⟩
    obtain ⟨z,l,t,p,f⟩:=popMin (show pop P (a+width v) (2*a-7)≠0 by rw [←b.eeq];omega)
    refine ⟨z+1-a,by omega,by omega,(b.centerAt o hg (by omega) (by omega)).mpr ?_⟩
    rw [show a+(z+1-a)=z+1 by omega,Rim.popAdd _ (by omega:a+6≤a+width v) (by omega),e0,
      pop,ite_eq_left l,pop0 f,bit1 p,Nat.zero_add]
    exact q
  rintro ⟨y,l,t,p⟩
  rw [b.centerAt o hg l t,Rim.popAdd _ (by omega:a+6≤a+width v) (by omega),e0,center] at p
  have k:=b.eeq
  rw [Rim.popAdd _ (by omega:a+width v≤a+y) (by omega)] at k
  by_cases r:pop P (a+width v) (a+y)%2=0
  · rw [show (span u v+pop P (a+width v) (a+y))%2=span u v%2 by omega] at p
    exact .inl p
  rw [show (span u v+pop P (a+width v) (a+y))%2=(span u v+1)%2 by omega] at p
  exact .inr ⟨by omega,p⟩

theorem State.tailEnd (b:State a v u e n P) (o:a%2=1) (hg:g=3∨g=4) :
    farHit g v u e n ↔ ∃ y,a-7<y ∧ y<a ∧ Loss a 8 (Regular.mark a g) (cut a 8 P y) := by
  have lo:=b.lo;have h:=b.limits
  obtain ⟨s,c,q⟩:=b.shape
  rw [farHit,←q,tail_at hg (Tower.kind_lt c) b.nsize]
  have step:∀ i,i<6 → (Loss a 8 (Regular.mark a g) (cut a 8 P (a-7+(i+1))) ↔
      (Tower.table g s).testBit (Tower.fall (address u n) (i+1))) := by
    intro i t
    have j:i+1<20:=by omega
    have z:(address u n).testBit (i+1):=by rw [Little.row b.nsize,ite_eq_left (by omega)]
    have r:=Tower.loss lo o hg (b.row.drop lo j z) (b.row.side lo c j)
    rwa [Tower.pt,ite_eq_left (by omega),←b.clear (by omega) (by omega)] at r
  constructor
  · rintro ⟨i,l,p⟩;exact ⟨a-7+(i+1),by omega,by omega,(step i l).mpr p⟩
  rintro ⟨y,l,t,p⟩
  exact ⟨y-(a-6),by omega,(step _ (by omega)).mp (by rwa [show a-7+(y-(a-6)+1)=y by omega])⟩

theorem State.before (b:State a v u e n P) (o:a%2=1) (hg:g=3∨g=4) :
    (near g v u n ∨ mid g v u e ∨ farHit g v u e n) ↔
        ∃ y,y<a ∧ goodAt a 8 (Regular.mark a g) P y := by
  have lo:=b.lo;have h:=b.limits
  rw [b.range o hg,b.bulk o hg,b.tailEnd o hg]
  constructor
  · rintro (⟨y,l,p⟩|⟨y,l,t,p⟩|⟨y,l,t,p⟩) <;>exact ⟨y,by omega,b.full _ (by omega),p⟩
  rintro ⟨y,l,_,p⟩
  by_cases r:y<width v
  · exact .inl ⟨_,r,p⟩
  by_cases k:y≤a-7
  · exact .inr (.inl ⟨y,by omega,k,p⟩)
  exact .inr (.inr ⟨_,by omega,l,p⟩)

end
end Interval.Eight.Little

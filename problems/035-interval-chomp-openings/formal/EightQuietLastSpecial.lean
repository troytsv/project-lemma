import EightQuietLastLaw
import TinyEightTower
import EightQuietLastAux
namespace Interval.Eight.Last
open Cube Quiet
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 2200000
variable {a g w t j d y i n v u h s x e r b : Nat} {P Q:Board}

def root (m:Nat) := 128*(m%64)+63+8192*(m/64)
theorem lowBits : ∀ i:Fin 20,∀ m:Fin 2,
    (root (1149+2*m.val)).testBit i.val ↔
     (i.val<6 ∨ (7≤i.val ∧ i.val<19 ∧ (1149+2*m.val).testBit (i.val-7))) := by decide +kernel

theorem twoSide (lo:31≤a) (b:Seen a P m) (d:m=1151∨m=1149) :
    Tower.Row a P (root m) ∧ Chain.stock a P%2=0 := by
  have l:m<4096:=by omega
  have u : ∀ j,12≤j → m.testBit j=false := by
    intro j h;exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (show m<2^12 from l) (Nat.pow_le_pow_right (by decide) h))
  have cap:∀ z,P z→z<2*a-1:=by
    intro z p
    rcases b.cap _ p with h|h
    · exact h
    have r:=(b.slots (z-(3*a-20)) (by omega)).mpr (by
      rw [seat,ite_eq_right (by omega),ite_eq_right (by omega),show 3*a-20+(z-(3*a-20))=z by omega]
      exact p)
    rw [u _ (by omega)] at r;contradiction
  have q:=b.core;rw [u _ (by omega)] at q
  refine ⟨⟨b.front,fun i h=>(b.row _ (by omega)).mpr (by omega),fun i h=>by have:=cap _ h;omega,
      by unfold root;omega,?_⟩,?_⟩
  · intro i h
    have t:(root m).testBit i ↔ i<6 ∨ (7≤i ∧ i<19 ∧ m.testBit (i-7)):=by
      rcases d with rfl|rfl
      · exact lowBits ⟨i,h⟩ 1
      exact lowBits ⟨i,h⟩ 0
    rw [t,Tower.pt]
    by_cases j:i<7
    · rw [ite_eq_left (by omega),b.row _ (by omega)];omega
    by_cases k:i<19
    · rw [or_iff_right (by omega),and_iff_right (by omega),and_iff_right k,b.slots _ (by omega),seat]
      by_cases z:i<13
      · rw [ite_eq_left (by omega),ite_eq_left z,show a+(i-7)=a-7+i by omega]
      rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_right z,
        show 2*a-13+(i-7)=2*a-7+(i-13) by omega]
    rw [ite_eq_right (by omega)]
    exact iff_of_false (by omega) (fun p=>by have:=cap _ p;omega)
  have n:=mt q.mpr (by decide)
  unfold Chain.stock;omega

theorem special (lo:31≤a) (o:a%2=1) (b:Seen a P m) (d:m=1151∨m=1149) :
    Loss a 8 (Regular.mark a 4) P ↔ m=1151 := by
  obtain ⟨r,h⟩:=twoSide lo b d
  obtain ⟨s,l⟩:=Tower.shape a P
  have t:s=0∨s=4∨s=5:=by
    obtain ⟨x,_,rfl⟩:=l
    unfold Tower.kind;repeat' first|omega|split
  rcases d with rfl|rfl
  · rw [Tower.loss lo o (.inr rfl) r l]
    rcases t with rfl|rfl|rfl <;>decide +kernel
  refine iff_of_false (fun z=>(recursion.mp z).2 ?_) (by decide)
  have q:(root 1149).testBit 1:=by decide
  refine ⟨_,(r.read _ (by decide:1<20)).mp q,?_⟩
  rw [Tower.loss lo o (.inr rfl) (r.drop lo (by decide) q) (r.side lo l (by decide))]
  rcases t with rfl|rfl|rfl <;>decide +kernel

theorem altSolved (lo:31≤a) (o:a%2=1) (law:Law a (Regular.mark a g) B)
    (thin:Thin a (Regular.mark a g) W) (tab:Alt B g W K n) : Works (Regular.mark a g) a K n P := by
  induction r:count P (3*a) using Nat.strongRecOn generalizing P with
  | ind _ ih =>
    rintro _ s ⟨i,h,rfl⟩
    obtain ⟨w,ok⟩:=tab _ h
    rw [improved,Bool.or_eq_true] at ok
    rcases ok with alt|ok
    · rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at alt
      rcases alt with ⟨rfl,t⟩
      exact (special lo o s (.inl t)).mpr t
    rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨none,low⟩,high⟩,other⟩:=ok
    refine recursion.mpr ⟨?_,?_⟩
    · rw [law.mark (s.view lo) (s.many lo)]
      exact fun h=>Bool.false_ne_true (none.symm.trans h)
    rintro ⟨x,p,xloss⟩
    by_cases l:x<6
    · have win:=(s.low lo thin l).mp xloss
      have h:=Jet.get low l
      rw [win] at h;contradiction
    by_cases b:x<a
    · exact s.high lo o law p (by omega) b high xloss
    obtain ⟨j,hj,t⟩:=s.locate lo (by omega) p
    have u:=Jet.get other hj
    rw [Bool.or_eq_true] at u
    rcases u with v|u
    · rw [Bool.or_eq_true] at v
      rcases v with absent|alt
      · simp only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] at absent
        unfold Act at t;rw [ite_eq_right absent.1] at t
        have h:=(s.slots _ (show j<19 by omega)).mpr (t ▸ p)
        rw [absent.2] at h;contradiction
      rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at alt
      rcases alt with ⟨rfl,y⟩
      have f:=(special lo o (s.step lo hj t p) (.inr y)).mp xloss
      omega
    refine reply lo law thin (s.step lo hj t p) u (by intro;contradiction) ?_ xloss
    intro y py
    have z:=s.cap _ p
    have dec:=size_down (Q:=duo a 8 P x y) (fun _ q=>q.1.1) p (fun q=>q.1.2 (.inl rfl)) (3*a) (by omega)
    exact ih _ (r ▸ dec) rfl

end
end Interval.Eight.Last

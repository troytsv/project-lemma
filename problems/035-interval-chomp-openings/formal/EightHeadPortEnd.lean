import EightHeadPortGate
namespace Interval.Eight.Port
open Cube
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
variable {a i j k m n p q r t x y z u v : Nat} {P Q:Board}

def after (m i:Nat) := (m-2^i)%2^(19-(9-i))
def core (a:Nat) (P:Board) := pop P 9 (a-8)
def pick (n:Nat) := if n%2=1 then odd else even
def short (a:Nat) (P:Board) := ∀ x,P x → initial a x ∧ x<a+9

theorem choice (m n:Nat) (s:m<2^19) : (pick n).testBit m ↔
    ¬gate.testBit m ∧ ¬(out (pick n)).testBit m ∧ ¬(0<n ∧ (pick (n-1)).testBit m) := by
  have e:=congrArg (fun p:Nat=>p.testBit m) ev
  have o:=congrArg (fun p:Nat=>p.testBit m) od
  simp only [Nat.testBit_xor,Nat.testBit_or,sky_ok s] at e o
  unfold pick
  by_cases b:n%2=1
  · rw [ite_eq_left b,ite_eq_right (by omega)]
    simp [o,and_assoc,show 0<n by omega]
  rw [ite_eq_right b]
  by_cases z:n=0
  · simp [e,z]
  rw [ite_eq_left (by omega)]
  cases a:even.testBit m <;> cases b:odd.testBit m <;>
    cases c:gate.testBit m <;> cases d:(out even).testBit m <;>
    simp [a,b,c,d,show 0<n by omega] at e o ⊢

theorem options (s:m<2^19) :
    (out z).testBit m ↔ ∃i,i<19 ∧ m.testBit i ∧ z.testBit (after m i) := by
  rw [out,some_eq]
  apply exists_congr;intro i
  by_cases l:i<19
  · rw [lift_ok l s,Bool.and_eq_true,jam_ok (by omega) (Nat.lt_of_le_of_lt (Nat.sub_le ..) s)]
    rfl
  simp [l]

theorem Index.step (lo:31≤a) (s:Index a P m) (l:i<19) (p:m.testBit i) :
    Index a (cut a 8 P (cell a i)) (after m i) ∧ core a (cut a 8 P (cell a i))=core a P := by
  refine ⟨⟨Nat.lt_of_lt_of_le (Nat.mod_lt _ (by apply Nat.two_pow_pos))
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)),?_⟩,?_⟩
  · intro j b
    rw [after,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,erase p,s.read j b]
    unfold cut D
    by_cases z:P (cell a j)
    · simp only [z,true_and];unfold cell;(repeat' split)<;>omega
    simp [z]
  exact popEq (by intro z u v;rw [cut,and_iff_left (by unfold D cell;split<;>omega)])

theorem Index.peel (lo:31≤a) (s:Index a P m) (l:9≤x) (t:x<a-8) (p:P x) :
    Index a (cut a 8 P x) m ∧ core a (cut a 8 P x)+1=core a P := by
  refine ⟨⟨s.small,?_⟩,popDrop l t p ?_⟩
  · intro i h;rw [s.read _ h,cut,and_iff_left (by unfold D cell;split<;>omega)]
  intro i h u;rw [cut];apply and_congr_right;intro;unfold D;omega

theorem Index.endgame (lo:31≤a) (s:Index a P m) (stop:short a P) :
    Loss a 8 (trigger a) P ↔ (pick (core a P)).testBit m := by
  induction r:count P (a+9) using Nat.strongRecOn generalizing P m with
  | ind _ ih =>
    rw [recursion,s.triggered lo,choice m _ s.small,options s.small]
    apply and_congr_right;intro _
    have step (x) (p:P x) (z) (b:Index a (cut a 8 P x) z) :
        Loss a 8 (trigger a) (cut a 8 P x) ↔ (pick (core a (cut a 8 P x))).testBit z := by
      have dec:=size_down (Q:=cut a 8 P x) (fun _ q=>q.1) p (fun q=>q.2 (.inl rfl)) (a+9) (stop _ p).2
      exact ih _ (r ▸ dec) b (fun _ p=>stop _ p.1) rfl
    constructor
    · intro no;constructor
      · rintro ⟨i,l,p,w⟩
        have v:=(s.read _ l).mp p
        obtain ⟨z,e⟩:=s.step lo l p
        exact no ⟨_,v,(step _ v _ z).mpr (by rwa [e])⟩
      rintro ⟨pos,b⟩
      obtain ⟨x,l,t,p⟩:=popPoint (P:=P) (l:=9) (r:=a-8) (by unfold core at pos;omega)
      obtain ⟨z,e⟩:=s.peel lo l t p
      exact no ⟨_,p,(step _ p _ z).mpr (by rwa [show core a (cut a 8 P x)=core a P-1 by omega])⟩
    rintro ⟨h,n⟩ ⟨x,p,w⟩
    by_cases t:9≤x ∧ x<a-8
    · obtain ⟨z,e⟩:=s.peel lo t.1 t.2 p
      exact n ⟨by omega,by rw [show core a P-1=core a (cut a 8 P x) by omega];exact (step _ p _ z).mp w⟩
    obtain ⟨i,l,rfl⟩:∃ i,i<19 ∧ x=cell a i:=by
      obtain ⟨b,u⟩:=stop _ p
      unfold initial hole at b
      by_cases z:x<9
      · exact ⟨x,by omega,by rw [cell,ite_eq_left z]⟩
      exact ⟨x-(a-10),by omega,by rw [cell,ite_eq_right (by omega)];omega⟩
    have v:=(s.read _ l).mpr p
    obtain ⟨z,e⟩:=s.step lo l v
    exact h ⟨_,l,v,by rw [←e];exact (step _ p _ z).mp w⟩

#print axioms Index.endgame
end
end Interval.Eight.Port


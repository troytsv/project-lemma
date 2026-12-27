import EightHeadChainDisjoint
namespace Interval.Eight.Chain
open Cube
noncomputable section
variable {a b d e f g h i j k l m n p r t u w x y z : Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 100000

def west (a g:Nat) (P:Board) := pop P 6 (edge a g)
def east (a g:Nat) (P:Board) := pop P (edge a g) (a-7)
def answer (g e f k t m:Nat) := if e=0 then (terminal g e f).testBit m=true else chosen g e f k t m
theorem answer_large (h:4≤e) :
    answer g e f k t m ↔ (stable g ((e+f)%2) (k%2) (t%2)).testBit (m/64) := by
  rw [answer,ite_eq_right (by omega),chosen_large h]

def pos (a g:Nat) (P:Board) (m t:Nat) :=
  (pair g (west a g P) (east a g P) (stock a P) (t-a)).testBit (m/64)=true

structure Row (a g:Nat) (P:Board) (m:Nat) : Prop where
  lo:31≤a
  hg:g=3∨g=4
  fr:Front a 8 allPts 0 P
  full:∀ i,i<6→P i
  cap:∀ x,P x→x<2*a-7
  v:View a P m

def Step (a g:Nat) (P:Board) := ∀ x,P x → 6≤x → ∀ {q r:Nat},
    View a (cut a 8 P x) q → First a (cut a 8 P x) r →
    (Loss a 8 (Regular.mark a g) (cut a 8 P x) ↔ pos a g (cut a 8 P x) q r)

theorem least (p:P x) (l:u≤x) : ∃ y,u≤y ∧ y≤x ∧ P y ∧ ∀ z,u≤z → z<y → ¬P z:=by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases b:∃ z,u≤z ∧ z<x ∧ P z
    · obtain ⟨z,i,j,q⟩:=b
      obtain ⟨y,h,w,r,s⟩:=ih z j q i
      exact ⟨y,h,by omega,r,s⟩
    exact ⟨x,l,by omega,p,fun z i j q=>b ⟨z,i,j,q⟩⟩

theorem first (a:Nat) (P:Board) : ∃ t,First a P t:=by
  by_cases b:stock a P=0
  · exact ⟨0,.inl b⟩
  obtain ⟨x,l,u,p⟩:=popPoint b
  obtain ⟨t,i,j,q,w⟩:=least p l
  exact ⟨t,.inr ⟨i,by omega,q,w⟩⟩

variable (s:Row a g P m)
include s

theorem limits : 14≤edge a g ∧ edge a g≤a-7:=by have:=s.lo;unfold edge;split <;>omega

theorem childRow (l:6≤x) (v:View a (cut a 8 P x) n) : Row a g (cut a 8 P x) n :=
  ⟨s.lo,s.hg,s.fr.cutAt (Nat.zero_le _),fun i u=>⟨s.full i u,by unfold D;omega⟩,
    fun z q=>s.cap z q.1,v⟩

theorem forces (p:P t) (h:t<2*a-7) (x) (u:x≤t-a) (l:a≤t):P x :=
  s.fr.2.2 _ p _ trivial (by unfold D;omega)

theorem fullLow : m%64=63:=by
  apply Nat.eq_of_testBit_eq;intro j
  rw [show 64=2^6 by decide,show 63=2^6-1 by decide,Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one]
  by_cases h:j<6
  · have p:=(s.v.sees (by omega:j<19) (by rw [cell,ite_eq_left h])).mpr (s.full _ h)
    simp [p]
  simp [h]

theorem packed (x:Nat) : (slim x).testBit (m/64)=x.testBit m:=by
  have :=s.v.small
  have q:=fullLow s
  rw [slim_ok (by omega),show 64*(m/64)+63=m by omega]

theorem order (r:First a P t) (h:stock a P≠0):
    (t-a)%2<west a g P ∧ (t-a-6+1≤west a g P ∨ 4≤west a g P) :=by
  obtain ⟨l,u,p,_⟩:=r.resolve_left h
  have b:=limits s
  unfold west
  by_cases k:t-a<edge a g
  · have m:=monoPop (l:=6) P (by omega:t-a+1≤edge a g)
    rw [popfull (by intro x i j;exact forces s p u x (by omega) (by omega))] at m
    omega
  rw [popfull (by intro x i j;exact forces s p u x (by omega) (by omega))]
  omega
end
end Interval.Eight.Chain

import TinyEightLockPolicy
namespace Interval.Eight.Locks
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 95000
variable {a g m n i j k l z x y t u v r e b s : Nat} {P Q:Board}
open Shelf Jet
variable {K N B H d w f q : Nat}

def low (g i:Nat):= i+(g-3)
def len (g i:Nat):= min (2*g-5) (7-low g i)
def high (g i:Nat):= low g i - 7
def start (g i:Nat):=2^(g+7)-1-2^i
def mask (g i:Nat) : Nat :=
  if g=3 then if i=1 then 4 else if i=3 then 0x2900 else if i=9 then Port.p9 else 0
  else if i=0 then Jet.m2 else if i=1 then Jet.m3 else if i=4 then Jet.m6 else
       if i=10 then Jet.m12 else 0
def refBits (g i u p q:Nat) := u+2^(low g i)*(p+2^(len g i)*q)
def answer (g i u p q:Nat) := (mask g i).testBit (refBits g i u p q)
def pack (t u h v:Nat) := 2^11*(2^11*(2^7*v+h)+u)+t
def wing (g i p:Nat) := 2^(7-len g i)*p+(2^(7-len g i)-2^(low g i))
def plan (g i u p q:Nat) :=
  pack (start g i) u (wing g i p) (2^(high g i)*q)

def forced (g i q:Nat) := if q=0 then 0 else high g i+q.log2+1
def rem (g i q:Nat) := low g i-forced g i q
def place (g i:Nat) : Nat → Nat
  | 0 => 0
  | q+1 => place g i q+2^(rem g i q+len g i)
def step (g i K N u p q j:Nat) :=
  let m:=plan g i u p q
  if answer g i u p q then ref K N m (j/64) else escape g K N m j
def load (g i K N:Nat) (R:Nat) :=
  every (fun q=>every (fun p=>every (fun t=>
    step g i K N (fill (forced g i q) t) p q
      ((R >>> (17*(place g i q+2^(rem g i q)*p+t)))%2^17))
       (2^(rem g i q))) (2^(len g i))) (2^(low g i-high g i))
def short (g i:Nat) :=
  let t:=fill (7-g) (start g i)
  (((List.range 6).any (first g t)) || ((List.range 8).any (fun j=>next t (j+6)))) &&
  mask g i == 0
def Done (g i K N:Nat) : Prop := short g i ∨ ∃ R,load g i K N R
def Jobs (g K N:Nat) := ∀ i,i<g+7 → Done g i K N

theorem solve (lo:31≤a) (hg:g=3∨g=4) (ap:Book g K N)
    (ok:Done g i K N) (h:Row a g P (plan g i u b q))
    (_l:i<g+7) (p:b<2^(len g i)) (v:q<2^(low g i-high g i))
    (z:∃ t,t<2^(rem g i q) ∧ u=fill (forced g i q) t) :
    Loss a 8 (trigger a g) P ↔ answer g i u b q := by
  rcases ok with auto|⟨R,f⟩
  · rw [short,Bool.and_eq_true,beq_iff_eq] at auto
    have top:start g i<2^(g+7):=by unfold start;have:=Nat.two_pow_pos (g+7);have:=Nat.two_pow_pos i;omega
    have fac:plan g i u b q%2^(g+7)=start g i:=by
      rw [plan,pack,show 2^11=2^(g+7)*2^(11-(g+7)) by rw [←Nat.pow_add,show g+7+(11-(g+7))=11 by omega],
         Nat.mul_assoc,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt top]
    apply iff_of_false
    · intro loss
      apply (recursion.mp loss).1
      rw [h.test lo hg,fire,fac,Shelf.scan,Shelf.pressure,auto.1];rfl
    simp [answer,auto.2]
  obtain ⟨t,r,rfl⟩:=z
  unfold load at f
  have w1:=Jet.get f v
  have w2:=Jet.get w1 p
  have w:=Jet.get w2 r
  unfold step at w;dsimp only at w;split at w
  · rw [ref,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at w
    exact iff_of_true (policy lo hg ap h ⟨_,w⟩) (by assumption)
  exact iff_of_false (deny lo hg h w (fun _ b r=>policy lo hg ap b r)) (by assumption)
end
end Interval.Eight.Locks

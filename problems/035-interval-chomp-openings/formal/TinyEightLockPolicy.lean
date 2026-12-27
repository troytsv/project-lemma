import TinyEightLockGrid
namespace Interval.Eight.Locks
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 95000
variable {a g m n i j k l z x y t u v r e b s : Nat} {P Q:Board}
open Shelf Jet
variable {K N B H d w f q : Nat}

def word (K i:Nat) := (K >>> (40*i)) % 2^40
def ref (K N m j:Nat) := decide (j<N) && word K j == m
def stored (K N m:Nat) := ∃ j,j<N ∧ word K j=m
def escape (g K N m d:Nat) :=
  if d%64<40 then m.testBit (d%64) && ref K N (after g m (d%64)) (d/64)
  else fire g m
def safe (g K N m r:Nat) := !fire g m &&
  Jet.every (fun i=> !m.testBit i ||
    escape g K N (after g m i) ((r >>> (17*i))%2^17)) 40
def checked (g K N R b n:Nat) :=
  Jet.every (fun i=>safe g K N (word K (b+i)) (R >>> (680*i))) n
def Book (g K N:Nat) := ∀ i,i<N→∃ r,safe g K N (word K i) r
theorem join (h:checked g K N r b n) (l:b≤i) (u:i<b+n) : ∃ z,safe g K N (word K i) z := by
  have t:=Jet.get h (show i-b<n by omega)
  rw [show b+(i-b)=i by omega] at t
  exact ⟨_,t⟩

theorem deny (lo:31≤a) (hg:g=3∨g=4) (b:Row a g P m) (c:escape g K N m d)
    (next:∀ {x y},P x→ Row a g (cut a 8 P x) y → stored K N y →
      Loss a 8 (trigger a g) (cut a 8 P x)) : ¬Loss a 8 (trigger a g) P := by
  rw [recursion]
  rintro ⟨h,w⟩
  unfold escape at c;split at c
  · rename_i l
    simp only [ref,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at c
    have p:=(b.read _ l).mp c.1
    exact w ⟨_,p,next p (b.hit lo hg l) ⟨_,c.2⟩⟩
  exact h ((b.test lo hg).mpr c)

theorem policy (lo:31≤a) (hg:g=3∨g=4) (ap:Book g K N)
    (b:Row a g P m) (p:stored K N m) : Loss a 8 (trigger a g) P := by
  induction z:count P (2*a+11) using Nat.strongRecOn generalizing P m with
  | ind k ih =>
    obtain ⟨i,l,rfl⟩:=p
    obtain ⟨w,r⟩:=ap i l
    simp only [safe,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true] at r
    rw [recursion]
    refine ⟨fun d=>r.1 ((b.test lo hg).mp d),?_⟩
    rintro ⟨x,p,q⟩
    obtain ⟨j,u,rfl⟩:=b.all x p
    have c:=Jet.get r.2 u
    simp only [(b.read _ u).mpr p,Bool.not_true,Bool.false_or] at c
    apply deny lo hg (b.hit lo hg u) c _ q
    intro y e t b1 r1
    have m1:=dropSize a 8 p _ (show slot a g j<2*a+11 by unfold slot rest;split <;> first |omega|split <;>omega)
    have m2:=dropSize a 8 t _ (show y<2*a+11 by
      obtain ⟨s,v,rfl⟩:=b.all _ t.1;unfold slot rest;split <;>first|omega|split <;>omega)
    exact ih _ (Nat.lt_trans m2 (z ▸ m1)) b1 r1 rfl
end
end Interval.Eight.Locks

import TinyEightLockAnswers
namespace Interval.Eight.Locks
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 95000
variable {a g m n i j k l z x y t u v r e b s : Nat} {P Q:Board}
open Shelf Jet
variable {K N B H d w q : Nat}

def frontTest (g u:Nat) :=
  let t:=fill (7-g) (2^(g+7)-1)
  let q:=fill (depth g) u
  (List.range 6).any (first g t) || (List.range 8).any (fun i=>next t (i+6)) ||
  last g t q || [1,3,5].any (Shelf.early g t q)

def rearTest (g r:Nat) :=
  [4,6,8,10].any (fun d=>decide (g<d) && late g (fill (7-g) (2^(g+7)-1)) 15 r d)

theorem separate (hg:g=3 ∨ g=4) (b:u<2^(2*g+2)) :
    scan g (2^(g+7)-1) u r = rearTest g r := by
  have full:every (fun i=> !frontTest g i) (2^(2*g+2)):=by
    rcases hg with rfl|rfl <;> decide +kernel
  have k:=get full b
  rw [Bool.not_eq_true'] at k
  unfold frontTest at k;dsimp only at k
  rw [scan,pressure,k,Bool.false_or]
  unfold rearTest
  have e:∀ d, d=4 ∨ d=6 ∨ d=8 ∨ d=10 →
      (decide (g<d) && late g (fill (7-g) (2^(g+7)-1)) (fill (depth g) u) r d)=
      (decide (g<d) && late g (fill (7-g) (2^(g+7)-1)) 15 r d):=by
    intro d v
    by_cases l:g<d
    · have v1:(if d≤6 then (fill (depth g) u/2^(6-d))%2 else 1)=
          (if d≤6 then (15/2^(6-d))%2 else 1):=by
        unfold fill depth
        rcases hg with rfl|rfl <;>rcases v with rfl|rfl|rfl|rfl <;>split <;> omega
      unfold late endKey;rw [v1]
    simp [l]
  simp only [List.any_cons,List.any_nil,e 4 (by decide),e 6 (by decide),e 8 (by decide),e 10 (by decide)]

theorem cold3 (l:u<64) : rearTest 3 (u+64*127)=false := by
  have t:every (fun i=> !rearTest 3 (i+64*127)) 64:=by decide +kernel
  have u:=get t l;rw [Bool.not_eq_true'] at u;exact u
theorem cold4 (l:u<16) : rearTest 4 (511+512*u)=false := by
  have t:every (fun i=> !rearTest 4 (511+512*i)) 16:=by decide +kernel
  have u:=get t l;rw [Bool.not_eq_true'] at u;exact u
theorem warm3 (l:u<64) (h:i<7) : rearTest 3 (u+64*(127-2^i)):=by
  have t:every (fun j=>every (fun k=>rearTest 3 (j+64*(127-2^k))) 7) 64:=by decide +kernel
  have q:=get t l;have x:=Jet.get q h;exact x
theorem warm4 (l:u<16) (h:i<9) : rearTest 4 (511-2^i+512*u):=by
  have t:every (fun j=>every (fun k=>rearTest 4 (511-2^k+512*j)) 9) 16:=by decide +kernel
  have q:=get t l;have x:=Jet.get q h;exact x

theorem inactive (lo:31≤a) (hg:g=3 ∨ g=4)
    (f:∀ i,i<g+7 → P i)
    (w:∀ i,a-(4*g-4)≤i→i<a-(2*g-5)→P (rest a g+i)) :
    ¬Shelf.trigger a g P := by
  rw [Shelf.trigger,digFull (fun i h=>by rw [Nat.zero_add];exact f i h),separate hg (width _ _ _)]
  rcases hg with rfl|rfl
  · rw [show (13:Nat)=6+7 from rfl,←chain (show rest a 3+(a-8)=2*a+3-17+6 by unfold rest;omega),
      digFull (x:=rest a 3+(a-8)) (fun i t=>by rw [Nat.add_assoc];exact w _ (by omega) (by omega)),
      cold3 (width _ _ _)]
    decide
  rw [show (13:Nat)=9+4 from rfl,←chain (rfl:2*a+4-17+9=2*a+4-17+9),
    digFull (n:=9) (fun i t=>by
      rw [show 2*a+4-17+i=rest a 4+(a-12+i) by unfold rest;omega];exact w _ (by omega) (by omega)),
    cold4 (width _ _ _)]
  decide
end
end Interval.Eight.Locks

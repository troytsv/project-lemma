import TinyEightCubeCheck
namespace Interval.Eight.Packed
open Cube
variable {w i n r t:Nat}

def put (n i q p:Nat) : Nat :=
  (q &&& duplicate n i (p >>> 2^i)) ||| ((sky n ^^^ q) &&& duplicate n i p)

def write (w i:Nat) (b:Bool) : Nat :=
  let x:=if w.testBit i then w-2^i else w
  if b then 2^i+x else x

theorem write_ok (w i:Nat) (b:Bool) (k:Nat) :
    (write w i b).testBit k=if i=k then b else w.testBit k := by
  let x:=if w.testBit i then w-2^i else w
  have e : ∀ j,x.testBit j ↔ w.testBit j ∧ j≠i := swap w i
  have u:x.testBit i=false:=Bool.eq_false_iff.mpr fun h=>(e _|>.mp h).2 rfl
  cases b
  · change x.testBit k=_
    by_cases h:i=k
    · subst k;rw [ite_eq_left rfl];exact u
    apply Bool.eq_iff_iff.mpr
    simp [h,e,Ne.symm h]
  change (2^i+x).testBit k=_
  have t:(2^i+x).testBit i=true:=by rw [Nat.testBit_two_pow_add_eq,u];rfl
  by_cases h:i=k
  · subst k;rw [ite_eq_left rfl];exact t
  have r:=erase t k
  rw [Nat.add_sub_cancel_left] at r
  exact Bool.eq_iff_iff.mpr (by simpa [h,e,Ne.symm h] using r.symm)

theorem write_lt (b:Bool) (l:i<n) (m:w<2^n) : write w i b<2^n := by
  apply Nat.lt_pow_two_of_testBit
  intro j k
  rw [write_ok,ite_eq_right (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le m (Nat.pow_le_pow_right (by decide) k))

theorem put_ok (l:i<n) (m:w<2^n) (q p:Nat) :
    (put n i q p).testBit w = p.testBit (write w i (q.testBit w)) := by
  rw [put,Nat.testBit_or,Nat.testBit_and,Nat.testBit_and,Nat.testBit_xor,
    sky_ok m,dup_ok l m,dup_ok l m,Nat.testBit_shiftRight]
  cases q.testBit w <;> simp [write]

def up (n:Nat) (f:Nat→Nat) (p:Nat) : Nat→Nat
  | 0=>p
  | j+1=>put n j (f j) (up n f p j)

def down (n:Nat) (f:Nat→Nat) (p:Nat) : Nat→Nat
  | 0=>p
  | j+1=>put n (n-1-j) (f (n-1-j)) (down n f p j)

theorem up_ok (m:w<2^n) (f:Nat→Nat) (p:Nat) (l:r≤n)
    (test:∀ k,k<r→∀ v:Nat,v<2^n→(∀ j,j≤k→v.testBit j=w.testBit j)→
         (f k).testBit v=t.testBit k)
    (rest:∀ k,r≤k→w.testBit k=t.testBit k) :
    (up n f p r).testBit w = p.testBit t := by
  induction r generalizing w with
  | zero =>
    have e:w=t:=Nat.eq_of_testBit_eq (fun i=>rest i (by omega))
    rw [e,up]
  | succ r ih =>
    rw [up,put_ok (by omega) m]
    refine ih (write_lt _ (by omega) m) (by omega) ?_ ?_
    · intro k h v s eq
      apply test k (by omega) v s
      intro j b;rw [eq _ b,write_ok,ite_eq_right (by omega)]
    intro k h
    rw [write_ok];split
    · subst k;exact test r (by omega) w m (fun _ _=>rfl)
    exact rest k (by omega)

theorem down_ok (m:w<2^n) (f:Nat→Nat) (p:Nat) (l:r≤n)
    (test:∀ k,n-r≤k→k<n→∀ v:Nat,v<2^n→(∀ j,k≤j→v.testBit j=w.testBit j)→
         (f k).testBit v=t.testBit k)
    (rest:∀ k,k<n-r ∨ n≤k→w.testBit k=t.testBit k) :
    (down n f p r).testBit w = p.testBit t := by
  induction r generalizing w with
  | zero =>
    have e:w=t:=Nat.eq_of_testBit_eq (fun i=>rest i (by omega))
    rw [e,down]
  | succ r ih =>
    rw [down,put_ok (by omega) m]
    refine ih (write_lt _ (by omega) m) (by omega) ?_ ?_
    · intro k h g v s eq
      apply test k (by omega) g v s
      intro j b;rw [eq _ b,write_ok,ite_eq_right (by omega)]
    intro k h
    rw [write_ok];split
    · subst k;exact test _ (by omega) (by omega) w m (fun _ _=>rfl)
    exact rest k (by omega)

end Interval.Eight.Packed

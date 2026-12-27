import TinyEightCube
import UpperPassWord

namespace Interval.Eight.Cube

theorem plane_ok (n k m : Nat) (small : k<n) :
    (plane k n).testBit m = (decide (m<2^n) && m.testBit k) := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    have top : 2^(n+1)=2^n+2^n := by rw [Nat.pow_succ];omega
    rw [plane,top]
    by_cases eq:k=n
    · subst k
      rw [ite_eq_left rfl, Nat.testBit_shiftLeft, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
      by_cases h:m<2^n
      · rw [Nat.testBit_lt_two_pow h]; simp [show ¬m≥2^n by omega]
      by_cases b:m<2^n+2^n
      · have high := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
            (show 2^n ≤ m by omega) (show m<2^(n+1) by omega)
        simp [b,high,show m≥2^n by omega,show m-2^n<2^n by omega]
      simp [b,show ¬m-2^n<2^n by omega]
    have lt:k<n:=by omega
    rw [ite_eq_right eq, Nat.testBit_or, Nat.testBit_shiftLeft, ih _ lt, ih _ lt]
    by_cases h:m<2^n
    · simp [h,show m<2^n+2^n by omega,show ¬m≥2^n by omega]
    have vv : (m-2^n).testBit k=m.testBit k := by
      have t:=Nat.testBit_two_pow_add_gt lt (m-2^n)
      rwa [show 2^n+(m-2^n)=m by omega,eq_comm] at t
    simp [h,vv,show m≥2^n by omega,show m-2^n<2^n ↔ m<2^n+2^n by omega]

theorem sky_ok {n m : Nat} (small : m<2^n) :
    (sky n).testBit m=true := by
  simp [sky,Nat.shiftLeft_eq,small]

theorem lift_ok {n k m : Nat} (h : k<n) (b : m<2^n) (z : Nat) :
    (lift n k z).testBit m = (m.testBit k && z.testBit (m-2^k)) := by
  rw [lift,Nat.testBit_and,plane_ok _ _ _ h,Nat.testBit_shiftLeft]
  by_cases a:m.testBit k=true
  · simp [a,b,Nat.ge_two_pow_of_testBit a]
  simp [Bool.eq_false_iff.mpr a]

theorem dup_ok {n k m : Nat} (h : k<n) (b : m<2^n) (z : Nat) :
    (duplicate n k z).testBit m =
      z.testBit (if m.testBit k then m-2^k else m) := by
  unfold duplicate
  rw [Nat.testBit_or,lift_ok h b,Nat.testBit_and,Nat.testBit_xor,sky_ok b,
    plane_ok _ _ _ h]
  by_cases a:m.testBit k=true
  · have p := Nat.ge_two_pow_of_testBit a
    have n0 : (m-2^k).testBit k=false := by
      have t:=Nat.testBit_two_pow_add_eq (m-2^k) k
      rw [show 2^k+(m-2^k)=m by omega,a] at t
      simp at t
      exact t
    rw [Nat.testBit_and,Nat.testBit_xor,sky_ok (n:=n) (m:=m-2^k) (Nat.lt_of_le_of_lt (Nat.sub_le ..) b),plane_ok _ _ _ h]
    simp [b,a,n0]
  simp [b,Bool.eq_false_iff.mpr a]
end Interval.Eight.Cube

namespace Interval.Eight.Cube
variable {n x z m : Nat} {P : Board} {f : Nat → Nat}

theorem some_eq (f : Nat → Nat) (n m : Nat) :
    (either f n).testBit m ↔ ∃ j, j<n ∧ (f j).testBit m := by
  induction n with
  | zero => simp [either]
  | succ n ih =>
    rw [either,Nat.testBit_or,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨i,l,p⟩|p)
      · exact ⟨i,by omega,p⟩
      exact ⟨n,by omega,p⟩
    rintro ⟨i,l,p⟩
    by_cases e:i=n
    · exact Or.inr (e ▸ p)
    exact Or.inl ⟨i,by omega,p⟩

theorem no_eq (h : ∀ j, j<n → ((f j).testBit m ↔ P (z+j))) :
    ¬(either f n).testBit m ↔ pop P z (z+n)=0 := by
  rw [some_eq]
  constructor
  · intro g
    exact pop0 (fun i l v p => g ⟨i-z,by omega,(h _ (by omega)).mpr
      (by rwa [show z+(i-z)=i by omega])⟩)
  rintro t ⟨j,p,q⟩
  have :=popDrop (Q:=fun k=>P k ∧ k≠z+j) (show z≤z+j by omega)
    (show z+j<z+n by omega) ((h j p).mp q) (fun _ _ _ => Iff.rfl)
  omega

theorem flip_eq (h : ∀ j, j<n → ((f j).testBit m ↔ P (z+j))) :
    (flip f n).testBit m ↔ pop P z (z+n)%2=1 := by
  induction n with
  | zero =>
    have p:pop P z z=0:=pop0 (fun _ u w => by omega)
    simp [flip,p]
  | succ n ih =>
    have i:=ih (fun j l => h j (by omega))
    have l:=h n (by omega)
    rw [flip,Nat.testBit_xor, Nat.add_succ, pop,ite_eq_left (by omega)]
    rcases digit P (z+n) with ⟨a,b⟩|⟨a,b⟩
    · cases e : (flip f n).testBit m <;> simp [a,l.mpr b,e] at i ⊢ <;> omega
    · have g:(f n).testBit m=false:=Bool.eq_false_iff.mpr (fun q => b (l.mp q))
      simp [a,g,i]
end Interval.Eight.Cube


namespace Interval.Eight.Cube

theorem erase {m k : Nat} (act : m.testBit k) (j : Nat) :
    (m-2^k).testBit j ↔ m.testBit j ∧ j≠k := by
  simpa only [Nat.shiftLeft_eq,Nat.one_mul] using UpperPass.erased act j

theorem swap (m k j : Nat) :
    (if m.testBit k then m-2^k else m).testBit j ↔ m.testBit j ∧ j≠k := by
  split
  · exact erase (by assumption) j
  by_cases e:j=k
  · simp_all
  simp [e]

theorem jam_ok {n m r : Nat} (h : r≤n) (v : m<2^n) (z : Nat) :
    (jam n z r).testBit m = z.testBit (m%2^(n-r)) := by
  induction r generalizing m with
  | zero => simp [jam,Nat.mod_eq_of_lt v]
  | succ r ih =>
    rw [jam,dup_ok (by omega) v, ih (by omega) (by split; exact Nat.lt_of_le_of_lt (Nat.sub_le ..) v;exact v)]
    congr 1
    apply Nat.eq_of_testBit_eq
    intro j
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,swap]
    by_cases e : m.testBit j = true <;> simp [e] <;> omega

def child (m i : Nat) :=
  if i<6 then (m-2^i)%2^(13+i) else m-2^i

theorem child_ok {m k : Nat} (act : m.testBit k) (j : Nat) :
    (child m k).testBit j ↔ m.testBit j ∧ j≠k ∧ (6≤k ∨ j<13+k) := by
  unfold child
  split <;> simp only [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,erase act] <;> by_cases e:m.testBit j=true <;> simp [e] <;> omega

theorem exits_ok {m r : Nat} (v : m<2^19) (h : r≤19) (z : Nat) :
    (exits 19 z r).testBit m ↔ ∃ i, 19-r≤i ∧ i<19 ∧ m.testBit i ∧ z.testBit (child m i) := by
  induction r with
  | zero =>
    rw [exits,Nat.zero_testBit]
    simp only [Bool.false_eq_true,false_iff,not_exists]
    intro i;omega
  | succ r ih =>
    rw [exits,Nat.testBit_or,Bool.or_eq_true,ih (by omega),lift_ok (by omega) v,Bool.and_eq_true]
    have q : (if r+6<19 then z else jam 19 z (r+7-19)).testBit (m-2^(19-1-r)) =
        z.testBit (child m (19-1-r)) := by
      unfold child
      split
      · rw [ite_eq_right (by omega)]
      rw [ite_eq_left (by omega : 19-1-r<6),jam_ok (by omega) (Nat.lt_of_le_of_lt (Nat.sub_le ..) v)]
      rw [show 19-(r+7-19)=13+(19-1-r) by omega]
    rw [q]
    constructor
    · rintro (⟨i,u,w,f⟩|a)
      · exact ⟨i,by omega,w,f⟩
      exact ⟨_,by omega,by omega,a⟩
    rintro ⟨i,u,w,f⟩
    by_cases b:i=19-1-r
    · exact Or.inr (b ▸ f)
    exact Or.inl ⟨i,by omega,w,f⟩

end Interval.Eight.Cube


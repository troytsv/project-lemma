import TinyEightLowData
namespace Interval.Eight.Rock
open Cube
noncomputable section
variable {a g i j k l m n r x y z b d : Nat} {P Q : Board}
set_option maxHeartbeats 2000000
set_option maxRecDepth 120000

def endMask (g d:Nat) :=
  if g=3 then (if d=0 then Cube.Head.p2 else Cube.Head.p3)
  else (if d=0 then Cube.Next.p5 else Cube.Next.p4)

def d0 (i:Nat) := if i=6 then 1 else 0
def pos (i z:Nat) :=
  z%2^i + 2^i*((126 + d0 i) + 128*(z/2^i))
def early (g:Nat) := if g=3 then Cube.Head.low else Interval.Eight.Next.lowGate
def fixed (g i:Nat) :=
  early g ||| endMask g (1-d0 i) |||
  either (fun j=>lift 19 (i+1-d0 i+j) (endMask g (d0 i))) (6+d0 i)
def probe (g i z : Nat) :=
  ((endMask g (d0 i)).testBit (pos i z) == (base g i).testBit z) &&
  ((fixed g i).testBit (pos i z) == (clash g i).testBit z)


def compress (p i : Nat) : Nat → Nat
  | 0 => p >>> (2^i*(126+d0 i))
  | k+1 =>
    let w:=compress p i k
    let b:=plane (i+k) 19
    (w &&& (sky 19 ^^^ b)) ||| ((w >>> (127*2^(i+k))) &&& b)

theorem compress_ok (p : Nat) (u:i≤6) (v:k≤6) (d:2^(i+k) ∣ m)
    (h:z<2^k) (l:b<2^i) (s:m+128*(2^i*z)+b<2^19) :
    (compress p i k).testBit (m+2^i*z+b) =
      p.testBit (m+128*(2^i*z)+b + 2^i*(126+d0 i)) := by
  induction k generalizing m z with
  | zero =>
    have q:z=0:=by omega
    simp [compress,q,Nat.testBit_shiftRight,Nat.add_comm]
  | succ k ih =>
    have j:i+k<19:=by omega
    have w:m+2^i*z+b<2^19:=by omega
    have y:(m+2^i*z+b).testBit (i+k)=z.testBit k:=by
      obtain ⟨t,rfl⟩:=d
      rw [Nat.add_assoc,Nat.testBit_two_pow_mul_add _
        (by rw [Nat.pow_add];have :=Nat.mul_le_mul_left (2^i) h;rw [Nat.mul_succ] at this;omega),
        ite_eq_left (by omega),Nat.testBit_two_pow_mul_add _ l,ite_eq_right (by omega),Nat.add_sub_cancel_left]
    have d':=Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega:i+k≤i+(k+1))) d
    rw [compress,Nat.testBit_or,Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftRight,
      Nat.testBit_xor,plane_ok _ _ _ j,sky_ok w,y,decide_eq_true w]
    by_cases q:z<2^k
    · rw [Nat.testBit_lt_two_pow q,ih (by omega) d' q s];simp
    rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_gt q) h]
    simp only [Bool.and_true,Bool.true_xor,Bool.not_true,Bool.and_false,Bool.false_or]
    have zz : 2^i*(z-2^k)+2^(i+k)=2^i*z:=by
      rw [Nat.pow_add,← Nat.mul_add,Nat.sub_add_cancel (by omega)]
    have dd:2^(i+k) ∣ m+128*2^(i+k):=Nat.dvd_add d' (Nat.dvd_mul_left _ _)
    rw [show 127*2^(i+k)+(m+2^i*z+b)=(m+128*2^(i+k))+2^i*(z-2^k)+b by omega,
      ih (by omega) dd (by rw [Nat.pow_succ] at h;omega) (by omega)]
    congr 1
    omega

def word (p i : Nat) := compress p i 6 &&& sky (i+6)

theorem word_ok (p : Nat) (u:i≤6) (s:z<2^(i+6)) :
    (word p i).testBit z=p.testBit (pos i z) := by
  have t:=Nat.mod_lt z (Nat.two_pow_pos i)
  have e:=Nat.mod_add_div z (2^i)
  have q : z/2^i<2^6 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos i)).mpr (by rw [Nat.mul_comm,←Nat.pow_add];exact s)
  have :=Nat.pow_le_pow_right (by decide:0<2) (by omega:i+6≤12)
  have c:=compress_ok (m:=0) p u (Nat.le_refl _) (Nat.dvd_zero _) q t (by omega)
  rw [word,Nat.testBit_and,sky_ok s,Bool.and_true,←show 0+2^i*(z/2^i)+z%2^i=z by omega,c]
  rw [show 0+2^i*(z/2^i)+z%2^i=z by omega,pos,Nat.mul_add _ (126+d0 i),Nat.mul_left_comm (2^i) 128]
  congr 1
  omega

def check (g i : Nat) :=
  (word (endMask g (d0 i)) i == base g i) && (word (fixed g i) i == clash g i)

theorem top : ∀ g:Fin 2, ∀ i:Fin 7, check (3+g.val) i.val = true := by decide +kernel

theorem read (g0:g=3 ∨ g=4) (h:i≤6) (s:z<2^(i+6)) :
    (endMask g (d0 i)).testBit (pos i z) = (base g i).testBit z ∧
    (fixed g i).testBit (pos i z) = (clash g i).testBit z := by
  have t:=top ⟨g-3,by omega⟩ ⟨i,by omega⟩
  simp only [check,show 3+(g-3)=g by omega,Bool.and_eq_true,beq_iff_eq] at t
  rw [← word_ok _ h s,← word_ok (fixed g i) h s,t.1,t.2]
  exact ⟨rfl,rfl⟩
#print axioms read

end
end Interval.Eight.Rock

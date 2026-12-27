import TinyEightTower
namespace Interval.Eight.Roof
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 120000
variable {a g m n i j k l z x y t b r e h s : Nat} {P Q:Board}
def slot (a i:Nat) :=
  if i<19 then a-7+i else if i<31 then 2*a-7+(i-19) else 3*a-6+(i-31)

def masks:Nat := 0x7fffffffffeffffffffffdffffffffffbffffffffff7fffffffffeffffffffffdffffffffffbffffffffff7fffffffffeffffffffffdfffffffdffbfffffff3ff7ffffffc7fefffffff0ffdffffffc1ffbffffff03ff7fffffc07feffffff00ffdfffffc01ffbfffff003ff7ffffc007fefffff001ffdffffe007ffbffffc01fff7ffff807ffefffff01fffdffffe07fffbffffc1ffff7ffff87fffefff7f0ffffdffcfe1ffffbff1fc3ffff7fc3f87fffeff07e0ffffdfc0f81ffffbf01e03ffff7c03807fffef00600ffffdc00801ffffb000003ffff4000007fffe
def keep (i:Nat) := (masks >>> (42*i))%2^42
def remove (m i:Nat) := m &&& keep i
def tail (m:Nat) := m%128
def u (m:Nat) := m/128%4096
def nHi (m:Nat) := m/2^19%128
def v (m:Nat) := m/2^26%32
def face (m:Nat) := 2^6*(m%8192)+63
def base (m:Nat) := 8192*nHi m + m%8192

structure View (a:Nat) (P:Board) (m:Nat) : Prop where
  front : Front a 8 allPts 0 P
  cap : ∀ x,P x → x<2*a+5 ∨ 3*a-6≤x ∧ x<3*a+5
  full : ∀ x,x<a-7 → P x
  size : m<2^42
  read : ∀ i,i<42 → (m.testBit i ↔ P (slot a i))

def Row (a:Nat) (P:Board) (m:Nat) := View a P m ∧ ∀ x,a+12≤x → x<2*a-7 → P x

def Hole (a:Nat) (P:Board) (e:Nat) :=
  (e=0 ∧ ∀ x,a+12≤x → x<2*a-7 → P x) ∨
  (∃ y,a+12≤y ∧ y<2*a-7 ∧ e=(if y=a+12 then 1 else 2) ∧
     ∀ x,a+12≤x → x<2*a-7 → (P x ↔ x≠y))

theorem numbers : ∀ i:Fin 42,∀ j:Fin 42, (keep i).testBit j ↔ ¬D 31 8 (slot 31 i) (slot 31 j) :=
  by unfold D;decide +kernel

theorem View.hit (lo:31≤a) (b:View a P m) (l:i<42) :
    View a (cut a 8 P (slot a i)) (remove m i) := by
  refine ⟨b.front.cutAt (by omega),fun x p=>b.cap _ p.1,fun x t=>⟨b.full _ t,?_⟩,
    Nat.lt_of_le_of_lt Nat.and_le_left b.size,?_⟩
  · unfold D slot
    repeat' first | omega | split
  intro j h
  rw [remove,Nat.testBit_and,Bool.and_eq_true,b.read _ h,cut]
  refine and_congr_right fun _=>?_
  have q:=numbers ⟨i,l⟩ ⟨j,h⟩
  dsimp only at q
  rw [q]
  unfold D slot
  repeat' first|omega|split

theorem Row.hit (lo:31≤a) (b:Row a P m) (l:i<42) :
    Row a (cut a 8 P (slot a i)) (remove m i) := by
  refine ⟨b.1.hit lo l,fun x v w=>⟨b.2 x v w,?_⟩⟩
  unfold D slot
  repeat' first|omega|split

theorem View.late (lo:31≤a) (b:View a P m) (l:a+12≤x) (h:x<2*a-7) :
    View a (cut a 8 P x) (m%2^31) := by
  refine ⟨b.front.cutAt (by omega),fun x p=>b.cap _ p.1,fun x' t=>⟨b.full _ t,by unfold D;omega⟩,
    Nat.lt_of_le_of_lt (Nat.mod_le ..) b.size,?_⟩
  intro i r
  rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,b.read _ r,cut,and_comm]
  refine and_congr_right fun _=>?_
  unfold D slot
  repeat' first | omega | split

theorem Row.late (lo:31≤a) (b:Row a P m) (l:a+12≤x) (h:x<2*a-7) :
    Hole a (cut a 8 P x) (if x=a+12 then 1 else 2) := by
  refine Or.inr ⟨x,l,h,rfl,?_⟩
  intro y l h
  rw [cut,and_iff_right (b.2 _ l h)]
  unfold D;omega

end
end Interval.Eight.Roof

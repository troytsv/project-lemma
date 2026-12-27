module

public import Lemma034.TintPair

@[expose] public section

namespace Chomp.Screen
open Numbers Series Fan Exchange Box Spikes Actual Fence Band
variable {E W T G V U : Pool} {J d i j k u v x y z a b p q r s : Nat}
variable {P Y : Bool → Pool} {c : Nat → Int} {f : Nat → Nat}
variable {L H : Nat → Nat → Int}
def faithful (E : Pool) (c : Nat → Int) :=
  ∀ x y z a b r, E x → E y → E z → E a → E b → E r → x+y+z=a+b+r →
    c x+c y+c z=c a+c b+c r

theorem faithful.two (g : faithful E c) (x' : E x) (y' : E y) (a' : E a)
    (b' : E b) (e : x+y=a+b) : c x+c y=c a+c b :=
  by have := g _ _ _ _ _ _ x' y' x' a' b' x' (by omega)
     omega

def covers (E T V : Pool) :=
  ∀ i j r, T i → T j → E r → hits E r i → hits E r j →
    ∃ p, V p ∧ ¬hits E p i ∧ ¬hits E p j

def hasEnd (E T : Pool) (s i : Nat) :=
  T i ∧ ∃ x, E x ∧ s=i+x

structure Guards (E T V : Pool) (L : Nat → Nat → Int) : Prop where
  rows : ∀ r, V r → E r
  cover : covers E T V
  avoid : ∀ x y z, E x → E y → E z → ∃ r, V r ∧ L r x=0 ∧ L r y=0 ∧ L r z=0
  sum : ∀ r, V r → faithful E (L r)
  self : ∀ r, V r → L r r=1
  only : ∀ r y, V r → E y → 0<L r y → y=r
  cancel : ∀ r y, V r → E y → L r y<0 → T (r+y)
  neutral : ∀ r x y, V r → E x → E y → T (x+y) → L r x+L r y=0

structure Traces (E T V : Pool) (H : Nat → Nat → Int) (idc : Nat → Nat) : Prop where
  uniform : ∀ i j p, T i → T j → V p → idc i=idc j → hits E p i → hits E p j
  central : ∀ i j, T i → T j → idc i=0 → ∃ p, E p ∧ hits E p i ∧ hits E p j
  sum : ∀ t, T t → faithful E (H t)
  bound : ∀ t x, T t → E x → 0≤H t x ∧ H t x≤2
  good : ∀ t x y, T t → E x → E y → x+y=t → H t x+H t y=2
  zero : ∀ t x y, T t → E x → E y → T (x+y) → idc (x+y)≠idc t → H t x+H t y=0
  full : ∀ t x, T t → E x → idc t≠0 → H t x=2 → hits E x t
  one : ∀ i j x, T i → T j → E x → H i x=2 → H j x=2 → idc i=idc j

def missed (V W : Pool) (x : Nat) := ∃ r, V r ∧ ¬hits W r x

structure Markers (E W G : Pool) (f : Nat → Nat) : Prop where
  agree : ∀ x y a b, E x → W y → E a → W b → x+y=a+b → f y=f b
  ordinary : ∀ y, W y → f y=0 → ∃ a b, E a ∧ E b ∧ y=a+b
  fresh : ∀ y, W y → f y≠0 → ∃ a, E a ∧ f y=a+y
  gone : ∀ y, W y → f y≠0 → missed G W (f y)

end Chomp.Screen

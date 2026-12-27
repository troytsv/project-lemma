module

public import Lemma034.SealSmall

@[expose] public section

namespace Chomp.Screen
open Numbers Series Fan Exchange Box Spikes Actual Fence Band
variable {E W T G V U : Pool} {J d i j k u v x y z a b p q r s : Nat}
variable {P Y : Bool → Pool} {c : Nat → Int} {f idc : Nat → Nat}
variable {L H : Nat → Nat → Int}
namespace Traces
variable (t : Traces E T V H idc)
include t

theorem difference (l : Layout E W T J d) (a : T i) (b : T j) (k : idc i≠idc j)
    (u : E x) (v : E y) (z : i+x=j+y) : H j x=2 ∧ H i y=2 := by
  obtain ⟨r,h,q,w,e⟩ := l.prescribed _ a
  obtain ⟨p,g,m,n,o⟩ := l.prescribed _ b
  have ii := t.good _ _ _ a q w e.symm
  have jj := t.good _ _ _ b m n o.symm
  have ij := t.zero _ _ _ a m n (o ▸ b) (by rw [← o];exact Ne.symm k)
  have ji := t.zero _ _ _ b q w (e ▸ a) (by rw [← e];exact k)
  have := t.sum i a _ _ _ _ _ _ q w u m n v (by omega)
  have := t.sum j b _ _ _ _ _ _ q w u m n v (by omega)
  have := t.bound i x a u
  have := t.bound j x b u
  have := t.bound i y a v
  have := t.bound j y b v
  constructor <;> omega

theorem mates (l : Layout E W T J d) (a : hasEnd E T s i)
    (b : hasEnd E T s j) (k : idc i≠idc j) :
    ∃ p, E p ∧ hits E p i ∧ hits E p j := by
  obtain ⟨aa,x,u,e⟩ := a
  obtain ⟨bb,y,v,q⟩ := b
  obtain ⟨r,h⟩ := t.difference l aa bb k u v (e.symm.trans q)
  by_cases b' : idc j=0
  · obtain ⟨p,c,i',j'⟩ := t.central _ _ bb aa b'
    exact ⟨_,c,j',i'⟩
  obtain ⟨p,g,j'⟩ := t.full _ _ bb u b' r
  exact ⟨p,g,⟨y,v,by omega⟩,x,u,by omega⟩

theorem two (l : Layout E W T J d) (a : hasEnd E T s i)
    (b : hasEnd E T s j) (k : idc i≠idc j) (e : hasEnd E T s r) : idc r=idc i ∨ idc r=idc j := by
  by_cases v : idc r=idc i
  · exact .inl v
  obtain ⟨aa,x,u,ex⟩ := a
  obtain ⟨bb,y,h,ey⟩ := b
  obtain ⟨cc,z,g,ez⟩ := e
  have q := t.difference l aa bb k u h (ex.symm.trans ey)
  have p := t.difference l aa cc (Ne.symm v) u g (ex.symm.trans ez)
  exact .inr (t.one r j x cc bb u p.1 q.1)

end Traces
end Chomp.Screen

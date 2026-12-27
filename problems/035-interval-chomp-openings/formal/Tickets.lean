import Landing
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
def route (m u v b t : Nat) :=
  0<b ∧ b<m ∧ t≤b ∧
    (b+3≤m ∧ (t+1=b ∨ t=b ∧ b%2=0) ∨
     b+2=m ∧ (u=1 ∧ b≤t+1 ∨ u=0 ∧ b=t+2) ∨
     b+1=m ∧ (u=v ∧ t<b ∧ b≤t+2 ∨ u≠v ∧ t=b))

structure Flags (a m u v : Nat) (P : Board) : Prop where
  uBit : bit (top a P) (m-3)=u
  vBit : bit (top a P) (m-2)=v

variable {u : Nat}
theorem Flags.bounds (z : Flags a m u v P) : u≤1 ∧ v≤1 := by
  have := digit (top a P) (m-3)
  have := digit (top a P) (m-2)
  rw [←z.uBit,←z.vBit]; omega

theorem Flags.few (z : Flags a m u v P) (h : Ready a c m P) (l : 4≤m)
    (d : b<m) :
    (b+3≤m ∧ pop (top a P) 0 b=b) ∨
    (b+2=m ∧ pop (top a P) 0 b=m-3+u) ∨
    (b+1=m ∧ pop (top a P) 0 b=m-3+u+v) := by
  by_cases g : b≤m-3
  · exact .inl ⟨by omega,prefixAt h g⟩
  have t : pop (top a P) 0 (m-2)=m-3+u := by
    rw [show m-2=(m-3)+1 by omega,pop,ite_eq_left (Nat.zero_le _),z.uBit,prefixAt h (by omega)]
  by_cases f : b=m-2
  · exact .inr (.inl ⟨by omega,by rw [f,t]⟩)
  exact .inr (.inr ⟨by omega,by
    rw [show b=(m-2)+1 by omega,pop,ite_eq_left (Nat.zero_le _),z.vBit,t]⟩)

theorem Flags.matching (σ : Pass a c) (z : Flags a m u v P) (s : Params a c r m) (h : Ready a c m P)
    (d : route m u v b t) : played a c σ P b (r+t) := by
  obtain ⟨l,g,lt,e⟩ := d
  obtain ⟨f,k⟩ := shortFall s h l g lt
  have sz := s.size; have len := s.length; have em := s.em
  obtain ⟨pu,pv⟩ := z.bounds
  have eq := z.few h s.size g
  have n := ceilNum (by omega) k
  have down (i) (p : top a (drop2 a c P b (r+t)) i) := ((k i).mp p).2
  have allm (_ : b<m) (i) (p : top a (drop2 a c P b (r+t)) i) : i<m :=
    Nat.lt_trans (down i p) g
  by_cases even : num a (drop2 a c P b (r+t))%2=0
  · refine f.flat σ allm (by omega) ?_ even
    intro x w p
    have := f.loc w p
    omega
  obtain ⟨w,tw,wb,odd,ex⟩ : ∃ w, t<w ∧ w≤b ∧ w%2=1 ∧
       (w=b ∨ w+1=b ∧ b=m-2 ∧ u=0) := by
    by_cases a1 : b%2=1
    · exact ⟨b,by omega,by omega,a1,.inl rfl⟩
    exact ⟨b-1,by omega,by omega,by omega,.inr ⟨by omega,by omega,by omega⟩⟩
  have core := f.bright allm tw wb (by omega) odd (.inl g)
  apply core.solo σ
  · intro x w p; have := f.loc w p; omega
  · intro i p
    have := down i p
    by_cases ne : i<w
    · exact ne
    have e1 : i=m-3 := by omega
    have q := bit1 ((k i).mp p).1
    rw [e1,z.uBit] at q
    omega
  · exact (k 0).mpr ⟨h.get (by omega),l⟩
  omega
#print axioms Flags.matching
end
end Layers

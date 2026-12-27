module

public import Lemma034.BandStart

@[expose] public section

namespace Chomp.Band
open Numbers Series Fan Exchange Box Spikes Actual Fence
variable {S U V R A B C D E W X M Z : Pool} {m d h N x y i j k a b p q r z : Nat}
variable {P Y : Bool → Pool} {l : List Nat} {f v : Nat → Nat} {K : Chain.Arena}
variable {J g : Nat} {T G : Pool}

structure Omission (E W T G : Pool) (g : Nat) (P Y : Bool → Pool) : Prop where
  split : ∀ b i, Y b i → ¬Y (!b) i
  rows : ∀ b, ∃ p, P b p
  low : ∀ b p, P b p → E p
  miss : ∀ b p, P b p → ∀ i, T i → (¬hits E p i ↔ Y b i)
  edge : G g
  inside : ∀ p, G p → E p
  flush : ∀ p, G p → ∃ b, ∀ i, T i → Y b i → hits E p i
  other : ∃ p, G p ∧ p≠g
  small : ∀ i, E i → ∃ p, G p ∧ ∀ a, E a → g+i≠p+a
  large : ∀ i, W i → ∃ p, G p ∧ ∀ a, W a → g+i≠p+a

namespace Layout
variable (t : Layout E W T J g) (u : Omission E W T G g P Y)
include t u

theorem clearG (h : i<78*J+g) :
    ∃ p, G p ∧ ¬link (bands J E W) (24*J+p) i := by
  have := t.edge
  by_cases c : link (bands J E W) (24*J+g) i
  · obtain ⟨r,l,b⟩ := c
    rcases l with z|⟨a,v,z⟩|⟨a,v,z⟩|z
    · obtain ⟨p,w,k⟩ := u.other
      have := t.low _ (u.inside p w)
      refine ⟨p,w,?_⟩
      rintro ⟨j,e,y⟩
      rcases e with e|⟨a,_,e⟩|⟨a,_,e⟩|e <;> omega
    · obtain ⟨p,w,k⟩ := u.small a v
      have := t.low _ (u.inside p w)
      have := t.low _ v
      refine ⟨p,w,?_⟩
      rintro ⟨j,e,y⟩
      rcases e with e|⟨r2,v',e⟩|⟨r2,_,e⟩|e
      · omega
      · exact k _ v' (by omega)
      · omega
      omega
    · obtain ⟨p,w,k⟩ := u.large a v
      have := t.low _ (u.inside p w)
      have := t.high _ v
      refine ⟨p,w,?_⟩
      rintro ⟨j,e,y⟩
      rcases e with e|⟨r2,v',e⟩|⟨r2,v',e⟩|e
      · omega
      · have := t.low _ v'
        omega
      · exact k _ v' (by omega)
      omega
    omega
  exact ⟨_,u.edge,c⟩

theorem plan : Plan (bands J E W) (54*J) (24*J+g)
    (panes (24*J) P) (panes (48*J) Y) where
  apart := by
    rintro b _ ⟨j,v,rfl⟩ y
    exact u.split b j v (shift_test.mp y)
  existsRow := by
    intro b
    obtain ⟨p,l⟩ := u.rows b
    exact ⟨_,p,l,rfl⟩
  labels := by
    rintro b _ ⟨i,v,rfl⟩
    exact t.labels.mpr ⟨_,u.low b _ v,rfl⟩
  miss := by
    rintro b _ ⟨p,v,rfl⟩ i h
    obtain ⟨j,r,rfl⟩ := t.holes.mp h
    unfold panes
    rw [t.linked (u.low b p v) r,shift_test]
    exact u.miss b _ v _ r
  resolve := by
    intro i b
    obtain ⟨p,v,z⟩ := t.clearG u (i:=i) (by omega)
    obtain ⟨y,s⟩ := u.flush p v
    have e := u.inside p v
    refine ⟨_,t.labels.mpr ⟨_,e,rfl⟩,z,y,?_⟩
    intro k l w
    obtain ⟨j,a,rfl⟩ := t.holes.mp l
    exact (t.linked e a).mpr (s _ a (shift_test.mp w))

end Layout
end Chomp.Band

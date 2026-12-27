module

public import Lemma034.BandCover

@[expose] public section

namespace Chomp.Band
open Numbers Series Fan Exchange Box Spikes Actual Fence
variable {S U V R A B C D E W X M Z : Pool} {m d h N x y i j k a b p q r z : Nat}
variable {P Y : Bool → Pool} {l : List Nat} {f v : Nat → Nat} {K : Chain.Arena}
variable {J g : Nat} {T G : Pool}

namespace Layout
variable (t : Layout E W T J g)
include t

theorem domain (v : m%2=0) (s : 78*J+g≤m) :
    Numerical (game J m E W) m ∧ ¬game J m E W (m+54*J-1) ∧
      (∀ i, m+54*J≤i → game J m E W i) ∧
      num (2*m+78*J+g) (Atom (game J m E W))+num (6*J) T=m ∧
      num (m+54*J) (PF (game J m E W)) +
        num (6*J) (fun p => E p ∧ ∃ j, T j ∧ hits E p j)+1=m ∧
      (∀ x, Atom (game J m E W) x → x<2*m+78*J+g) ∧
      (∀ x, PF (game J m E W) x → x<m+54*J) := by
  have l := exactData (t.base v s)
  rwa [show 2*m+54*J+(24*J+g)=2*m+78*J+g by omega,t.number,t.support] at l

theorem openingRows (v : m%2=0) (s : 78*J+g≤m) :
    trigger (game J m E W) m (2*m+78*J+g) x ↔ ∃ p, E p ∧ x=m+24*J+p := by
  rw [show 2*m+78*J+g=endAt m (54*J) (24*J+g) by unfold endAt; omega,(t.base v s).cut]
  constructor
  · rintro ⟨a,j,rfl⟩
    obtain ⟨p,u,rfl⟩ := t.labels.mp j
    exact ⟨_,u,by omega⟩
  rintro ⟨p,u,rfl⟩
  exact ⟨_,t.labels.mpr ⟨p,u,rfl⟩,by omega⟩

theorem relations (v : m%2=0) (s : 78*J+g≤m) :
    High (game J m E W) (apery (game J m E W) m) x ↔
      ∃ i, T i ∧ x=2*m+48*J+i := by
  rw [(t.base v s).remainder]
  constructor
  · rintro ⟨a,j,rfl⟩
    obtain ⟨p,u,rfl⟩ := t.holes.mp j
    exact ⟨_,u,by omega⟩
  rintro ⟨p,u,rfl⟩
  exact ⟨_,t.holes.mpr ⟨p,u,rfl⟩,by omega⟩

theorem rowAt (v : m%2=0) (s : 78*J+g≤m) (u : E p) (j : T i) :
    above (game J m E W) (m+24*J+p) (2*m+48*J+i) ↔ hits E p i := by
  have := t.bd _ u
  rw [Nat.add_assoc m,Nat.add_assoc (2*m),(t.base v s).compareLow
    (p:=24*J+p) (by have := t.positive; omega),t.linked u j]
end Layout
end Chomp.Band

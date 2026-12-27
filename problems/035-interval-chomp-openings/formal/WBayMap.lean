import WBayLayout
import WBaySort
import WBayGather
import WBayUnique
import CPass
namespace Current.Wide.Bay
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m e : Nat} {P Q : Pos} {l : List Ink}
variable {x₀ : Nat}
theorem Layout.exactly (m : Layout a p n g x₀ i l) (s : Size a p n g) {d}
    (e : Spot a p n g x₀ k d) (b : i≤k) : ∃ v∈l, d.x=v.x := by
  induction m with
  | stop => have := (e.bound s).1;omega
  | @add r y l f h ih =>
    by_cases eq : k=r
    · exact ⟨y,by simp,unique s e f eq⟩
    obtain ⟨v,q,u⟩ := ih (by omega)
    exact ⟨v,by simp [q],u⟩

theorem Layout.full (m : Layout a p n g x₀ 0 l) (s : Size a p n g) :
    fills (arena a p n g) l := by
  intro x
  constructor
  · intro b
    obtain ⟨i,d,e,rfl⟩ := accounted (u:=x₀) s b
    exact m.exactly s e (Nat.zero_le _)
  rintro ⟨d,u,rfl⟩
  obtain ⟨_,e,_⟩ := m.entry u
  exact (e.bound s).2

theorem Layout.order (m : Layout a p n g x₀ i l) (s : Size a p n g) :
    List.Pairwise (compareAt (small a p n)) l := by
  induction m with
  | stop => simp
  | add f w ih =>
    refine List.pairwise_cons.mpr ⟨?_,ih⟩
    intro d u
    obtain ⟨_,e,b⟩ := w.entry u
    exact sorted s f e b

#print axioms Layout.order
end
end Current.Wide.Bay


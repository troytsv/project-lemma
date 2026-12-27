import RegionCount
namespace Interval
noncomputable section

/-- Parity windows on an interval omitted by a projection. No specification
    of any move outside the initial segment is required. -/
def Windows (a c : Nat) (P : Board) (b : Nat) (W : Nat → Nat → Prop) :=
  ∀ Q, Front a c P b Q →
    ((∃ x, x<b ∧ goodAt a c off Q x) ↔
      ∃ l u, W l u ∧ pop Q (b+l) (b+u) % 2 = 0)

variable {a c b d r : Nat} {P : Board} {W : Nat → Nat → Prop}

theorem curtain
    (membership : ∀ i, P (b+i)) (inside : r≤a)
    (win : Windows a c P b W)
    (len : ∀ l u, W l u → d≤l ∧ u≤r ∧ (u-l)%2=1)
    (cover : ∀ i, d≤i → i<r → ∃ l u, W l u ∧ l≤i ∧ i<u) :
    Local a c off P b (hole d r) off := by
  have full : ∀ Q, Frozen a c P b (hole d r) Q →
      ∀ l u, W l u → ∀ z, b+l≤z → z<b+u → Q z := by
    intro Q h l u w z p q
    have cts := len l u w
    apply h.2
    · rw [show z=b+(z-b) by omega]; exact membership _
    · rintro ⟨j,hj,e⟩; unfold hole at hj; omega
  constructor
  · intro Q h
    refine ⟨?_,fun t => .inl t⟩
    rintro (t|e)
    · exact t
    obtain ⟨l,u,w,z⟩ := (win Q h.1).mp e
    have := len l u w
    rw [popfull (full Q h l u w)] at z
    unfold off
    omega
  · intro Q h i v m
    unfold hole at v
    right
    apply (win _ (h.1.cutAt (by omega : b≤b+i))).mpr
    obtain ⟨l,u,w,le,lt⟩ := cover i (by omega) (by omega)
    have := len l u w
    refine ⟨l,u,w,?_⟩
    have eq := popDrop (Q:=cut a c Q (b+i)) (by omega : b+l≤b+i) (by omega : b+i<b+u) m
      (by intro z k t; unfold cut D; exact and_congr_right (fun _ => by omega))
    rw [popfull (full Q h l u w)] at eq
    omega

end
end Interval

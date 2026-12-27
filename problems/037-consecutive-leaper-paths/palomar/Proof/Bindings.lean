module

public import Proof.Channels

@[expose] public section

namespace Thin.Fold

/-- A batch of independent links, each using its own auxiliary. -/
def bind {ι : Type} (A : ι → Prop) (X Y Z : ι → Dot) : Wire :=
  fun p q => ∃ i, A i ∧ (p=X i ∨ p=Y i) ∧ q=Z i

structure Batch {ι : Type} (r m a : Int) (A : ι → Prop) (X Y Z : ι → Dot) : Prop where
  unique : ∀ i j, A i → A j → Z i=Z j → i=j
  valid : ∀ i, A i →
    Gnd r m a (X i) ∧ Gnd r m a (Y i) ∧ X i≠Y i ∧
    Key r m (Z i) ∧ Leg r a (X i) (Z i) ∧ Leg r a (Y i) (Z i)

namespace Batch
variable {ι : Type} {r m a : Int} {A : ι → Prop} {X Y Z : ι → Dot} (G : Batch r m a A X Y Z)

theorem uses {q} : Use (bind A X Y Z) q ↔ ∃ i, A i ∧ q=Z i := by
  constructor
  · rintro ⟨_,i,h,_,e⟩
    exact ⟨i,h,e⟩
  rintro ⟨i,h,rfl⟩
  exact ⟨_,i,h,.inl rfl,rfl⟩

theorem agree {P : Dot → Prop} (h : Holds (bind A X Y Z) P) {i} (p : A i) :
    P (X i) ↔ P (Y i) := h ⟨i,p,.inl rfl,rfl⟩ ⟨i,p,.inr rfl,rfl⟩

include G

theorem span : Span r m a (bind A X Y Z) := by
  constructor
  · rintro p q ⟨i,h,b,rfl⟩
    obtain ⟨hx,hy,_,hz,ex,ey⟩ := G.valid i h
    rcases b with rfl|rfl
    · exact ⟨hx,hz,ex⟩
    exact ⟨hy,hz,ey⟩
  rintro p q ⟨i,h,_,rfl⟩
  apply Tally.double (G.valid i h).2.2.1
  intro x
  exact ⟨fun ⟨j,t,e,b⟩ => (G.unique i j h t b).symm ▸ e,fun u => ⟨i,h,u,rfl⟩⟩

theorem count {p : Dot} {k : Int} (h : Tally (fun i => A i ∧ (p=X i ∨ p=Y i)) k) :
    Tally (bind A X Y Z p) k := by
  apply h.map Z
  · exact fun i hi => ⟨i,hi.1,hi.2,rfl⟩
  · exact fun i j hi hj e => G.unique i j hi.1 hj.1 e
  rintro q ⟨i,hi,hq,rfl⟩
  exact ⟨i,⟨hi,hq⟩,rfl⟩

end Batch

theorem amountSingle {e : Int → Int} {i : Int} {A : Int → Prop} (lo : 0≤e i) (hi : e i≤1)
    (h : ∀ j, A j ↔ e i=1 ∧ j=i) : Tally A (e i) := by
  have t := Tally.flag (B:=e i=1) i h
  exact t.eqv (fun _ => Iff.rfl) (by unfold bit; split <;> omega)

end Thin.Fold

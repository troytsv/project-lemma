module

public import Proof.GemArc

@[expose] public section
namespace Thin.Gem
open ThinWrap

/-- Expand a directed central diagonal into a physical strand. The end
    of the diagonal is its only site without an outgoing corner. -/
theorem spine {r h : Int} {A : Mask} {s t : V} (f : Int → V)
    (pos : 0≤h) (fs : f 0=s) (ft : f h=t)
    (uniq : ∀ i j, f i=f j → i=j)
    (mem : ∀ p, A p ↔ ∃ i : Int, 0≤i ∧ i≤h ∧ f i=p)
    (has : ∀ i, 0≤i → i≤h → (source r (f i) ↔ i<h))
    (step : ∀ i, 0≤i → i<h → ahead r (f i)=f (i+1)) :
    Arc r A absent (.base s) (.base t) := by
  let z (i : Nat) := f (i/2 : Nat)
  let T : Trace Node := {
    n := 2*h.toNat+1
    f := fun i => if i%2=0 then .base (z i) else .via (z i)
    pos := by omega
    unique := by
      intro i j _ _ e
      split at e <;> split at e
      · have h := uniq _ _ (Node.base.inj e)
        omega
      · cases e
      · cases e
      have h := uniq _ _ (Node.via.inj e)
      omega
  }
  have even (i : Nat) : T.f (2*i)=.base (f i) := by
    simp only [T,z,ite_eq_left (show 2*i%2=0 by omega),show 2*i/2=i by omega]
  have odd (i : Nat) : T.f (2*i+1)=.via (f i) := by
    simp only [T,z,ite_eq_right (show ¬(2*i+1)%2=0 by omega),show (2*i+1)/2=i by omega]
  have onward (i : Nat) (hi : i+1<T.n) : link r (T.f i) (T.f (i+1)) := by
    change i+1<2*h.toNat+1 at hi
    by_cases j : i%2=0
    · obtain ⟨b,rfl⟩ : ∃ b, i=2*b := ⟨i/2,by omega⟩
      rw [even,odd]
      exact Or.inl rfl
    obtain ⟨b,rfl⟩ : ∃ b, i=2*b+1 := ⟨i/2,by omega⟩
    rw [odd,show 2*b+1+1=2*(b+1) by omega,even]
    exact Or.inr ((step b (by omega) (by omega)).symm)
  refine ⟨T,⟨congrArg Node.base fs,?_,?_,?_,?_,?_⟩⟩
  · change T.f (2*h.toNat+1-1)=_
    rw [Nat.add_sub_cancel,even,Int.toNat_of_nonneg pos,ft]
  · intro p
    rw [mem]
    constructor
    · rintro ⟨i,hi,e⟩
      change i<2*h.toNat+1 at hi
      simp only [T] at e
      split at e
      · exact ⟨(i/2:Nat),by omega,by omega,Node.base.inj e⟩
      cases e
    rintro ⟨i,lo,hi,rfl⟩
    exact ⟨2*i.toNat,show 2*i.toNat<2*h.toNat+1 by omega,by rw [even,Int.toNat_of_nonneg lo]⟩
  · intro p
    rw [mem]
    constructor
    · rintro ⟨i,hi,e⟩
      change i<2*h.toNat+1 at hi
      simp only [T] at e
      split at e
      · cases e
      have eq := Node.via.inj e
      subst p
      exact ⟨⟨(i/2:Nat),by omega,by omega,rfl⟩,(has (i/2:Nat) (by omega) (by omega)).2 (by omega)⟩
    rintro ⟨⟨i,lo,hi,rfl⟩,a⟩
    have b := (has i lo hi).1 a
    exact ⟨2*i.toNat+1,show 2*i.toNat+1<2*h.toNat+1 by omega,by rw [odd,Int.toNat_of_nonneg lo]⟩
  · intro a p
    refine ⟨?_,fun g => False.elim g⟩
    rintro ⟨i,hi,e⟩
    simp only [T] at e
    split at e <;> cases e
  rintro x y ⟨i,j,hi,hj,d,rfl,rfl⟩
  rcases d with d|d
  · subst j; exact onward i hj
  subst i; exact (onward j hi).symm

end Thin.Gem

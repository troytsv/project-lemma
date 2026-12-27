import Pass
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
theorem Pass.zeroPair (σ : Pass a c) (s : Deck a c r m P) (l : 0<centers a m r P) (u : i<a) (p : T a P i) (e : 0<i)
    (b : T a P 0) (g : ∀ j, first a r (duo a c P (a+i) (a+0)) j → j%2=1) :
    failed a c σ.J P (a+i) := by
  have f := s.pairB u s.posA p b (by omega)
  have w : endRow a (duo a c P (a+i) (a+0)) := (s.up (x:=a+i) (by omega)).no0
  exact reply ((topMove u s.posA).mpr ⟨b,by omega⟩) (σ.foot f w (room.after s.toParams l u p b (by omega)) (f.oddMin w g))

theorem Pass.oddReply (σ : Pass a c) (s : Deck a c r m P) (l : 0<centers a m r P) (u : i<a) (p : T a P i) (e : 0<i)
    (b : T a P 0) (_l : 0<j) (k : j<r) (g : j%2=1) (t : T a P j) (d : j≠i)
    (min : ∀ z, 0<z → z<j → ¬T a P z) :
    failed a c σ.J P (a+i) := by
  have := s.rd
  apply σ.zeroPair s l u p e b
  intro z w
  have := w.le ((Tpair u s.posA (by omega)).mpr ⟨t,d,by omega⟩)
  obtain ⟨v,_,h⟩ := (Tpair u s.posA (by omega)).mp w.2.1
  have : j≤z := Nat.le_of_not_gt fun q => min _ (by omega) q v
  omega
theorem Pass.intact (σ : Pass a c) (f : Params a c r m) (b : ∀ i, i<a → P i) : ¬σ.J P := by
  rcases σ.law f with e|⟨_,s⟩
  · rw [e]; exact id
  exact s.fresh (fun i _ k => b _ (by have := s.coord; omega))

theorem Pass.steps (σ : Pass a c) {F : Mark} (f : F P)
    (base : ∀ Q, F Q → ¬σ.J Q) (bound : ∀ Q, F Q → ∀ x, Q x → x<n)
    (give : ∀ Q, F Q → ∀ x, Q x → (∀ y, cut a c Q x y → F (duo a c Q x y) →
        Loss a c σ.J (duo a c Q x y)) → failed a c σ.J Q x) :
    Loss a c σ.J P := by
  induction d : count P n using Nat.strongRecOn generalizing P with
  | ind k ih =>
    apply recursion.mpr
    refine ⟨base _ f,?_⟩
    rintro ⟨x,p,w⟩
    refine give _ f x p ?_ w
    intro y _ g
    have h : count (duo a c P x y) n<count P n :=
      size_down (fun _ t => t.1.1) p (fun q => q.1.2 (.inl rfl)) _ (bound _ f _ p)
    exact ih _ (d ▸ h) g rfl

end
end Layers

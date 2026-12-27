import GXFix
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Wash.step (g : F a c r d m s) (b : Wash a c r d m i P)
    (v : span (2*m-2) (shelf r i) x ∨ span (2*a-m+i) (2*a+i) x) :
    Wash a c r d m i (cut a c P x) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have hi := b.limit
  unfold span at v
  refine ⟨b.free,b.front.cutAt (by omega),hi,?_,?_,fun z w=>b.cap z w.1⟩
  · intro j h; exact (before (by omega)).trans (b.head j h)
  intro z l h; exact ⟨b.full z l h,by unfold D; omega⟩

theorem washClear (g : F a c r d m s) (h : i<m-2) (v : i%2=0) :
    Clearing a c (wake a d m) (Wash a c r d m i)
      (span (2*m-2) (shelf r i)) (span (2*a-m+i) (2*a+i)) (2*a+i) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have w : r+1≤shelf r i ∧ shelf r i≤r+2 := by unfold shelf; split <;> omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro x u; unfold span at u; omega
  · intro x y b t; unfold span at b; unfold D at t; omega
  · intro x y b t; unfold span at b t; unfold D; omega
  · intro Q b; rw [b.live g]; omega
  · intro Q b _; exact b.freeMove g v
  · intro Q b x l _; exact b.step g l
  intro Q b y u p; unfold span at u
  refine ⟨2*m-2,⟨by omega,by omega⟩,
    b.front.2.2 _ p _ (.inr ⟨by omega,.inl b.free⟩) (by unfold D; omega),?_⟩
  intro z k; unfold span at k; unfold D; omega

theorem Wash.value (g : F a c r d m s) (b : Wash a c r d m i P) :
    Loss a c (wake a d m) P ↔ i%2=0 ∧ pop P (2*m-2) (shelf r i)%2=0 ∧
      pop P (2*a-m+i) (2*a+i)%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have hi := b.limit
  by_cases u : i%2=0
  · rw [and_iff_right u,(washClear g hi u).loss b
      ⟨2*a+i,fun z p=>by have := b.cap z p; omega⟩,
      tallySpan _ (by unfold shelf; split <;> omega),tallySpan _ (by omega)]
  refine iff_of_false (fun v=>?_) (fun v=>u v.1)
  exact (recursion.mp v).1 ((b.live g).mpr (by omega))
end
end EvenG

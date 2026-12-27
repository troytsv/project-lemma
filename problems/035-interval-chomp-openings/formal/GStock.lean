import GPhysical
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

/-- C-zero is free except at the lower endpoint. -/
structure Stock (a c d m : Nat) (P : Board) : Prop where
  front : Full a c d P
  full : ∀ j, j<a → T a P j
  stock : ∀ j, j<d → (1≤j ∨ d=2*m) → C a P j

def baseWin (a c d m : Nat) (P : Board) := ∃ x, x<a ∧ win a c d m P x

theorem flag (g : F a c r d m s) (f : Full a c d P) : ¬bell d m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  exact shut (i:=m-1) (by omega) (by omega) (headA g f (by omega))

theorem Stock.ready (g : F a c r d m s) (h : Stock a c d m P) : ReadyG a c r d m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  exact ⟨h.front,fun _ l=>h.full _ (by omega),fun _ _=>h.full _⟩

theorem Stock.check (g : F a c r d m s) (h : Stock a c d m P) (l : x<a) :
    win a c d m P x ↔ x=a-2 ∧ cs a P (r-2) (a-2)%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have count (j : Nat) (v : j≤a) : bs a P 0 j=j := by
    unfold bs; rw [popfull (fun _ _ l=>h.full _ (by omega))]; omega
  rw [chooseA g (h.ready g) l,choose,count _ (by omega),count x (by omega)]
  refine ⟨?_,fun e=>.inl ⟨e.1,by omega,e.2⟩⟩
  rintro (⟨k,_,u⟩|⟨_,b,t⟩|⟨q,z,k,t⟩)
  · exact ⟨k,u⟩
  · unfold cs at t
    rw [popfull (fun _ _ s=>h.stock _ (by omega) (.inr b))] at t; omega
  unfold cs at t
  rw [popfull (fun _ i j=>h.stock _ (by omega) (.inl (by omega)))] at t; omega

theorem Stock.tail (g : F a c r d m s) (k : Stock a c d m P)
    (l : r≤i) (h : i<a) : baseWin a c d m (cut a c P (a+i)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨0,by omega,(zero g (k.front.cutAt (by omega))).mpr ?_⟩
  have p := popDrop (P:=T a P) (Q:=T a (cut a c P (a+i))) l h (k.full i h)
    (fun z _ u=>topMove h u)
  rw [popfull (P:=T a P) (fun z _ u=>k.full z u)] at p; unfold bs; omega

theorem Stock.post (g : FieldG a c r d m s) (k : Stock a c d m P) (l : m≤i) (u : i<r) :
    Post a c (d+2) m i (cut a c P (a+i)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨k.front.cutAt (by omega),?_,?_⟩
  · intro j h; rw [topMove (by omega) h,and_iff_right (k.full j h)]
  intro z b p; have := p.2; unfold D at this; omega

end
end EvenG

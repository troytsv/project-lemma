import HFront
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

structure AllB (a c d s : Nat) (P : Board) : Prop where
  front : Ready a c d P
  full : ∀ j, j<a → T a P j
  strip : ∀ j, j<s → C a P j

theorem AllB.zero (g : FieldG a c r d m s) (k : AllB a c d s P) :
    Hwin a c P ↔ cs a P (r-2) (a-2)%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have seen : Seen a c r d m P :=
    ⟨k.front,fun j _ h=>k.full _ h,fun j h=>k.full _ (by omega),by
      intro i u o; unfold cs; rw [popfull (fun j _ h=> k.strip j (by omega))]; omega⟩
  have eq (x) (l : x≤a) : bs a P 0 x=x := by
    unfold bs; rw [popfull (fun j _ h=>k.full j (by omega))]; omega
  constructor
  · intro z
    apply Classical.byContradiction; intro n
    refine seen.noA g (.inr (by omega)) ?_ z
    intro x l h p; rw [eq x (by omega)] at p
    unfold cs; rw [popfull (fun j _ u=>k.strip j (by omega))]; omega
  intro z
  exact ⟨a-2,by omega,(seen.test g (by omega)).mpr (.inl
    ⟨rfl,by rw [eq _ (by omega)]; omega,z⟩)⟩

theorem AllB.initial (a c d s : Nat) : AllB a c d s (deck a d) :=
  ⟨EvenH.initial ..,fun _ _=>.inr (by omega),fun _ _=>.inr (by omega)⟩

theorem fixB (g : FieldG a c r d m s) (k : Ready a c d P)
    (top : ∀ j, r≤j → j<a → T a P j) (h : i<a) (w : i=0 ∨ r≤i) :
    Hwin a c (cut a c P (a+i)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have f := k.cutAt (Nat.le_add_right a i)
  rcases w with hx|l
  · subst i
    refine ⟨1,by omega,firstA g.toFrame f (fun v=>v.2 (.inl rfl)) ?_⟩
    intro j v u; exact (topMove (by omega) u).mpr ⟨top j (by omega) u,by omega⟩
  refine ⟨0,by omega,(EvenH.zero g.toFrame f).mpr ?_⟩
  have j := (hd g.toRange l h (top _ l h)).2
  unfold high at j; rw [popfull top] at j; unfold bs; omega

theorem Hwin.blocks (u : Hwin a c P) : ¬Loss a c (triple a) P := by
  obtain ⟨x,_,w⟩ := u
  exact fun v=>(recursion.mp v).2 ⟨x,w⟩

theorem atY (g : FieldG a c r d m s) (k : Ready a c d P)
    (zero : T a P 0) (top : ∀ j, r≤j → j<a → T a P j)
    (b : bs a P 0 (a-2)%2=0) (t : cs a P (r-2) (a-2)%2=0) :
    Hwin a c P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  exact ⟨a-2,by omega,(yMove g.toFrame (by omega) k zero
    (fun j l h => top j l (by omega))).mpr ⟨b,t⟩⟩

end
end EvenH

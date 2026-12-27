import HMove
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}

variable {m s q : Nat}

/-- The position after ignoring the lower rows. The middle interval consists
    of the two last C's and the free initial segment of D. -/
def line (a d m : Nat) : Board :=
  fun i => i<m ∨ 2*m≤i ∧ i<d+2 ∨ a-1≤i

abbrev Held (a c d m s : Nat) :=
  Frozen a c (deck a d) (2*a+s) (line a d m)

def heldX (a r : Nat) (P : Board) := ∀ j, r-2≤j → j<a-2 → C a P j
def heldW (a d m s : Nat) (P : Board) := ∀ j, d-2*m≤j → j<s-1 → E3 a P j

theorem Held.bottom (_g : FieldG a c r d m s) (f : Held a c d m s P) :
    AllB a c d s P :=
  ⟨⟨f.1.1,fun _ l=>f.1.2.1 _ (by omega),f.1.2.2⟩,
    fun _ h=>f.1.2.1 _ (by omega) (.inr (by omega)),
    fun _ h=>f.1.2.1 _ (by omega) (.inr (by omega))⟩

theorem Held.mid (g : FieldG a c r d m s) (f : Held a c d m s P) : heldX a r P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  intro j l h
  refine f.2 _ (.inr (by omega)) ?_
  rintro ⟨i,t,e⟩; unfold line at t; omega

theorem Held.earlyW (g : FieldG a c r d m s) (f : Held a c d m s P) :
    heldW a d m s P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  intro j l h
  refine f.2 _ (.inr (by omega)) ?_
  rintro ⟨i,t,e⟩; unfold line at t; omega

theorem Held.quiet (g : FieldG a c r d m s) (f : Held a c d m s P) : ¬Hwin a c P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  rw [(Held.bottom g f).zero g]
  unfold cs; rw [popfull (f.mid g)]; omega

theorem Held.midHit (g : FieldG a c r d m s) (f : Held a c d m s P)
    (l : r-2≤j) (h : j<a-2) :
    Hwin a c (cut a c P (2*a+j)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have w := f.bottom g
  have t : AllB a c d s (cut a c P (2*a+j)) :=
    ⟨w.front.cutAt (by omega),fun i h=>(skipC (by omega) h).mpr (w.full i h),
      fun i u=>(before (by omega)).mpr (w.strip i u)⟩
  rw [t.zero g]
  have e : cs a (cut a c P (2*a+j)) (r-2) (a-2)+1=cs a P (r-2) (a-2) := by
    apply popDrop l h (f.mid g _ l h)
    intro z _ v; exact and_congr_right fun _=>by unfold D; omega
  unfold cs at *; rw [popfull (P:=C a P) (f.mid g)] at e; omega

end
end EvenH

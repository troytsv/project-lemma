import BridgeBand
import Unilateral
import TopPop
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
variable {J : Mark}

def failed (a c : Nat) (J : Mark) (P : Board) (x : Nat) :=
  ¬Loss a c J (cut a c P x)

theorem reply {x y} (p : cut a c P x y) (w : Loss a c J (duo a c P x y)) :
    failed a c J P x := fun t => (recursion.mp t).2 ⟨y,p,w⟩

theorem Base.four (s : Base a c r m P) : four r P :=
  fun _ _ k => s.floor _ (by have := s.length; have := s.size; omega)
theorem Base.band (s : Base a c r m P) : band r m P :=
  fun _ _ k => s.floor _ (by have := s.length; have := s.size; omega)

theorem Veil.none (s : Veil a c r m J) (f : Base a c r m P) : failed a c J P 0 := by
  have := s.coord; have := s.length; have := s.eq; have := s.away
  have h : endRow a (cut a c P 0) := fun _ t => t.2 (.inr (.inr (by omega)))
  have u : SingleSide a c r m m (cut a c P 0) := by
    refine ⟨(f.stay 0).field h,by omega,?_⟩
    intro j k p; have := p.2; unfold D at *; omega
  have := bd (show 0<a by omega) (f.floor _ f.posA) c
  exact s.unmatched u (by have := f.down; have := s.a0; omega)

theorem Veil.near (s : Veil a c r m J) (f : Base a c r m P) (l : m≤x) (u : x≤r) :
    failed a c J P x := by
  have := s.coord; have := s.eq; have := s.away; have := s.length
  have z : cut a c P x 0 := ⟨f.floor _ f.posA,by unfold D; omega⟩
  have e : Layers.bottom a (duo a c P x 0) := by
    intro y p
    have := p.1.2; have := p.2; unfold D at *; omega
  have := bd (show x<a by omega) (f.floor _ (by omega)) c
  have := bd f.posA z c
  exact reply z ((s.bottom e).mpr ⟨by unfold duo; have := f.down; have := s.a0; omega,
    fun g => s.single f.band f.four x ((s.fixed (.inl (by omega))).mp g)⟩)

theorem Veil.early (s : Veil a c r m J) (f : Base a c r m P) (l : x≤r)
    (u : losesAfter a c P x) : failed a c J P x := by
  by_cases g : x=0
  · exact g.symm ▸ s.none f
  by_cases k : m≤x
  · exact s.near f k l
  exact fun w => u ((s.attack f (by omega) (by omega)).mp w)

theorem Veil.shortTest (s : Veil a c r m J) (f : Base a c r m P) (l : x≤r)
    (n : endRow a P) :
    Loss a c J (cut a c P x) ↔ pair a r P x ∧ ∃ b, first a r P b ∧ b%2=0 := by
  have := s.rd; have := s.even; have := s.a0
  have v : Loss a c off (cut a c P x) ↔ pair a r P x ∧ ∃ b, first a r P b ∧ b%2=0 := by
    rw [testA (f.field n) l (by omega) (f.floor _ (by omega)),f.down]
    constructor
    · rintro (w|⟨g,b,h,d⟩)
      · omega
      exact ⟨g,b,h,by omega⟩
    rintro ⟨g,b,h,d⟩
    exact .inr ⟨g,b,h,by omega⟩
  constructor
  · intro w
    exact v.mp (Classical.byContradiction fun h => s.early f l h w)
  intro w
  obtain ⟨p,t⟩ := pair.ext f.toParams l w.1
  exact (s.attack f p t).mpr (v.mpr w)

end
end Layers

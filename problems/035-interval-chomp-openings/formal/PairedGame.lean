import Balance
import Residues
namespace Twins
open JournalSix Fixed Interval
noncomputable section
variable {a c i k h q d n u t j v w : Nat} {P : Board}


variable {x y : Node} {g : Fork} {W : Layout} {b : Nat}

theorem Ready.valid (s : Ready i h q d b g W) {z} (p : game i h g W z) :
    Inside i h q d z := by
  rcases p with ⟨k,w,rfl⟩|w
  · exact s.ok.allow _ w
  exact (s.small _ w).1

theorem Ready.response (a : Loom i h q d b) (s : Ready i h q d b g W)
    (p : game i h g W x) :
    ∃ y g' W', game i h g W y ∧ ¬Below q d x y ∧ Ready i h q d b g' W' ∧
      (∀ z, game i h g' W' z ↔ game i h g W z ∧ ¬both q d x y z) := by
  rcases p with ⟨k,f,rfl⟩|w
  · obtain ⟨j,e,t,l⟩ := Fork.answer s.ok.ok s.equal f
    have v := Fork.rest f e
    refine ⟨place i h j,_,_,.inl ⟨j,v,rfl⟩,(s.ok.change f v).mp e,
      Ready.clean a s f e t l,?_⟩
    intro z
    rw [game,(s.ok.next f).innerCut e,s.ok.innerCut f]
    unfold drop game both
    grind
  have m := s.small x w
  have z := s.active x w
  refine ⟨mate x,_,_,.inr z,m.back.2,Ready.pad a s w,?_⟩
  intro v
  have intact (h : inner i h g v) : ¬both q d x (mate x) v := by
    rintro (d|d)
    · exact m.intact s.ok h d
    exact (s.small _ z).intact s.ok h d
  unfold game drop
  grind

/-- Equality on the positive moves of the original board. -/
def Copy (a k i : Nat) (F : Layout) (P : Board) :=
  ∀ z, 0<z ∧ P z ↔ ∃ x, F x ∧ num a k i x=z

theorem Shape.copy (s : Shape a c i k h q d) :
    Copy a k i (Inside i h q d) (remaining a c (S a c) (a+i)) := by
  intro z
  constructor
  · rintro ⟨l,u,p⟩
    exact s.find ⟨⟨l,u⟩,p⟩
  rintro ⟨x,h,rfl⟩
  have v := s.legal h
  exact ⟨v.1.1,v.1.2,v.2⟩

theorem Copy.cut (s : Shape a c i k h q d) {F G : Layout}
    (p : Copy a k i F P) (v : ∀ z, F z → Inside i h q d z)
    (u : F x) (e : ∀ z,G z ↔ F z ∧ ¬Below q d x z) :
    Copy a k i G (remaining a c P (num a k i x)) := by
  intro z
  constructor
  · rintro ⟨l,k,m⟩
    obtain ⟨y,w,rfl⟩ := (p z).mp ⟨l,k⟩
    exact ⟨y,(e _).mpr ⟨w,fun h => m ((s.hits (v _ u) (v _ w)).mpr h)⟩,rfl⟩
  rintro ⟨y,w,rfl⟩
  obtain ⟨g,n⟩ := (e y).mp w
  obtain ⟨l,h⟩ := (p _).mpr ⟨y,g,rfl⟩
  exact ⟨l,h,fun t => n ((s.hits (v _ u) (v _ g)).mp t)⟩

#print axioms Ready.response

end
end Twins

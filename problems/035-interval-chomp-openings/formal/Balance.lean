import Cloth
namespace Twins
open JournalSix Fixed Interval
noncomputable section
variable {a c i k h q d n u t j v w : Nat} {P : Board}


variable {x y : Key} {g : Fork} {b : Nat} {u v : Node}

theorem Cloth.cut (p : Cloth i h q d b u) (a0 : Loom i h q d b) (s : Placed i h q d b g)
    (e : g.fits x) (nt : ¬terminal q u) (k : Below q d (place i h x) (mate u)) :
    Below q d (place i h x) u := by
  have p1 := a0.like p
  have f := s.floor _ e
  have pf := p.1.2.1
  cases u with | mk a t j =>
    cases x <;> cases a <;>
      simp [Cloth,Inside,place,Below,mate,alt,terminal] at * <;> grind

theorem Loom.pivot (s : Loom i h q d b) (p : Cloth i h q d b u) (k : terminal q u)
    (j : Nat) : Below q d (place i h (.reply j)) u := by
  have := s.cover
  unfold Cloth terminal at p
  unfold terminal at k
  exact .inr (.inr ⟨rfl,k.1,k.2,by simp only [place]; grind⟩)

abbrev Layout := Node → Prop

structure Ready (i h q d b : Nat) (g : Fork) (W : Layout) : Prop where
  ok : Placed i h q d b g
  equal : g.n=g.value
  small : ∀ x, W x → Cloth i h q d b x
  active : ∀ x, W x → W (mate x)
  close : ∀ x, W x → terminal q x → ¬g.openTop

def game (i h : Nat) (g : Fork) (W : Layout) : Layout := fun x => inner i h g x ∨ W x
def drop (q d : Nat) (W : Layout) (x y : Node) : Layout :=
   fun u => W u ∧ ¬both q d x y u

variable {W : Layout}

theorem Ready.pad (a : Loom i h q d b) (s : Ready i h q d b g W)
    (p : W u) : Ready i h q d b g (drop q d W u (mate u)) where
  ok := s.ok
  equal := s.equal
  small x z := s.small x z.1
  active x z := by
    have e := s.small _ p;have f := s.small _ z.1
    refine ⟨s.active x z.1,fun t => z.2 ?_⟩
    have g := a.pair e (a.like f) t
    rwa [f.back.1] at g
  close x z := s.close _ z.1

theorem Ready.clean (a : Loom i h q d b) (s : Ready i h q d b g W) (k : g.fits x)
    (l : (g.move x).fits y) (e : ((g.move x).move y).n=((g.move x).move y).value)
    (t : ¬g.openTop → ∃ j, x=.reply j ∨ y=.reply j) :
    Ready i h q d b ((g.move x).move y) (drop q d W (place i h x) (place i h y)) := by
  have m := Fork.rest k l
  have clear (z : Node) (p : W z) (n : ¬both q d (place i h x) (place i h y) z) :
      ¬terminal q z := by
    intro f
    obtain ⟨j,rfl|rfl⟩ := t (s.close z p f)
    · exact n (.inl (a.pivot (s.small _ p) f j))
    exact n (.inr (a.pivot (s.small _ p) f j))
  refine ⟨(s.ok.next k).next l,e,fun z p => s.small z p.1,?_,
    fun z p f => False.elim (clear z p.1 p.2 f)⟩
  rintro z ⟨p,n⟩
  have nt := clear z p n
  have u := s.small z p
  exact ⟨s.active z p,fun b => n (b.imp (u.cut a s.ok k nt) (u.cut a s.ok m nt))⟩


end
end Twins

import ArchRelayExits
import ArchCrestLower
namespace Current.Wide.Arch.CoastPass
open Interval Watch
noncomputable section
variable {a c k n b x : Nat} {P : Pos}

theorem zero (s : Size a c k n) (e : n%2=0) (f : Room a c b P) (v : 3*a<b) :
    Answer a c P (3*a) (a+1) := by
  have :=s.sum; have :=s.offset; have :=s.odd; have :=s.big; have :=s.wide
  let Q := cut a c P (3*a)
  have d (y) (l : 2*a≤y) (u : y<3*a) : Q y :=
    ⟨f.haveAt _ l (by omega),by unfold D; omega⟩
  have z : ¬Q (3*a) := fun p=>p.2 (.inl rfl)
  refine ⟨f.haveAt _ (by omega) v,Relay.generator s (f.toReady.keep s (by omega))
    (d:=false) (e:=false) ?_ ?_ ?_ (by rw [bit0 z]; decide)⟩
  · intro y l _ _ m
    have w : y=2*a := Nat.le_antisymm (Nat.le_of_not_gt fun t=>
      m _ (Nat.le_refl _) t (d _ (by omega) (by omega))) l
    simp; omega
  · intro y _ h _ m
    have w : y+1=3*a := Nat.le_antisymm h (Nat.le_of_not_gt fun t=>
      m (y+1) (by omega) t (d _ (by omega) (by omega)))
    simp; omega
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · rw [popfull (fun i l u => d _ (by omega) u)]; omega
  · rw [popfull (fun i l u => d _ (by omega) (by omega))]; simp
  rw [pop0 (by intro i l u _;omega)]
  rfl

theorem initial (s : Size a c k n) (e : n%2=0) (f : Room a c b P)
    (v : 3*a+n≤b) (h : x≤3*a) : ¬goodAt a c off P x := by
  by_cases z : x=3*a
  · subst x;exact (zero s e f (by have :=s.big;omega)).reject
  exact CrestRead.lower s e f v (by omega)

#print axioms zero
#print axioms initial
end
end Current.Wide.Arch.CoastPass

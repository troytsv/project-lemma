import FullValue
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}

def cap (a : Nat) (P : Board) : Board := fun x => P x ∧ x<2*a
def top (a : Nat) (P : Board) (k : Nat) := P (2*a+k)
def num (a : Nat) (P : Board) := pop (top a P) 0 a
def endRow (a : Nat) (P : Board) := ∀ k, ¬top a P k
def intactTo (a : Nat) (P : Board) (j : Nat) := ∀ i, i<j → T a P i
def losesAfter (a c : Nat) (P : Board) (x : Nat) := ¬Loss a c off (cut a c P x)

structure Params (a c r m : Nat) : Prop extends Range a c r where
  even : r%2=0
  length : a=m+r
  away : 2*m≤r
  size : 4≤m
  em : m%2=0

structure Ceiling (a c r m : Nat) (P : Board) : Prop extends Params a c r m where
  bound : ∀ z, P z → z<2*a+r
  closed : ∀ y, P y → ∀ x, D a c x y → P x

structure Roof (a c r m : Nat) (P : Board) : Prop extends Ceiling a c r m P where
  limit : ∀ k, top a P k → k<m

theorem Params.rd (s : Params a c r m) : r<a := by
  have := s.length; have := s.size; omega
theorem Params.cm (s : Params a c r m) : c=m+1 := by
  have := s.length; have := s.eq; omega

theorem Ceiling.stay (s : Ceiling a c r m P) (x) : Ceiling a c r m (cut a c P x) :=
  ⟨s.toParams,fun _ p => s.bound _ p.1,fun y p i d => ⟨s.closed y p.1 i d,fun h => p.2 (D.trans h d)⟩⟩
theorem Roof.stay (s : Roof a c r m P) (x) : Roof a c r m (cut a c P x) :=
  ⟨s.toCeiling.stay x,fun _ p => s.limit _ p.1⟩
theorem Ceiling.field (s : Ceiling a c r m P) (n : endRow a P) : Field a c r P := by
  refine ⟨s.toRange,?_,?_⟩
  · intro z p; apply Nat.lt_of_not_ge; intro q
    exact n (z-2*a) (by unfold top; rwa [show 2*a+(z-2*a)=z by omega])
  · intro j d p x k t
    exact s.closed (a+j) p x ((s.compare (by omega) d).mpr ⟨k,t⟩)
theorem Ceiling.fieldCap (s : Ceiling a c r m P) : Field a c r (cap a P) := by
  refine ⟨s.toRange,fun _ p => p.2,?_⟩
  intro j d p x k t
  exact ⟨s.closed (a+j) p.1 x ((s.compare (by omega) d).mpr ⟨k,t⟩),by omega⟩

theorem noRoof (h : endRow a P) (x c) : endRow a (cut a c P x) :=
  fun i q => h i q.1

theorem capCut (g : endRow a (cut a c P x)) :
    cut a c P x=cut a c (cap a P) x := by
  funext y; apply propext
  refine ⟨fun h => ⟨⟨h.1,?_⟩,h.2⟩,fun t => ⟨t.1.1,t.2⟩⟩
  apply Nat.lt_of_not_ge; intro u
  exact g (y-2*a) (by unfold top; rwa [show 2*a+(y-2*a)=y by omega])
theorem stripLoss (w : Loss a c off (cap a P)) (p : P x) (u : x<2*a)
    (g : endRow a (cut a c P x)) : losesAfter a c P x := by
  unfold losesAfter; rw [capCut g]
  exact fun v => (recursion.mp w).2 ⟨x,⟨p,u⟩,v⟩

theorem sec (p : j<a) : T a (cap a P) j ↔ T a P j :=
  and_iff_left (by omega)
theorem botCap (a) (P : Board) : bot a (cap a P)=bot a P :=
  popEq fun _ _ h => and_iff_left (by omega)
theorem keepAB (a c x) (P : Board) :
    bot a (cut a c P (2*a+x))=bot a P ∧ ∀ j, j<a → (T a (cut a c P (2*a+x)) j ↔ T a P j) := by
  refine ⟨popEq ?_,?_⟩
  · intro i _ l; exact and_iff_left (by unfold D; omega)
  intro i l; exact and_iff_left (by unfold D; omega)

theorem cutFloor (s : Ceiling a c r m P) (h : x<a)
    (g : top a (cut a c P x) j) : j<x ∧ x≤j+m := by
  have := s.cm
  have d := g.2; unfold D at d; omega
theorem cutB (s : Ceiling a c r m P) (_h : x<a)
    (g : top a (cut a c P (a+x)) j) : j<x := by
  have := s.eq
  have u := s.bound (2*a+j) g.1
  have d := g.2; unfold D at d; omega
theorem cDown (s : Ceiling a c r m P) (h : top a P j) (l : x≤j) :
    T a P x ∧ P x := by
  have := s.bound (2*a+j) h
  have := s.eq
  exact ⟨s.closed (2*a+j) h (a+x) (by unfold D; omega),s.closed (2*a+j) h _ (by unfold D; omega)⟩

theorem numCut (s : Ceiling a c r m P) (h : top a P j) :
    num a (cut a c P (2*a+j))+1=num a P := by
  have := s.wide
  have := s.bound (2*a+j) h
  refine popDrop (by omega) (by omega) h ?_
  intro i _ d; exact and_congr_right fun _ => by unfold D; omega

theorem swap (a c x y) (P : Board) : duo a c P x y=duo a c P y x := by
  funext z; apply propext
  exact ⟨fun t => ⟨⟨t.1.1,t.2⟩,t.1.2⟩,fun t => ⟨⟨t.1.1,t.2⟩,t.1.2⟩⟩

theorem answer (p : cut a c P x y) (w : Loss a c off (duo a c P x y)) :
    losesAfter a c P x := fun h => (recursion.mp h).2 ⟨y,p,w⟩

theorem steps {F : Mark} (f : F P) (bound : ∀ Q, F Q → ∀ x, Q x → x<n)
    (give : ∀ Q, F Q → ∀ x, Q x → (∀ y, cut a c Q x y → F (duo a c Q x y) →
        Loss a c off (duo a c Q x y)) → losesAfter a c Q x) :
    Loss a c off P := by
  induction d : count P n using Nat.strongRecOn generalizing P with
  | ind k ih =>
    apply recursion.mpr
    refine ⟨fun h => h,?_⟩
    rintro ⟨x,p,w⟩
    refine give _ f x p ?_ w
    intro y _ g
    have h : count (duo a c P x y) n<count P n :=
      size_down (fun _ t => t.1.1) p (fun q => q.1.2 (.inl rfl)) _ (bound _ f _ p)
    exact ih _ (d ▸ h) g rfl
end
end Layers

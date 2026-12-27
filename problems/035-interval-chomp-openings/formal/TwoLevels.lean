import Separate
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

def T (a : Nat) (P : Board) (j : Nat) := P (a+j)
def bot (a : Nat) (P : Board) := pop P 0 a
def low (a r : Nat) (P : Board) := pop (T a P) 0 r
def high (a r : Nat) (P : Board) := pop (T a P) r a
def first (a r : Nat) (P : Board) (b : Nat) :=
  b<r ∧ T a P b ∧ ∀ j, j<b → ¬T a P j
def clear (a r : Nat) (P : Board) :=
  ∀ i, i<r → T a P i → ∀ j, r≤j → j<a → T a P j → i+r≤j

structure Range (a c r : Nat) : Prop where
  pos : 0<r
  wide : r≤a
  short : a≤2*r
  eq : r+c=a+1

structure Field (a c r : Nat) (P : Board) : Prop extends Range a c r where
  bound : ∀ x, P x → x<2*a
  force : ∀ j, j<a → T a P j → ∀ x, x≤j → j<x+r → P x

structure Split (a c r : Nat) (P : Board) : Prop extends Field a c r P where
  gap : clear a r P

def even (a r : Nat) (P : Board) :=
  bot a P%2=0 ∧ low a r P%2=0 ∧ high a r P%2=0
def odd (a r : Nat) (P : Board) :=
  low a r P%2=1 ∧ high a r P%2=1 ∧ ∃ b, first a r P b ∧ (bot a P+b+1+r)%2=0
def rule (a r : Nat) (P : Board) := even a r P ∨ odd a r P

theorem contains {l u : Nat} (i : l≤j) (k : j<u) (p : P j) : 0<pop P l u := by
  have m := monoPop (l:=l) P (show j+1≤u by omega)
  rw [pop,ite_eq_left i,bit1 p] at m; omega

theorem firstOf (h : low a r P≠0) : ∃ b, first a r P b := by
  obtain ⟨b,_,i,p,u⟩ := popMin h
  exact ⟨b,i,p,fun j => u j (by omega)⟩

theorem first.le (h : first a r P b) (q : T a P j) : b≤j :=
  Nat.le_of_not_gt fun e => h.2.2 _ e q

theorem Range.compare (f : Range a c r) (h : x<a) (k : j<a) :
    D a c x (a+j) ↔ x≤j ∧ j<x+r := by
  have := f.eq; unfold D; omega

theorem Field.stay (s : Field a c r P) (x) : Field a c r (cut a c P x) := by
  refine ⟨s.toRange,fun _ t => s.bound _ t.1,?_⟩
  intro j k t b l u
  exact ⟨s.force j k t.1 _ l u,fun d => t.2 (D.trans d
    ((s.compare (by omega) k).mpr ⟨l,u⟩))⟩

theorem Split.stay (s : Split a c r P) (x) : Split a c r (cut a c P x) :=
  ⟨s.toField.stay x,fun i l h j k v t => s.gap i l h.1 j k v t.1⟩

theorem hitLow (s : Range a c r) (h : x<a) (k : j<r) :
    T a (cut a c P x) j ↔ T a P j ∧ j<x := by
  have := s.wide
  unfold T cut
  rw [s.compare h (by omega)]; exact and_congr_right fun _ => by omega

theorem hitHigh (s : Range a c r) (h : x≤r) (q : x<a) (k : r≤j) (u : j<a) :
    T a (cut a c P x) j ↔ T a P j ∧ x+r≤j := by
  unfold T cut
  rw [s.compare q u]; exact and_congr_right fun _ => by omega

theorem topMove (h : x<a) (k : j<a) :
    T a (cut a c P (a+x)) j ↔ T a P j ∧ j≠x := by
  unfold T cut D; exact and_congr_right fun _ => by omega

theorem bd (h : x<a) (p : P x) (c) : bot a (cut a c P x)+1=bot a P := by
  apply popDrop (by omega) h p
  intro z _ u; exact and_congr_right fun _ => by unfold D; omega

theorem intact (x c) : bot a (cut a c P (a+x))=bot a P := by
  apply popEq
  intro z _ u; exact and_iff_left (by unfold D; omega)

theorem ld (s : Range a c r) (h : x<r) (p : T a P x) :
    low a r (cut a c P (a+x))+1=low a r P ∧ high a r (cut a c P (a+x))=high a r P := by
  have := s.wide
  have k : x<a := by omega
  refine ⟨popDrop (by omega) h p (by intro z _ u; exact topMove k (by omega)),popEq ?_⟩
  intro z l u; rw [topMove k u]; exact and_iff_left (by omega)

theorem hd (s : Range a c r) (l : r≤x) (h : x<a) (p : T a P x) :
    low a r (cut a c P (a+x))=low a r P ∧ high a r (cut a c P (a+x))+1=high a r P := by
  have := s.wide
  refine ⟨popEq ?_,popDrop l h p (by intro z _ u; exact topMove h u)⟩
  intro z _ u; rw [topMove h (by omega)]; exact and_iff_left (by omega)

theorem stable (s : Split a c r P) (h : x<a) :
    low a r (cut a c P x)=low a r P ∨ high a r (cut a c P x)=high a r P := by
  by_cases e : ∃ i, i<r ∧ T a P i ∧ x≤i
  · obtain ⟨i,u,t,k⟩ := e
    right; apply popEq
    intro j d b; rw [hitHigh s.toRange (by omega) h d b]
    exact ⟨fun q => q.1,fun q => ⟨q,by have := s.gap i u t j d b q; omega⟩⟩
  left; apply popEq
  intro i _ u; rw [hitLow s.toRange h u]
  exact ⟨fun q => q.1,fun q => ⟨q,Nat.lt_of_not_ge fun w => e ⟨i,u,q,w⟩⟩⟩

theorem separate (s : Split a c r P) (p : P x) (w : rule a r P) :
    ¬rule a r (cut a c P x) := by
  intro m
  by_cases h : x<a
  · have := bd h p c
    have := stable s h
    rcases w with e|o
    · unfold even at e; unfold rule even odd at m; omega
    rcases m with e|t
    · unfold odd at o; unfold even at e; omega
    obtain ⟨_,_,b,u,d⟩ := o
    obtain ⟨_,_,j,v,f⟩ := t
    have y := (hitLow s.toRange h v.1).mp v.2.1
    have := u.le y.1
    have := v.le ((hitLow s.toRange h u.1).mpr ⟨u.2.1,by omega⟩)
    omega
  · obtain ⟨j,rfl⟩ : ∃ j, x=a+j := ⟨x-a,by omega⟩
    have := s.bound _ p
    unfold rule even odd at w m
    by_cases k : j<r
    · have := ld s.toRange k (show T a P j from p); omega
    have := hd s.toRange (by omega) (by omega) (show T a P j from p); omega

end
end Layers

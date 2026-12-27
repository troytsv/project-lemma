import FixedReturn
import Silence

namespace Interval
open JournalSix
variable {a c b : Nat} {P Q : Board}

/-- A tail need not be silent on arbitrary extensions. It suffices to test
    the ones made of complete pairs, including for irregular finite boards. -/
def pairsAbove (b : Nat) (Q : Board) : Prop :=
  ∀ i, Q (b+i) → Q (b+Fixed.swap i)

def partialCut (a c b : Nat) (P : Board) : Prop :=
  ∀ Q, Front a c P b Q → pairsAbove b Q → ∀ x, x<b → ¬ goodAt a c off Q x

def soundReplies (a c : Nat) (I : Board → Prop) : Prop :=
  ∀ Q, I Q → ∀ x, Q x → ¬ goodAt a c off Q x ∨
    ∃ y, cut a c Q x y ∧ I (duo a c Q x y)

theorem soundReplies.loses {I : Board → Prop} (s : soundReplies a c I)
    (p : I P) : Loss a c off P := by
  have finite : ∀ R, I R → bounded R → Loss a c off R := by
    rintro R h ⟨n,top⟩
    induction sz : count R n using Nat.strongRecOn generalizing R with
    | ind z ih =>
      refine recursion.mpr ⟨fun t => t,?_⟩
      rintro ⟨x,u,w⟩
      rcases s R h x u with t | ⟨y,f,j⟩
      · exact t ⟨u,w⟩
      have sub : ∀ i, duo a c R x y i → R i := fun _ v => v.1.1
      have dec := size_down sub u (fun v => v.1.2 (.inl rfl)) n (top x u)
      exact (recursion.mp w).2 ⟨y,f,ih _ (sz ▸ dec) _ j (fun i v => top i (sub _ v)) rfl⟩
  refine recursion.mpr ⟨fun t => t,?_⟩
  rintro ⟨x,u,w⟩
  rcases s P p x u with t | ⟨y,f,j⟩
  · exact t ⟨u,w⟩
  exact (recursion.mp w).2 ⟨y,f,finite _ j (cutBound ..)⟩

theorem stable (r : Region a c) (ev : a%2=0) (g : c=1 ∨ c%2=0)
    (h : pairsAbove b Q) (i : Nat) (u : Q (b+i)) :
    cut a c Q (b+i) (b+Fixed.swap i) ∧
    pairsAbove b (duo a c Q (b+i) (b+Fixed.swap i)) := by
  let R : Board := slide b allPts Q
  have f := Fixed.paired r.1 r.2.1 ev g
  have l : Fixed.Fixed a c R Fixed.swap := f.restrict (fun _ _ => trivial)
    (fun j t => ⟨trivial,h j t.2⟩)
  have t : R i := ⟨trivial,u⟩
  constructor
  · have v : remaining a c R i (Fixed.swap i) := ⟨l.mate i t,l.legal i t⟩
    rw [del r] at v
    unfold R at v
    rw [← shifted] at v
    exact v.2
  · have j := l.after t
    rw [del r,del r] at j
    unfold R at j
    rw [← shifted,← shifted] at j
    intro y w
    exact (j.mate _ ⟨trivial,w⟩).2

theorem partialCut.loses (r : Region a c) (ev : a%2=0) (g : c=1 ∨ c%2=0)
    (s : partialCut a c b P) (h : Front a c P b Q) (p : pairsAbove b Q) :
    Loss a c off Q := by
  refine soundReplies.loses (I:=fun V => Front a c P b V ∧ pairsAbove b V) ?_ ⟨h,p⟩
  rintro V ⟨u,v⟩ x f
  by_cases lo : x<b
  · exact .inl (s _ u v x lo)
  have eq : x=b+(x-b) := by omega
  rw [eq] at f ⊢
  obtain ⟨e,w⟩ := stable r ev g v (x-b) f
  exact .inr ⟨_,e,(u.cutAt (by omega)).cutAt (by omega),w⟩

theorem tailOff (r : Region a c) (ev : a%2=0) (g : c=1 ∨ c%2=0)
    (size : 2*a≤b) (s : partialCut a c b (Physical.Board a c)) :
    Wins a c .B (S a c) := by
  rw [represent r .empty]
  rw [show Physical.positive (S a c)=Physical.Board a c by
    funext x; apply propext
    exact and_congr_right (fun _ => Physical.monoid r.2.1)]
  exact s.loses r ev g (whole ..) (fun _ _ => fullAfter r size _)

#print axioms soundReplies.loses
#print axioms stable
#print axioms partialCut.loses
#print axioms tailOff
end Interval

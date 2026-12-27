import Tiny123Upper
import Tiny123Fork
namespace Interval.Tiny
noncomputable section
variable {a b x y u v r m : Nat} {P Q : Board}
set_option maxHeartbeats 1200000

variable {F : Prop}
def Tips (a r b : Nat) (F : Prop) (P : Board) := ∀ z, P z ↔ z<r ∨
    (a≤z ∧ z<2*a-1 ∧ z≠b) ∨ (F ∧ (z=2*a ∨ z=a+b-1))

theorem tipsEven (h : 10≤a) (l : a+2≤b) (u : b≤2*a-2)
    (g : Tips a r b F P) (t : r≤a) : pop P a (2*a)%2=a%2 := by
  have d:=popDrop (l:=a) (r:=2*a) (x:=b) (by omega) (by omega) (P:=fun _=>True)
    (Q:=fun z=>z≠b) trivial (by intro i j k;rw [true_and])
  rw [popfull (P:=fun _=>True) (by intros;trivial)] at d
  have f:=popDrop (l:=a) (r:=2*a) (x:=2*a-1) (by omega) (by omega) (P:=fun z=>z≠b)
    (Q:=P) (by omega) (by intro i j k;rw [g];omega)
  omega

theorem tipsLower (s : Size a r) (l : a+2≤b)
    (g : Tips a r b F P) (p : P x) (d : x<a) : Return a P x := by
  have :=s.low;have :=s.row
  have row (t) (e : t<a) : P t ↔ t<r := by rw [g];omega
  have t:=(row _ d).mp p
  by_cases f : x=a-1
  · refine ⟨2,⟨(row _ (by omega)).mpr (by omega),by unfold D;omega⟩,
      closedFork s.low s.parity ?_⟩
    intro z;unfold duo cut D;rw [g];omega
  by_cases f : x=0
  · apply drop s row t (by omega : 1<r) (by omega)
    intro z q v; rw [g] at q; unfold Gone D;omega
  apply drop s row t (by omega : 0<r) (by omega)
  intro z q v; rw [g] at q; unfold Gone D;omega

theorem tipsMid (s : Size a r) (l : a+2≤b) (u : b≤2*a-2)
    (g : Tips a r b F P) (p : P x) (d : a≤x) (e : x<2*a) : Return a P x := by
  have :=s.low;have :=s.row
  obtain ⟨y,m⟩ : ∃ y, x=a ∧ y=a+1 ∨ x≠a ∧ y=a := by
    by_cases z : x=a
    · exact ⟨a+1,by omega⟩
    exact ⟨a,by omega⟩
  have q : P y := (g _).mpr (by omega)
  refine ⟨y,⟨q,by unfold D;omega⟩,upper s ?_ ?_ ?_⟩
  · intro z d;unfold duo cut D;rw [g];omega
  · intro z d w;unfold duo cut D at w;rw [g] at w;omega
  have v:=tipsEven s.low l u g (by omega)
  have :=s.parity
  have :=removeTwo p q (by omega) d e (by omega) (by omega) (by omega : 2*a≤a+a)
  omega

theorem tips (s : Size a r) (l : a+2≤b) (u : b≤2*a-2)
    (g : Tips a r b F P) : Calm a P := by
  have :=s.low;have :=s.row
  suffices step : ∀ {F P}, Tips a r b F P → (∀ x,P x → 2*a≤x → Return a P x) → Calm a P by
    apply step g
    intro x p d
    rw [g] at p
    obtain ⟨y,c⟩ : ∃ y, x=2*a ∧ y=a+b-1 ∨ y=2*a ∧ x=a+b-1 := by
      by_cases h : x=2*a
      · exact ⟨a+b-1,by omega⟩
      exact ⟨2*a,by omega⟩
    have yes : F := by
      rcases p with h|h|h
      · omega
      · omega
      exact h.1
    refine ⟨y,⟨(g _).mpr (.inr (.inr ⟨yes,by omega⟩)),by unfold D;omega⟩,
      step (F:=False) ?_ ?_⟩
    · intro z;unfold duo cut D;rw [g];simp only [yes,true_and,false_and,or_false];omega
    intro z v h;unfold duo cut D at v;rw [g] at v;omega
  intro F P w k
  apply defend (fun _=>⟨0,by omega,(w _).mpr (.inl (by omega))⟩)
  intro x p
  by_cases d : x<a
  · exact tipsLower s l w p d
  by_cases e : x<2*a
  · exact tipsMid s l u w p (by omega) e
  exact k _ p (by omega)

#print axioms tips
end
end Interval.Tiny


import CrestPassAEven
namespace Current.Wide.Arch.CrestPass
open Interval Watch Profile CrestRead
noncomputable section
variable {a c k n r m i j x y s b : Nat} {P : Pos}
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

namespace Incline

def Zone (n t : Nat) := t<n-1 ∨ n+2≤t

structure Fan (a c k n i : Nat) (P : Pos) : Prop where
  f : Room a c (3*a) P
  atI : (3≤i ∧ i<n-1 ∧ i%2=1) ∨ (n+2≤i ∧ i≤k+n)
  q : ∀ t, Zone n t → t<k+n → (P (3*a+t) ↔ t≠i)
  top : P (3*a+(k+n)) ↔ i=k+n
  link : P (3*a+n) ↔ P (3*a+(n-1))
  miss : ¬P (3*a+(n+1))
  bound : ∀ t, P (4*a+t) → 1≤t ∧ t≤n
  paired : ∀ t, t%2=1 → (P (4*a+t) ↔ P (4*a+(t+1)))

theorem double {l r : Nat} (u : l≤i) (v : i<r) (l' : l≤x) (w : x<r) (ne : i≠x)
    (h : ∀ z, l≤z → z<r → (P z ↔ z=i ∨ z=x)) : pop P l r=2 := by
  have p := popDrop (P:=P) (Q:=fun z=>z=i) l' w ((h _ l' w).mpr (.inr rfl))
    (by intro z e g; rw [h z e g]; omega)
  rw [popSingle (P:=fun z=>z=i) u v rfl (fun _ _ _ a=>a)] at p
  exact p.symm

theorem doubleZone (u : 2≤i) (v : i<k+n) (l : 2≤x) (w : x<k+n) (ne : i≠x)
    (a' : Zone n i) (b' : Zone n x) (wide : n<k)
    (h : ∀ z, 2≤z → Zone n z → z<k+n → (hole a P z ↔ z=i ∨ z=x)) :
    total a k n P=2 := by
  have low (z) (l : 2≤z) (b : z<n-1) := h z l (.inl b) (by omega)
  have high (z) (l : n+2≤z) (b : z<k+n) := h z (by omega) (.inr l) b
  unfold total
  rcases a' with p|p <;> rcases b' with q|q
  · rw [double u p l q ne low,pop0 (by intro z r s;rw [high z r s];omega)]
  · rw [popSingle u p ((low _ u p).mpr (.inl rfl)) (by intro z r s;rw [low z r s];omega),
        popSingle q w ((high _ q w).mpr (.inr rfl)) (by intro z r s;rw [high z r s];omega)]
  · rw [popSingle l q ((low _ l q).mpr (.inr rfl)) (by intro z r s;rw [low z r s];omega),
        popSingle p v ((high _ p v).mpr (.inl rfl)) (by intro z r s;rw [high z r s];omega)]
  rw [double p v q w ne high,pop0 (by intro z r s;rw [low z r s];omega)]

def Safe (k n i x : Nat) :=
  (i=k+n ∧ (x=k+n ∨ 2≤x ∧ x<n-1 ∧ x%2=0)) ∨
  (i<k+n ∧ 2≤x ∧ x<k+n ∧ Zone n x)

theorem instant (sz : Size a c k n) (e : n%2=0) (w : n+5≤k)
    (h : Fan a c k n i P) (g : Safe k n i x)
    (p : P (3*a+x)) : Answer a c P (3*a+x) (3*a+1) := by
  have :=sz.sum;have :=sz.offset;have :=sz.big;have :=h.atI
  unfold Safe Zone at g
  have q (t) (l : Zone n t) (u : t<k+n) := h.q t l u
  let R:=duo a c P (3*a+x) (3*a+1)
  have row (t) (l : t≤k+n) : R (3*a+t) ↔ P (3*a+t) ∧ t≠x ∧ t≠1 := by
    constructor
    · intro v
      exact ⟨v.1.1,fun e=>v.1.2 (.inl (by omega)),fun e=>v.2 (.inl (by omega))⟩
    rintro ⟨v,r,s⟩
    exact ⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩
  refine ⟨p,⟨(q 1 (.inl (by omega)) (by omega)).mpr (by omega),by unfold D;omega⟩,?_⟩
  have f : Room a c (3*a) R := kept sz h.f (by omega) (by omega)
  have cap (y) (v : R y) : y<4*a := by
    apply Nat.lt_of_not_ge
    intro t
    obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le t
    have :=h.bound _ v.1.1
    exact v.2 (by unfold D;omega)
  have q0 : R (3*a) := (row 0 (by omega)).mpr
    ⟨(q 0 (.inl (by omega)) (by omega)).mpr (by omega),by omega,by omega⟩
  have q1 : ¬R (3*a+1) := fun v=>v.2 (.inl rfl)
  have miss : hole a R (n+1) := fun v=>h.miss v.1.1
  have link : R (3*a+n) ↔ R (3*a+(n-1)) := by
    rw [row _ (by omega),row _ (by omega),h.link]; exact and_congr_right fun _=>by omega
  have cover (t) (l : 2≤t) (z : Zone n t) (u : t<k+n) :
      hole a R t ↔ t=i ∨ t=x := by
    rw [hole,row t (by omega),q t z u];omega
  rcases g with ⟨r,dx|⟨l,b,ev⟩⟩|⟨u,l,b,dx⟩
  · refine together sz e w f q0 q1 cap miss link (fun v=>v.1.2 (.inl (by omega))) (.inl ?_)
    rw [total,pop0 (by intro t a b;rw [cover t a (.inl b) (by omega)];omega),
      pop0 (by intro t a b;rw [cover t (by omega) (.inr a) b];omega)]
  · simp only [R] at row
    refine even sz e w f q0 cap miss link l b ev ?_ ?_
    · intro t a g
      rw [row _ (by omega),q t (.inl g) (by omega)];omega
    intro t a g
    rw [row t g]
    by_cases z : t=k+n
    · rw [z,h.top];omega
    rw [q _ (.inr a) (by omega)];omega
  refine together sz e w f q0 q1 cap miss link (fun v=>by have :=h.top.mp v.1.1;omega) (.inr ?_)
  exact doubleZone (by omega) u l b (Ne.symm ((q _ dx b).mp p)) (by unfold Zone;omega)
    dx (by omega) cover

#print axioms instant
end Incline
end
end Current.Wide.Arch.CrestPass

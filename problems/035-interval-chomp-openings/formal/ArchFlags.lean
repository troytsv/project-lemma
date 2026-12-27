import ArchSwitch
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
def Flags (a k n b : Nat) (P : Pos) (s : State) : Prop :=
  ∀ d q, flag s d q=true ↔ ∃ i, Possible a k n P b i d q

theorem atHead (h : 0<b) {d q : Bool} :
    Possible a k n P b b d q ↔
      d=false ∧ q=false ∧ b<n ∧ pop P (2*a+k+(b+1)) (3*a)%2=1 := by
  have e (x) : pop P x x=0:=pop0 (by intro z u v;omega)
  unfold Possible
  rw [Nat.max_eq_right h,e,e]
  cases d <;>cases q <;>simp

def join (a k b : Nat) (P : Pos) (s : State) : State :=
  (move s (ink P (2*a+b)) (ink P (3*a+b)) (odd b)).readN (ink P (2*a+k+b)) (odd b)

theorem Flags.lower {s : State} (f : Flags a k n (b+1) P s) (v : 0<b) (u : b≤n)
    (o : s.odd.toNat=pop P (2*a+k+(b+1)) (3*a)%2)
    (e : 2*a+k+(n+1)=3*a) : Flags a k n b P (join a k b P s) := by
  have z : s.odd=true ↔ b<n ∧ pop P (2*a+k+(b+1)) (3*a)%2=1 := by
    have q : s.odd=true ↔ pop P (2*a+k+(b+1)) (3*a)%2=1 := by rw [← o];cases s.odd <;>decide
    rw [q];apply (and_iff_right_of_imp _).symm
    intro p;obtain ⟨_,_,_,_⟩:=popPoint (P:=P) (l:=2*a+k+(b+1)) (r:=3*a) (by omega)
    omega
  intro d q
  rw [join,pass,f,z,←atHead v]
  constructor
  · rintro (⟨i,p⟩|p)
    · have g:=p.1
      refine ⟨i,(shiftPos (by omega : b<i) d q).mpr ?_⟩
      rw [decide_eq_true v,Bool.true_and];exact p
    exact ⟨b,p⟩
  rintro ⟨i,p⟩
  by_cases w : b=i
  · subst i;exact .inr p
  have g:=p.1
  have k:=(shiftPos (by omega : b<i) d q).mp p
  rw [decide_eq_true v,Bool.true_and] at k
  exact .inl ⟨i,k⟩

theorem Flags.zero {s : State} (f : Flags a k n 1 P s) :
    Flags a k n 0 P (s.readD (ink P (2*a)) false) := by
  intro d q
  have e : s.readD (ink P (2*a)) false=move s (ink P (2*a)) false false:=rfl
  rw [e,moved,f]
  apply exists_congr
  intro i
  by_cases v : 0<i
  · rw [shiftPos v]; simp
  constructor <;>intro t <;>have := t.1 <;>omega
#print axioms Flags.lower
end
end Current.Wide.Arch


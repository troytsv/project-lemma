import ArchSpanNotchDone
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

/-- The second line split just before Y_n. -/
def endY (a k : Nat) := lo a k+2*a-1
def high (a k : Nat) (P : Pos) := pop P (hi a+a) (endY a k)
def short (a k : Nat) (P : Pos) := ∀ y, P y → y≤lo a k+a+k
def helper (a : Nat) (P : Pos) := ∃ y, hi a<y ∧ y≤hi a+2 ∧ P y
def aligned (a k : Nat) (P : Pos) := ∀ i, First a k P i → i%2=0

structure Plain (a c k : Nat) (P : Pos) : Prop extends Room a c (lo a k) P where
  full : ∀ i, lo a k≤i → i≤hi a → P i
  odd : mid a k P%2=1
  bound : ∀ i, P i → i<endY a k
  exit : short a k P ∨ helper a P ∧ aligned a k P
  sign : w a k P%2=1 → aligned a k P

structure Opened (a c k : Nat) (P : Pos) : Prop extends Plain a c k P where
  matchY : w a k P%2=high a k P%2
  boundY : w a k P%2=1 → short a k P

theorem Plain.even (s : Data a c k n) (h : Plain a c k P) :
    v a k P%2=0 ∧ left a k P%2=1 ∧ P (hi a) := by
  have :=s.ranges
  have b:=h.full _ (by omega) (Nat.le_refl _)
  unfold left v;rw [bit1 b,popfull (fun j l r=>h.full _ l (by omega))]
  exact ⟨by omega,by omega,b⟩

theorem Plain.quiet (s : Data a c k n) (h : Plain a c k P) : ¬key a k P := by
  obtain ⟨e,_,b⟩:=h.even s
  rintro ⟨_,(⟨u,_⟩|⟨_,w,j,d,g⟩)⟩
  · exact u b
  have :=h.sign w j d;omega

theorem Plain.top (s : Data a c k n) (h : Plain a c k P) :
    Bare a c k (cut a c P (hi a)) := by
  have :=s.ranges
  refine ⟨floorStep s h.toRoom (by omega),?_⟩
  intro j p;have :=h.bound j p.1;unfold endY at this
  have :=p.2;unfold D at this;omega

theorem Plain.cover (s : Data a c k n) (h : Plain a c k P) (l : lo a k≤x) (d : x≤hi a) :
    ∃ y, hi a<y ∧ y<lo a k+a ∧ cut a c P x y ∧ Bare a c k (duo a c P x y) := by
  have :=s.ranges
  obtain ⟨y,r,t,f,j⟩:∃ y,hi a<y ∧ y<lo a k+a ∧ P y ∧ (short a k P ∨ y≤hi a+2):=by
    rcases h.exit with q|⟨⟨y,r,t,f⟩,_⟩
    · have u:=h.odd;unfold mid at u
      obtain ⟨y,r,t,f⟩:=popPoint (P:=P) (l:=hi a+1) (r:=lo a k+a) (by omega)
      exact ⟨y,r,t,f,.inl q⟩
    exact ⟨y,r,by omega,f,.inr t⟩
  refine ⟨_,r,t,⟨f,by unfold D;omega⟩,shared2 s h.toRoom l (by omega),?_⟩
  intro i p
  have o:=h.bound _ p.1.1
  unfold endY at o
  have e:=p.1.2;have g:=p.2;unfold D at e g
  rcases j with j|j
  · have :=j _ p.1.1;omega
  omega

theorem Plain.gone (s : Data a c k n) (h : Plain a c k P) (l : lo a k≤x) (d : x≤hi a)
    (p : P x) (w₁ : w a k (cut a c P x)%2=0) : ¬goodAt a c off P x := by
  obtain ⟨y,r,t,q,b⟩:=h.cover s l d
  obtain ⟨_,_,u₁,u₂,u₃⟩:=pass s r t q
  obtain ⟨g,e⟩:=lowerStroke s l d p
  have :=(h.even s).2.1;have :=h.odd
  rw [show cut a c (cut a c P x) y=duo a c P x y from rfl] at u₁ u₂ u₃
  exact retaliate q ((law s b).mpr (.inl ⟨by omega,by omega,by omega⟩))
#print axioms Plain.gone
end Span
end
end Current.Wide.Arch


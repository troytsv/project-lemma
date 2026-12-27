/- Literal definitions for independent checks. No construction is imported. -/
module

public import BoardSpec
public import Expected

@[expose] public section
namespace ExternalSpec

open scoped Topology

def largest (P : ℕ → Prop) (k : ℕ) := P k ∧ ∀ m, P m → m≤k

def tableAt (r h w p c : ℕ) :=
  largest (trail r h w) p ∧ largest (circuit r h w) c

def special (r : ℕ) := r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=8 ∨ r=10
instance (r : ℕ) : Decidable (special r) := by unfold special;infer_instance

def cutoff (r : ℕ) := if special r then 3*r+3 else 3*r+4

def nonsquarePath (r n : ℕ) :=
  if cutoff r ≤ n then 2*(r+1)*n else 2*(r+1)*n-1

def toneOf {r n : ℕ} (z : Cell r n) := (z.1.val+z.2.val)%2

def shadeStart (r n a m : ℕ) :=
  ∃ f : Fin m → Cell r n, IsPath f ∧ ∃ i, i.val=0 ∧ toneOf (f i)=a

def expanded : Prop :=
  ∀ {r n m : ℕ} {f : Fin m → Cell r n}, 3≤r → 3*r+1≤n → IsPath f → closing f →
    m+2=2*(r+1)*n → ∀ x : Cell r n, (∀ i, f i≠x) →
    ∃ g : Fin (m+1) → Cell r n, IsPath g ∧ g 0=x ∧
      ∀ v, (∃ j, g j=v) ↔ v=x ∨ ∃ i, f i=v

def outer : Prop :=
  ∀ {r n m : ℕ} {f : Fin m → Cell r n}, 3≤r → n=3*r+3 → r%2=0 →
    IsPath f → m=2*(r+1)*n → ∀ k : Fin m, within f k →
    ∃ i, (i=k ∨ i=next k) ∧ (f i).2.val%2=1 ∧
      ((f i).2.val≤r ∨ 2*r+2≤(f i).2.val)

abbrev board (r : ℕ) := Cell r (3*r+1)
def strip (r x : ℕ) := r≤x ∧ x≤2*r
def cover {r : ℕ} (z : board r) := strip r z.1.val ∨ strip r z.2.val

def tips : Prop :=
  ∀ {r m : ℕ} {f : Fin m → board r}, 3≤r → IsPath f → m=Expected.pathAnswer r (3*r+1) →
    ∀ i : Fin m, i.val=0 ∨ i.val+1=m →
      ¬strip r (f i).1.val ∧ ¬strip r (f i).2.val ∧ (r%2=0 → toneOf (f i)=1)

def squareChoice (r : ℕ) (c : Bool) (m : ℕ) :=
  ∃ U : Finset (Finset (board r)), U.card=2^(r*r) ∧
    ∀ S∈U, ∃ f : Fin m → board r, IsPath f ∧ (c=true → closing f) ∧
      (c=false → ∀ i : Fin m,
        (i.val=0 → xyz (f i)=(3*r,if r%2=0 then 2*r+1 else r-1)) ∧
        (i.val+1=m → xyz (f i)=(2*r+1,3*r))) ∧ Finset.univ.image f=S

def bothFamilies : Prop :=
  ∀ {r : ℕ}, 3≤r →
    squareChoice r false (Expected.pathAnswer r (3*r+1)) ∧
    squareChoice r true (Expected.cycleAnswer r (3*r+1))

def simultaneous : Prop :=
  ∀ {u w f : ℕ → ℕ}, Filter.Tendsto u Filter.atTop Filter.atTop →
    (∀ᶠ i in Filter.atTop, 3*u i+1≤w i) →
    (∀ i, f i=maxAt hasPath (u i) (w i) ∨ f i=maxAt hasCycle (u i) (w i)) →
    Filter.Tendsto (fun i => (f i : ℝ)/↑((3*u i+1)*w i)) Filter.atTop (𝓝 (2/3))

end ExternalSpec

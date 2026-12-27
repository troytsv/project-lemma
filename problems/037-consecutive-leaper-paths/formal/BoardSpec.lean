module

public import ExternalSpec

@[expose] public section

/- This file imports only the separate finite-board specification.
   It does not refer to theorem types, implementation modules or traces. -/
namespace ExternalSpec

abbrev Square := ℕ × ℕ
def xyz {r n : ℕ} (v : Cell r n) : Square := (v.1.val,v.2.val)
def marked (r : ℕ) (v : Square) := r ≤ v.1 ∧ v.1 ≤ 2*r
def col (r : ℕ) (v : Square) := (v.1 + v.2 + r) % 2
def group (r : ℕ) (v : Square) :=
  if r≤v.1 ∧ v.1≤2*r then col r v else (v.1+v.2+r+1)%2
def next {m : ℕ} (i : Fin m) : Fin m :=
  ⟨if i.val+1<m then i.val+1 else 0,by split <;> omega⟩
def within {r m n : ℕ} (f : Fin m → Cell r n) (i : Fin m) :=
  marked r (xyz (f i)) ∧ marked r (xyz (f (next i)))
def piece (r n a : ℕ) := 2*(((r+1)*n+(1-a))/2)

def pathShape : Prop :=
  ∀ {r n m : ℕ} {f : Fin m → Cell r n}, 3≤r → 0<n → IsPath f → m=2*(r+1)*n →
    (∀ z, marked r (xyz z) → ∃ i, f i=z) ∧
    (∀ i : Fin m, i.val=0 ∨ i.val+1=m → ¬marked r (xyz (f i))) ∧
    ∃ i : Fin m, i.val+1<m ∧ ∀ j, within f j ↔ j=i

def ringShape : Prop :=
  ∀ {r n m : ℕ} {f : Fin m → Cell r n}, 3≤r → 0<n → IsPath f → closing f →
    m+2=2*(r+1)*n → (∀ z, marked r (xyz z) → ∃ i, f i=z) ∧
    ∃ i j : Fin m, i≠j ∧ ∀ k, within f k ↔ k=i ∨ k=j

def lengths : Prop :=
  ∀ {r n m : ℕ} {f : Fin m → Cell r n}, 3≤r → 0<n → IsPath f → m=2*(r+1)*n →
    ∃ i : Fin m, i.val+1<m ∧ (∀ j, within f j ↔ j=i) ∧
    (∀ j, marked r (xyz (f j)) ↔
      ((j.val≤i.val ∧ j.val%2=1) ∨ (i.val<j.val ∧ j.val%2=0))) ∧
    i.val+1=piece r n (col r (xyz (f i))) ∧
    m-(i.val+1)=piece r n (col r (xyz (f (next i))))

noncomputable def maxAt (T : ℕ → ℕ → ℕ → Prop) (r n : ℕ) := sSup {m : ℕ | T r n m}

def estimate : Prop :=
  ∀ {r n : ℕ}, 3 ≤ r → 4*r+2 ≤ n →
    hasPath r n (maxAt hasPath r n) ∧ hasCycle r n (maxAt hasCycle r n) ∧
    maxAt hasPath r n ≤ 2*(r+1)*n ∧ maxAt hasCycle r n + 2 ≤ 2*(r+1)*n ∧
    2*(r+1)*n ≤ maxAt hasPath r n + 2*(r+1)*(n%(4*r+2)) ∧
    2*(r+1)*n ≤ maxAt hasCycle r n + 2*(r+1)*(n%(4*r+2)) + 2

def contact (r a : ℕ) (u v : Square) :=
  u.2=0 ∧ v.2=r ∧ marked r u ∧ ¬ marked r v ∧ group r u=a
def listed {r n m : ℕ} (cyc : Bool) (f : Fin m → Cell r n) (u v : Square) :=
  ∃ i j : Fin m, xyz (f i)=u ∧ xyz (f j)=v ∧
    ((i.val+1=j.val ∨ j.val+1=i.val) ∨
     (cyc=true ∧ ((i.val=0 ∧ j.val+1=m) ∨ (j.val=0 ∧ i.val+1=m))))

def pair (u v a b : Square) := (a=u ∧ b=v) ∨ (a=v ∧ b=u)
def moved (t : ℕ) (x : Square) : Square := (x.1,x.2+t)
def subsequence {r m n p : ℕ} (c : Bool) (t : ℕ)
    (f : Fin m → Cell r n) (g : Fin p → Cell r (n+t)) :=
  ∃ j : Fin m → Fin p, StrictMono j ∧
    (∀ i, i.val=0 → (j i).val=0) ∧
    (c=false → ∀ i, i.val+1=m → (j i).val+1=p) ∧
    ∀ i, xyz (g (j i))=moved t (xyz (f i))

def extension : Prop :=
  ∀ {r n m t : ℕ} {c : Bool} {f : Fin m → Cell r n} {u v s z : Square},
    3≤r → IsPath f → (c=true → closing f) →
    contact r 0 u v → listed c f u v → contact r 1 s z → listed c f s z →
    ∀ q : ℕ, t=(4*r+2)*q →
    ∃ g : Fin (m+2*(r+1)*t) → Cell r (n+t), IsPath g ∧ (c=true → closing g) ∧
      subsequence c t f g ∧
      (∀ x, (∃ i, xyz (g i)=moved t x) ↔ (∃ i, xyz (f i)=x)) ∧
      (∀ x : Square, x.2<t → marked r x → ∃ i, xyz (g i)=x) ∧
      (∀ a b, listed c f a b → ¬pair u v a b → ¬pair s z a b →
        listed c g (moved t a) (moved t b)) ∧
      listed c g u v ∧ listed c g s z

def eachFamily (r n : ℕ) :=
  ∀ a : ℕ, a<2 → ∃ m, ∃ f : Fin m → Cell r n, IsPath f ∧ closing f ∧
    (∀ i, group r (xyz (f i))=a) ∧
    (∀ x, marked r (xyz x) → col r (xyz x)=a → ∃ i, f i=x) ∧
    ∃ u v, contact r a u v ∧ listed true f u v

def closedInput (r n : ℕ) :=
  ∃ m, ∃ f : Fin m → Cell r n, m+2=2*(r+1)*n ∧ IsPath f ∧ closing f ∧
    ∃ x y u v, contact r 0 x y ∧ listed true f x y ∧ contact r 1 u v ∧ listed true f u v

def solve (r n : ℕ) :=
  (hasPath r n (2*(r+1)*n) ∧ ∀ m, hasPath r n m → m ≤ 2*(r+1)*n) ∧
  (hasCycle r n (2*(r+1)*n-2) ∧ ∀ m, hasCycle r n m → m+2 ≤ 2*(r+1)*n) ∧
  ∀ x y : Cell r n, marked r (xyz x) → marked r (xyz y) → move x y →
    ∃ f : Fin (2*(r+1)*n) → Cell r n, IsPath f ∧
      ∃ i j, i.val+1=piece r n (col r (xyz x)) ∧ j.val=i.val+1 ∧ f i=x ∧ f j=y

def transfer : Prop :=
  ∀ {r n t : ℕ}, 3≤r → r+1<n → eachFamily r n → closedInput r n →
    ∀ q : ℕ, t=(4*r+2)*q → solve r (n+t)

def window : Prop :=
  ∀ {r n : ℕ}, 3≤r →
    (∀ b, 4*r+2<b → b<8*r+4 → eachFamily r b ∧ closedInput r b) →
    4*r+2≤n → solve r n

def onRect (r h w : ℕ) (x y : Fin h × Fin w) :=
  (gap x.1.val y.1.val r ∧ gap x.2.val y.2.val (r+1)) ∨
  (gap x.1.val y.1.val (r+1) ∧ gap x.2.val y.2.val r)
def sequenceOn (r h w : ℕ) {m : ℕ} (f : Fin m → Fin h × Fin w) :=
  Function.Injective f ∧ ∀ i j : Fin m, j.val=i.val+1 → onRect r h w (f i) (f j)
def trail (r h w m : ℕ) := ∃ f : Fin m → Fin h × Fin w, sequenceOn r h w f
def circuit (r h w m : ℕ) :=
  ∃ f : Fin m → Fin h × Fin w, sequenceOn r h w f ∧ 3≤m ∧
    ∀ i j : Fin m, i.val+1=m → j.val=0 → onRect r h w (f i) (f j)

end ExternalSpec

import CLabels
namespace Current.Wide
/-- Wide witness indices. The table of union identities is split into
    independently addressed blocks. Indices for the automata stay 16-bit. -/
structure Blocks where
  size : Nat
  value : Nat → Nat

def Blocks.line (r : Blocks) (i : Nat) :=
  ((r.value (i >>> 12)) >>> (48*(i &&& 4095))) &&& 281474976710655

def sumRel (r : Blocks) (k x y z : Nat) : Bool :=
  if k < r.size then eq3 (r.line k) x y z else
    (x==0 && z==y) || ((y==0 || x==y || x==1) && z==x) || (y==1 && z==1)

def check (t : Nat) (l : Blocks) (v j : Nat) (b : Bool) :=
  sumRel l j (hop t b (read16 v 0)) (hop t b (read16 v 1)) (hop t b (read16 v 2))

def segment (t : Nat) (s l r : Blocks) (j p n : Nat) :=
  each (fun k =>
    let v := s.line (p+k)
    let w := (j >>> (48*k)) &&& 281474976710655
    check t l v (w &&& 16777215) false && check t r v (w >>> 24) true) n

def Segment (t : Nat) (s l r : Blocks) (p q : Nat) : Prop :=
  ∀ i, p ≤ i → i<q → ∀ b, ∃ w, check t (if b then r else l) (s.line i) w b = true

variable {t j p q u : Nat} {s l r : Blocks}
theorem part (ok : segment t s l r j p (q-p) = true) : Segment t s l r p q := by
  intro i hi hu b
  have a := fromEach ok (i:=i-p) (by omega)
  dsimp only at a
  rw [Bool.and_eq_true,show p+(i-p)=i by omega] at a
  cases b
  · exact ⟨_,a.1⟩
  exact ⟨_,a.2⟩
theorem concat (f : Segment t s l r p q) (g : Segment t s l r q u) :
    Segment t s l r p u := by
  intro i hi hu b
  by_cases h : i<q
  · exact f _ hi h b
  exact g _ (by omega) hu b

def Includes (t : Nat) (s l r : Blocks) : Prop :=
  ∀ k x y z, sumRel s k x y z = true → ∀ b,
    ∃ w, sumRel (if b then r else l) w (hop t b x) (hop t b y) (hop t b z) = true

theorem included (h : clear t) (g : Segment t s l r 0 s.size) : Includes t s l r := by
  intro k x y z w b
  unfold sumRel at w; split at w
  · next p =>
      simp only [eq3,Bool.and_eq_true,beq_iff_eq] at w
      rw [←w.1.1,←w.1.2,←w.2]
      exact g k (Nat.zero_le k) p b
  refine ⟨(if b then r else l).size,?_⟩
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at w
  simp only [sumRel,Nat.lt_irrefl,↓reduceIte,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  rcases w with ((⟨rfl,rfl⟩|⟨v,rfl⟩)|⟨rfl,rfl⟩)
  · exact .inl (.inl ⟨(h b).1,rfl⟩)
  · refine .inl (.inr ⟨?_,rfl⟩)
    rcases v with ((rfl|rfl)|rfl)
    · exact .inl (.inl (h b).1)
    · exact .inl (.inr rfl)
    exact .inr (h b).2
  exact .inr ⟨(h b).2,(h b).2⟩


end Current.Wide


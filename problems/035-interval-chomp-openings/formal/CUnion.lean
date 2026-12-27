import CTable
namespace Current

def segment (t : Nat) (s l r : Rows) (j p n : Nat) :=
  each (fun k =>
    let i := p+k
    let v := s.line i
    let w := (j >>> (32*i)) &&& 4294967295
    sumHop t l r v w false && sumHop t l r v w true) n

def Segment (t : Nat) (s l r : Rows) (j p q : Nat) : Prop :=
  ∀ i, p ≤ i → i<q → ∀ b,
    sumHop t l r (s.line i) ((j >>> (32*i)) &&& 4294967295) b = true

variable {t j p q u : Nat} {s l r : Rows}
theorem part (ok : segment t s l r j p (q-p) = true) : Segment t s l r j p q := by
  intro i hi hu b
  have a := fromEach ok (i:=i-p) (by omega)
  dsimp at a
  rw [Bool.and_eq_true,show p+(i-p)=i by omega] at a
  cases b
  · exact a.1
  exact a.2

theorem concat (f : Segment t s l r j p q) (g : Segment t s l r j q u) :
    Segment t s l r j p u := by
  intro i hi hu b
  by_cases h : i<q
  · exact f _ hi h b
  exact g _ (by omega) hu b

def Includes (t : Nat) (s l r : Rows) : Prop :=
  ∀ k x y z, sumRel s k x y z = true → ∀ b,
    ∃ w, sumRel (if b then r else l) w (hop t b x) (hop t b y) (hop t b z) = true
def clear (t : Nat) := ∀ b, hop t b 0=0 ∧ hop t b 1=1

theorem included (h : clear t) (g : Segment t s l r j 0 s.size) : Includes t s l r := by
  intro k x y z w b
  unfold sumRel at w; split at w
  · next p =>
      simp only [eq3,Bool.and_eq_true,beq_iff_eq] at w
      rw [←w.1.1,←w.1.2,←w.2]
      exact ⟨_,g k (Nat.zero_le k) p b⟩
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

end Current

import Eight29Piece
namespace Eight29
set_option maxHeartbeats 0
set_option maxRecDepth 100000

variable {U:Nat→Book} {x d:Nat} {L:Sheet}

theorem below {p:Nat→Bool} {n i:Nat} (h:allBelow p n=true) (u:i<n) : p i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow,Bool.and_eq_true] at h
    by_cases e : i=n
    · exact e.symm ▸ h.1
    · exact ih h.2 (by omega)

theorem digitSmall (a i:Nat) : digit a i < 65536 := by
  unfold digit
  change _ &&& (2^16-1) < 2^16
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

def At (U:Nat→Book) (x:Nat) (L:Sheet) (d i:Nat) : Prop :=
  let T := (U x).T d
  let A := L.A d
  let B := L.A (jump (d+1))
  let P := L.P d
  let S := L.S d
  (i < digit P 0 → pull U x d P (L.P (d+1)) i=true) ∧
  (gap d →
    (digit T 0=0 ∧ digit T 1=0 ∧ digit T 2=1 ∧ digit T 3=1) ∧
    (i < digit A 0 → gate A B T i=true) ∧
    (i < digit S 0 → solve x d S (L.S (jump (d+1))) B T i=true))

def Segment (U:Nat→Book) (x:Nat) (L:Sheet) (l r:Nat) : Prop :=
  ∀ d i, i<65536 → l≤65536*d+i → 65536*d+i<r → At U x L d i

theorem subPart {h:Nat→Bool} {n a b i:Nat}
    (z:part h n a b=true) (l:a≤i) (r:i<b) (t:i<n) : h i=true := by
  have h1:=below (p:=fun j=>h (a+j)) (n:=min n b-a) z (i:=i-a) (by omega)
  rwa [Nat.add_sub_of_le l] at h1

theorem partOK {l r:Nat} (h:piece U x L l r=true) :
    Segment U x L l r := by
  intro d i size lo hi
  unfold piece at h
  have s := below h (i:=d-l/65536) (by omega)
  dsimp only at s
  rw [Nat.add_sub_of_le (show l/65536≤d by omega)] at s
  simp only [slice,Bool.and_eq_true] at s
  refine ⟨subPart s.1 (by omega) (by omega),?_⟩
  intro g
  have h1:=s.2
  simp only [g,↓reduceIte,Bool.and_eq_true,beq_iff_eq] at h1
  rcases h1 with ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩
  exact ⟨⟨a,b,c,d⟩,subPart e (by omega) (by omega),subPart f (by omega) (by omega)⟩

theorem chain {l m r:Nat} (a:Segment U x L l m) (b:Segment U x L m r) :
    Segment U x L l r := by
  intro d i k lo hi
  by_cases w : 65536*d+i<m
  · exact a d i k lo w
  · exact b d i k (by omega) hi

structure Checked (U:Nat→Book) (x:Nat) (L:Sheet) : Prop where
  head : header U x L=true
  body : Segment U x L 65536 3801088

def Sane (B:Book) : Prop :=
  ∀ d, gap d →
  digit (B.T d) 0=0 ∧ digit (B.T d) 1=0 ∧ digit (B.T d) 2=1 ∧ digit (B.T d) 3=1

theorem Checked.sane (c:Checked U x L) : Sane (U x) := by
  intro d g
  have gd:=g
  unfold gap at gd
  exact ((c.body d 0 (by decide) (by omega) (by omega)).2 g).1

theorem Checked.term (c:Checked U x L) : digit (L.A 58) 0=0 ∧ digit (L.P 58) 0=0 := by
  have h := c.head
  simp only [header,Bool.and_eq_true,beq_iff_eq] at h
  exact h.1.1.1.1

theorem Sane.one {B:Book} (c:Sane B) (v:Word) (n:Nat) : val B v n 1 := by
  induction n with
  | zero => exact rfl
  | succ n ih =>
    rw [val]
    suffices turn B (57-n) 1 (v (57-n))=1 by rwa [this]
    unfold turn; split
    · rename_i e
      cases v (57-n)
      · exact (c _ e).2.2.1
      · exact (c _ e).2.2.2
    · rfl

theorem Sane.zero {B:Book} (c:Sane B) (v:Word) (n:Nat) : ¬val B v n 0 := by
  induction n with
  | zero => exact Nat.zero_ne_one
  | succ n ih =>
    rw [val]
    suffices turn B (57-n) 0 (v (57-n))=0 by rwa [this]
    unfold turn; split
    · rename_i e
      cases v (57-n)
      · exact (c _ e).1
      · exact (c _ e).2.1
    · rfl

theorem jumpGap {d} (g:gap d) : jump d=d := by
  unfold gap at g; unfold jump; split <;> omega

theorem jumpSkip {d} (l:1≤d) (u:d≤57) (g:¬gap d) : jump d=jump (d+1) := by
  unfold gap at g; unfold jump; split <;> split <;> omega

theorem getRef {w B x y z i} (a:ref3 w B x y z i=true) :
    i<digit B 0 ∧ x=digit (row w B i) 0 ∧ y=digit (row w B i) 1 ∧ z=digit (row w B i) 2 := by
  simp only [ref3,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at a
  exact ⟨a.1,a.2.1.1,a.2.1.2,a.2.2⟩

end Eight29

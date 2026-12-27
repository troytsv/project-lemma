import CUnion
namespace Current

/-- One site in the reading order. Each move may erase one (possibly empty)
    set of types before itself, and another after itself. Branch instructions
    change only the word length and have no game point. -/
structure Role where
  site : Bool
  prior : Nat
  later : Nat
  prev : Nat
  next : Nat
deriving DecidableEq

def branch : Role := ⟨false,0,0,0,0⟩

def Role.back (r : Role) (tag : Nat) := r.site && tag != 0 && r.prev.testBit tag
def Role.ahead (r : Role) (tag : Nat) := r.site && tag != 0 && r.next.testBit tag

def maskRel (s : Rows) (k e x y : Nat) : Bool :=
  if k<s.size then eq3 (s.line k) e x y else
    y==x && (e==0 || x==0 || x==1)

def maskStep (t : Nat) (d : Role) (l r : Rows) (v j : Nat) (b : Bool) :=
  let e := read16 v 0
  maskRel (if b then r else l) (read16 j b.toNat) e
    (hop t (b && !(d.ahead e)) (read16 v 1)) (hop t b (read16 v 2))

def masks (t : Nat) (d : Role) (s l r : Rows) (j : Nat) :=
  each (fun i =>
    let v := s.line i
    let w := (j >>> (32*i)) &&& 4294967295
    maskStep t d l r v w false && maskStep t d l r v w true) s.size

def Masks (t : Nat) (d : Role) (s l r : Rows) : Prop :=
  ∀ k e x y, maskRel s k e x y=true → ∀ b,
    ∃ w, maskRel (if b then r else l) w e (hop t (b && !(d.ahead e)) x) (hop t b y)=true

theorem masksOk {t : Nat} {d : Role} {s l r : Rows} {j : Nat}
    (h : clear t) (g : masks t d s l r j=true) : Masks t d s l r := by
  intro k e x y u b
  unfold maskRel at u; split at u
  · next p =>
      have c := fromEach g p
      dsimp only at c; rw [Bool.and_eq_true] at c
      simp only [eq3,Bool.and_eq_true,beq_iff_eq] at u
      rw [←u.1.1,←u.1.2,←u.2]
      cases b
      · exact ⟨_,c.1⟩
      exact ⟨_,c.2⟩
  refine ⟨(if b then r else l).size,?_⟩
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at u
  simp only [maskRel,Nat.lt_irrefl,↓reduceIte,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  obtain ⟨rfl,(rfl|rfl)|rfl⟩ := u
  · simp [Role.ahead]
  · rw [(h _).1,(h _).1]; simp
  rw [(h _).2,(h _).2]; simp

end Current

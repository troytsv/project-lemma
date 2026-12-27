import TinyEightJetSpec
namespace Interval.Eight.Jet
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 2100000
variable {a j t x y z i n b r d : Nat} {P Q : Board}


structure Seed where
  l : Nat
  r : Nat
  k : Nat
  p : Nat
  deriving DecidableEq, Repr

def Seed.atI (s : Seed) (i : Nat) : Bool :=
  if i<11 then s.l.testBit i else if i<19 then s.r.testBit (i-11) else
  if i<25 then s.k.testBit (i-19) else s.p==1

def Seed.remove (s : Seed) (i : Nat) : Seed :=
  if i<11 then ⟨s.l-2^i,s.r%2^(i+3),s.k%2^(i-5),s.p⟩ else
  if i<19 then {s with r := s.r-2^(i-11)} else
  if i<25 then {s with k := s.k-2^(i-19)} else {s with p := 0}

def Seed.hit (s : Seed) := fire s.l s.r s.k

def key (K i : Nat) : Seed :=
  let x := K >>> (26*i)
  ⟨x%2048,(x>>>11)%256,(x>>>19)%64,(x>>>25)%2⟩

def every (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && every p n

def gate (K n : Nat) (s : Seed) (w i : Nat) : Bool :=
  let t := s.remove i
  let a := (w >>> (16*i)) % 65536
  let j := a%32
  let y := a/32
  !s.atI i || t.hit ||
    (decide (j<26) && t.atI j && decide (y<n) && decide (key K y=t.remove j))

def batch (K n b w d : Nat) :=
  every (fun i=>
    let s := key K (b+i)
    !s.hit && every (gate K n s (w >>> (416*i))) 26) d

def Known (K n : Nat) (s : Seed) := ∃ i,i<n ∧ key K i=s

structure Table (K n : Nat) : Prop where
  quiet : ∀ s,Known K n s → s.hit=false
  turn : ∀ s,Known K n s → ∀ i,i<26 → s.atI i → (s.remove i).hit ∨
    ∃ j,j<26 ∧ (s.remove i).atI j ∧ Known K n ((s.remove i).remove j)

def Range (K n b d : Nat) : Prop :=
  ∀ i,i<d → ∃ w, (!(key K (b+i)).hit && every (gate K n (key K (b+i)) w) 26) = true

theorem get {p : Nat → Bool} (ok : every p n) (l : i<n) : p i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at ok
    by_cases r : i=n
    · rw [r];exact ok.1
    exact ih ok.2 (by omega)

variable {K : Nat}
theorem accept (w) (ok : batch K n b w d) : Range K n b d :=
  fun _ l => ⟨_,get ok l⟩

theorem Range.join (u : Range K n b d) (v : Range K n (b+d) r) :
    Range K n b (d+r) := by
  intro i l
  by_cases w:i<d
  · exact u i w
  have := v (i-d) (by omega)
  rwa [show b+d+(i-d)=b+i by omega] at this

theorem certified (t : Range K n 0 n) : Table K n := by
  constructor
  · rintro _ ⟨i,l,rfl⟩
    obtain ⟨w,h⟩ :=t i l
    rw [Nat.zero_add,Bool.and_eq_true,Bool.not_eq_true'] at h
    exact h.1
  rintro _ ⟨i,l,rfl⟩ j q p
  obtain ⟨w,h⟩ :=t i l
  rw [Nat.zero_add,Bool.and_eq_true] at h
  have e := get h.2 q
  simp only [gate,p,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at e
  rcases e with e|⟨⟨⟨r,v⟩,m⟩,e⟩
  · exact .inl e
  exact .inr ⟨_,r,v,_,m,e⟩
#print axioms certified

end
end Interval.Eight.Jet


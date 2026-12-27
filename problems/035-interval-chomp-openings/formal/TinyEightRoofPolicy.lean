import TinyEightRoofScan
namespace Interval.Eight.Roof
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 120000
variable {a g m n i j k l z x y t b r e h s : Nat} {P Q:Board}

def word (K i:Nat) := (K >>> (42*i))%2^42
def reference (K n m j:Nat) := decide (j<n) && word K j == m
def recorded (K n m:Nat) := ∃ j,j<n ∧ word K j=m
def build (g K n m j:Nat) :=
  if m<2^31 then finish g m 0 else reference K n m j

def reply (g K n m d:Nat) :=
  Regular.light g (face m) ||
  (let i:=d%64
   if i<42 then m.testBit i && build g K n (remove m i) (d/64)
   else decide (i<58) && scan g m (i-42))

def safe (g K n m r:Nat) :=
  !Regular.light g (face m) &&
  Jet.every (fun i=> !scan g m i) 16 &&
  Jet.every (fun i=> !m.testBit i ||
    (let w:=remove m i
     if w<2^31 then !finish g w 0
     else reply g K n w ((r >>> (13*i))%8192))) 42
def approved (g K n R:Nat) := Jet.every (fun i=>safe g K n (word K i) (R >>> (546*i))) n

theorem useReply (lo:31≤a) (o:a%2=1) (hg:g=3∨g=4) (c:Basic a g)
    (K n:Nat) (b:Row a P m) (p:reply g K n m r)
    (next:∀ {x y},P x→ Row a (cut a 8 P x) y → recorded K n y →
      Loss a 8 (Regular.mark a g) (cut a 8 P x)) :
    ¬Loss a 8 (Regular.mark a g) P := by
  rw [recursion]
  rintro ⟨h,f⟩
  rw [reply,Bool.or_eq_true,b.1.light lo hg] at p
  dsimp only at p
  rcases p with p|p
  · exact h p
  split at p
  · rename_i l
    rw [Bool.and_eq_true] at p
    have act:=(b.1.read _ l).mp p.1
    apply f;refine ⟨_,act,?_⟩
    have z:=b.hit lo l
    have u:=p.2
    rw [build] at u;split at u
    · exact (close lo o hg c z.1 (.inl ⟨rfl,z.2⟩) (by assumption)).mpr u
    rw [reference,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at u
    exact next act z ⟨_,u⟩
  rw [Bool.and_eq_true,decide_eq_true_eq] at p
  have s:=scanHit lo o hg c b (by have:=p.1;omega:r%64-42<16)
  exact f ⟨_,s.1,s.2.mpr p.2⟩

theorem policy (lo:31≤a) (o:a%2=1) (hg:g=3∨g=4) (c:Basic a g)
    (K n:Nat) (p:approved g K n r) (b:Row a P m) (i:recorded K n m) :
    Loss a 8 (Regular.mark a g) P := by
  induction f:count P (3*a+5) using Nat.strongRecOn generalizing P m with
  | ind k ih =>
    obtain ⟨j,l,rfl⟩:=i
    have z:=Jet.get p l
    simp only [safe,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true] at z
    rw [recursion]
    refine ⟨fun k=>z.1.1 ((b.1.light lo hg).mpr k),?_⟩
    rintro ⟨x,h,q⟩
    rcases classify lo o hg c b h with ⟨i,u,rfl⟩|⟨i,u,eq⟩
    · have t:=Jet.get z.2 u
      have a0:=(b.1.read i u).mpr h
      simp only [a0,Bool.not_true,Bool.false_or] at t
      have d:=b.hit lo u
      split at t
      · have w:=(close lo o hg c d.1 (.inl ⟨rfl,d.2⟩) (by assumption)).mp q
        simp [w] at t
      apply useReply lo o hg c K n d t _ q
      intro y e s rb nb
      have m1:=dropSize a 8 h _ (show slot a i<3*a+5 by have:=b.1.cap _ h;omega)
      have m2:=dropSize a 8 s _ (show y<3*a+5 by have:=d.1.cap _ s;omega)
      exact ih _ (Nat.lt_trans m2 (f ▸ m1)) rb nb rfl
    have t:=Jet.get z.1.2 u
    simp [eq.mp q] at t
end
end Interval.Eight.Roof

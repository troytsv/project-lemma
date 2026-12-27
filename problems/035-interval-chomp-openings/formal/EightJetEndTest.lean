import EightJet
import CBulk
namespace Interval.Eight.Jet.End
open Current
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
variable {a x y z v i j k n m u r t d w : Nat} {P Q : Board} {K : Nat → Nat}

def masks:Nat := 0xbfffffffffeffffffffffbfffffffffeffffffffffbfffffffffeffffffffffbfffffffffeffffffffffbfffffffffeffffffffffbfffffffffeffffffffffbffffffa000ffffffc800bfffffffffeffffffffffbfffffffffeffffffffffbfffffffffeffffffffffbffffeffffefffff3ffffbffff8ffffeffffc3ffffbfffe0ffffeffff03ffffbfff80ffffefffc03ffffbff9801bffeffce00cfffbfe78063ffeff3e030fffbf9f8183ffefcfe0c0fffbe3f8603ffef0fe300fffb83f9803ffec0fec00fffa03fe003ffe
def keep (i:Nat) := (masks >>> (41*i))%2^41
def move (m i:Nat) := m &&& keep i
def alarm (m:Nat) := fire (m%2048) (m/2048%256) (m/2^19%64)
def key (K:Nat→Nat) (i:Nat) := (K (i/256) >>> (41*(i%256)))%2^41
def Known (K:Nat→Nat) (n m:Nat) := ∃ i,i<n ∧ key K i=m
def ready (m i:Nat) :=
  !m.testBit 40 || (i != 26)
def tag (K:Nat→Nat) (n m w i:Nat) :=
  let z:=move m i
  let p:=(w >>> (20*i))%2^20
  let j:=p%64
  !m.testBit i || alarm z ||
   ((ready m i || j==25) && ready z j && decide (j<40) && z.testBit j &&
    decide (p/64<n) && key K (p/64)==move z j)
def verify (K:Nat→Nat) (n m w:Nat) :=
  !alarm m && (m.testBit 26 || (!m.testBit 40 && decide (m%2^39<2^27))) &&
   every (tag K n m w) 40
def batch (K:Nat→Nat) (n start len w:Nat) :=
  every (fun i=>verify K n (key K (start+i)) ((w>>>(800*i))%2^800)) len
def Slice (K:Nat→Nat) (n start len:Nat) :=
  ∀ i,i<len→∃ w,verify K n (key K (start+i)) w
theorem accept (W:Nat) (q:batch K n i j W) : Slice K n i j :=
  fun t h=>⟨(W>>>(800*t))%2^800,get (p:=fun t=>verify K n (key K (i+t)) ((W>>>(800*t))%2^800)) q h⟩
theorem Slice.join (l:Slice K n i j) (b:Slice K n (i+j) k) : Slice K n i (j+k) := by
  intro t h
  by_cases r:t<j
  · exact l _ r
  have z:=b (t-j) (by omega)
  rwa [show i+j+(t-j)=i+t by omega] at z

theorem stamp (s:Slice K n 0 n) (h:Known K n m) :
    ¬alarm m ∧ (m.testBit 26 ∨ (¬m.testBit 40 ∧ m%2^39<2^27)) ∧
      ∀ i,i<40→m.testBit i→alarm (move m i) ∨
        ∃ j,(ready m i ∨ j=25) ∧ ready (move m i) j ∧ j<40 ∧ (move m i).testBit j ∧
          Known K n (move (move m i) j) := by
  obtain ⟨x,z,rfl⟩:=h
  obtain ⟨w,v⟩:=s x z
  simp only [verify,Nat.zero_add,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at v
  refine ⟨Bool.eq_false_iff.mp v.1.1,v.1.2.imp_right (fun q=>⟨Bool.eq_false_iff.mp q.1,q.2⟩),?_⟩
  intro i t p
  have h:=get v.2 t
  simp only [tag,p,Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  rcases h with k|⟨⟨⟨⟨⟨v,t⟩,r⟩,q⟩,d⟩,l⟩
  · exact .inl k
  exact .inr ⟨_,v,t,r,q,_,d,l⟩

end
end Interval.Eight.Jet.End

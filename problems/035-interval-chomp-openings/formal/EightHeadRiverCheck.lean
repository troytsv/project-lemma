import EightQuietRearPlay
import EightHeadRiverSpec
namespace Interval.Eight.River
open Quiet Rear
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
variable {a m n i j b d h l t w x y z r K g q : Nat} {P Q:Board} {B:Data} {J:Mark}

-- Position y is missing. An upper survivor in the last occupied column r
-- forces U[0..r], leaving exactly six independent bits.
def group (r h:Nat) := (2^(r+7) + ((h+1)<<<(r+1)) - 1 : Nat)
def packet (q:Nat) := 2^13-1 ||| ((2^14-1)<<<19) |||
  ((q%64)<<<13) ||| (((q>>>6)%32)<<<33) ||| ((q>>>7)<<<41)
def rack (y q:Nat) := strike (packet q) (13+y)

-- Extend the checked reply book to 12-bit successor references.
def member (B:Data) (K n m w:Nat) :=
  if w=4095 then floor B m else decide (w<n) && key K w == m
def response (B:Data) (K n m w:Nat) :=
  let j:=w%64
  trigger B m || (decide (j<55) && m.testBit j && member B K n (strike m j) (w/64))
def line (B:Data) (K n m w:Nat) :=
  !trigger B m && decide (4≤tally m 19 9) && Jet.every (fun i =>
    (i != 54 && !m.testBit i) || response B K n (strike m i) ((w>>>(18*i))%262144)) 55
def verify (g:Nat) (B:Data) (K n y q w:Nat) :=
  if (launchMask g y).testBit q then member B K n (rack y q) w
  else response B K n (rack y q) w

def Span (B:Data) (K n b d:Nat) : Prop :=
  ∀ i,i<d → ∃ w,line B K n (key K (b+i)) w=true
def Start (g:Nat) (B:Data) (K n y r:Nat) : Prop :=
  ∀ h,h<64 → ∃ w,verify g B K n y (group r h) w=true
def Proof (g:Nat) (B:Data) (K n:Nat) :=
  Span B K n 0 n ∧ ∀ y,7≤y→y≤11→∀ r,y-7≤r→r<5→Start g B K n y r

theorem lines (w) (ok:Jet.every (fun i=>line B K n (key K (b+i)) (w >>> (990*i))) d) :
    Span B K n b d := by intro i v;have t:=Jet.get ok v;exact ⟨_,t⟩
theorem append (s:Span B K n b d) (t:Span B K n (b+d) r) : Span B K n b (d+r) := by
  intro i h;by_cases v:i<d
  · exact s i v
  have := t (i-d) (by omega)
  rwa [show b+d+(i-d)=b+i by omega] at this
theorem start (w:Nat) (ok:Jet.every (fun i=>verify g B K n y (group r i) ((w>>>(18*i))%262144)) 64) :
    Start g B K n y r := by intro i v;have t:=Jet.get ok v;exact ⟨_,t⟩

theorem inBook (v:member B K n m w) : floor B m ∨ Known K n m := by
  unfold member at v
  split at v
  · exact .inl v
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at v
  exact .inr ⟨_,v⟩

theorem entry (v:response B K n m w) : trigger B m ∨
    ∃ i,i<55 ∧ m.testBit i ∧ (floor B (strike m i) ∨ Known K n (strike m i)) := by
  simp only [response,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at v
  exact v.imp_right (fun p=>⟨_,p.1.1,p.1.2,inBook p.2⟩)

theorem play (s:Seen a P m) (lo:31≤a) (law:Law a J B) (tab:Span B K n 0 n)
    (goal:floor B m ∨ Known K n m) : Loss a 8 J P := by
  induction r:count P (3*a) using Nat.strongRecOn generalizing P m with
  | ind _ ih =>
    rcases goal with h|⟨i,l,rfl⟩
    · exact s.finish lo law h
    obtain ⟨w,v⟩:=tab _ l
    rw [Nat.zero_add,line,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at v
    refine recursion.mpr ⟨?_,?_⟩
    · rw [law.mark s.view (by have :=s.pressure lo;omega)]
      exact fun h=>Bool.false_ne_true (v.1.1.symm.trans h)
    rintro ⟨x,q,xloss⟩
    obtain ⟨j,hj,t⟩:=s.route lo q
    have u:=Jet.get v.2 hj
    have sx:=s.step lo hj t q
    rw [Bool.or_eq_true] at u
    rcases u with nothere|win
    · simp only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] at nothere
      unfold Act at t;rw [ite_eq_right nothere.1] at t
      have h:=(s.slots _ (show j<54 by omega)).mpr (t ▸ q)
      rw [nothere.2] at h;contradiction
    rcases entry win with lit|⟨k,hk,p,rem⟩
    · exact (recursion.mp xloss).1 ((law.mark sx.view (s.left lo v.1.2 q)).mpr lit)
    obtain ⟨y,r2,v2⟩:=sx.choose hk p
    have b:=s.cap _ q
    have dec:=size_down (Q:=duo a 8 P x y) (fun _ q=>q.1.1) q (fun q=>q.1.2 (.inl rfl)) (3*a) (by omega)
    exact (recursion.mp xloss).2 ⟨_,r2,ih _ (r ▸ dec) (sx.step lo hk v2 r2) rem rfl⟩
#print axioms play
end
end Interval.Eight.River


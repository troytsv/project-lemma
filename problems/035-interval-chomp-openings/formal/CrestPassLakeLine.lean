import CrestPassLakeUpper
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Current Current.Wide.Crest Current.Wide.Arch.CrestWord
set_option maxRecDepth 5000
namespace Lake
variable {h n t j : Nat}


variable {w : Tag} {p : Joint} {S : Slot}

theorem stratum {t z : Nat} (i : Nat) (f : Nat → Slot)
    (e : shrink Profile.both Profile.both t=t)
    (z₁ : beginAt S t=z) (lo : f (m+1)=S)
    (g : ∀ j, m+1<j → j≤m+(1+2*i) → f j=Profile.both) :
    outside m f i t=z := by
  induction i with
  | zero => rw [outside,lo,z₁]
  | succ i ih =>
    rw [outside,g _ (by omega) (by omega),g _ (by omega) (by omega),e]
    exact ih (fun j l u=>g _ l (by omega))

def Line (a k m z : Nat) (P : Board) :=
  ∀ i, m+(1+2*i)=k → outside m (Profile.slot a P) i 3=z

theorem rightLine (s : Bounds a c k m) (c : ∀ j, m<j → j≤k → Profile.slot a P j=Profile.both) :
    Line a k m 7 P := by
  intro i e
  have :=s.w;have :=s.l
  cases i with
  | zero=>omega
  | succ i =>
    rw [outside,c _ (by omega) (by omega),c _ (by omega) (by omega),
      show shrink Profile.both Profile.both 3=12 by decide +kernel]
    exact stratum (S:=Profile.both) _ _ (by decide +kernel) (by decide +kernel)
      (c _ (by omega) (by omega)) (fun j l u=>c _ (by omega) (by omega))

theorem sideLine (s : Bounds a c k m) (v : Profile.slot a P (m+1)=lit)
    (c : ∀ j, m+1<j → j≤k → Profile.slot a P j=Profile.both) :
    Line a k m 16 P := by
  intro i e
  have :=s.w;have :=s.l
  cases i with
  | zero=>omega
  | succ i =>
    rw [outside,c _ (by omega) (by omega),c _ (by omega) (by omega),
      show shrink Profile.both Profile.both 3=12 by decide +kernel]
    exact stratum _ _ (by decide +kernel) (by decide +kernel) v (fun j l u=>c _ l (by omega))

theorem darkLine (s : Bounds a c k m) (v : Profile.slot a P k=Profile.dark)
    (c : ∀ j, m<j → j<k → Profile.slot a P j=Profile.both) :
    Line a k m 13 P := by
  intro i e
  have :=s.w;have :=s.l
  cases i with
  | zero=>omega
  | succ i =>
    rw [outside,show m+(1+2*i+2)=k by omega,v,c _ (by omega) (by omega),
      show shrink Profile.dark Profile.both 3=9 by decide +kernel]
    exact stratum (S:=Profile.both) _ _ (by decide +kernel) (by decide +kernel)
      (c _ (by omega) (by omega)) (fun j l u=>c _ (by omega) (by omega))

theorem check (s : Bounds a c k m) {z : Nat} (f : Ready a c P)
    (cap : ∀ x, P x → x<4*a) (d0 : P (2*a)) (q0 : P (3*a)) (l : 6≤r)
    (u : r≤m) (e : r%2=0) (v : Line a k m z P)
    (start : Context.start z ∈ states w) (pad : (w,p,p) ∈ arrows w)
    (g : ∀ j, r<j → j≤m → joint a k P j=p) (b : Good (joint a k P) w r) :
    Loss a c off P := by
  have :=s.l;have :=s.w;have :=s.odd;have :=s.e
  obtain ⟨i,ik⟩:∃ i, m+(1+2*i)=k := ⟨(k-m)/2,by omega⟩
  obtain ⟨n,bn⟩:∃ n, 3+2*n+3=m := ⟨(m-6)/2,by omega⟩
  refine (lowerBoard s.toSize (CrestWord.certify ik bn) f (fun x p=>Nat.le_of_lt (cap x p))).mp (calculate.mpr ?_)
  have t : Profile.tip a P=Profile.right := by
    simp only [Profile.tip,Profile.right,Tip.mk.injEq,onB,offB]
    exact ⟨d0,q0,fun p=>Nat.lt_irrefl _ (cap _ p)⟩
  rw [t,v i ik]
  refine firstTwo n z ?_ start
  rw [bn]
  exact Good.pad pad (by omega) u (by omega) g b

theorem glyph {j : Nat} {α β γ δ : Prop}
    (q : P (3*a+j) ↔ α) (d : P (2*a+j) ↔ β)
    (y : P (3*a+k+j) ↔ γ) (u : P (2*a+k+j) ↔ δ) :
    Glyph (joint a k P j) α β γ δ :=
  ⟨onB.trans q,onB.trans d,onB.trans y,onB.trans u⟩

#print axioms check

end Lake

end
end Screen.DuoPass.FifthHigh

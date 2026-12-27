import CrestPassLakeLine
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
namespace Quad
open Lake (Context blank takeOne takeTwo stepAt Glyph Ripple Line rightLine sideLine darkLine glyph)
variable {h n t j : Nat}


inductive Tag
  | base
  | pairs
  | flat
  | side
  | sidepair
  | hgap
  | pp
  | pg
  | pafter
  | d9
  | dp
  | dend
  | dk
  | ng
  | nend
  | five
  | fiveEnd
  | head5
  | head4
  | head3
deriving DecidableEq

def states : Tag → List Context
  | .base => [.start 7,.boot 52,.step 241]
  | .pairs => [.boot 65,.step 254,.boot 59,.step 248,.step 461,.step 371,.step 262,.step 457,.step 700,.step 354,.step 657]
  | .flat => [.boot 60,.step 249,.step 458,.step 699,.step 355,.step 386,.boot 73,.step 261,.step 370,.step 663,.step 416,.step 380,.step 415,.step 413]
  | .side => [.start 16,.boot 68,.step 257]
  | .sidepair => [.boot 77,.step 265,.boot 73,.step 261,.step 470,.step 355,.step 249,.step 458,.step 699,.step 370,.step 663]
  | .hgap => [.boot 74,.step 262,.step 457,.step 700,.step 371,.step 417]
  | .pp => [.start 16,.boot 68,.step 257]
  | .pg => [.boot 73,.step 261,.step 355,.step 249,.step 370,.step 663]
  | .pafter => [.boot 74,.step 262,.step 371,.step 417]
  | .d9 => [.start 6,.boot 49,.step 238]
  | .dp => [.boot 61,.step 250,.step 423]
  | .dend => [.step 421,.step 422]
  | .dk => [.start 13,.boot 43,.step 99]
  | .ng => [.boot 46,.step 102,.step 168]
  | .nend => [.boot 45,.step 101,.step 169]
  | .five => [.boot 54,.step 243,.step 305]
  | .fiveEnd => [.boot 53,.step 242,.step 304]
  | .head5 => [.start 7]
  | .head4 => [.boot 54,.step 305]
  | .head3 => [.step 310]

def arrows : Tag → List (Tag × Joint × Joint)
  | .base => [(.base,Lake.blank,Lake.blank),(.pairs,solid,solid),(.pairs,Profile.first,Profile.first),(.flat,Profile.first,solid),(.five,Lake.blank,solid),(.fiveEnd,Lake.blank,Profile.first)]
  | .pairs => [(.pairs,solid,solid),(.pairs,Profile.first,Profile.first),(.flat,Profile.first,solid)]
  | .flat => [(.flat,solid,solid)]
  | .side => [(.side,Lake.blank,Lake.blank),(.sidepair,solid,solid),(.sidepair,Profile.first,Profile.first),(.hgap,Profile.first,solid),(.flat,Profile.first,Profile.first)]
  | .sidepair => [(.sidepair,solid,solid),(.sidepair,Profile.first,Profile.first),(.hgap,Profile.first,solid),(.flat,Profile.first,Profile.first)]
  | .hgap => [(.hgap,solid,solid),(.flat,solid,Profile.first),(.flat,Profile.first,solid)]
  | .pp => [(.pp,Lake.blank,Lake.blank),(.pg,Profile.first,Profile.first),(.pafter,Profile.first,solid)]
  | .pg => [(.pg,solid,solid),(.pg,Profile.first,Profile.first),(.pafter,Profile.first,solid)]
  | .pafter => [(.pafter,solid,solid),(.flat,behindH,solid),(.flat,solid,behindH)]
  | .d9 => [(.d9,lastN,lastN),(.dp,behindH,dropD)]
  | .dp => [(.dp,Profile.first,Profile.first),(.dend,Profile.pair,Profile.first),(.dend,Profile.first,Profile.pair)]
  | .dend => [(.dend,Profile.first,Profile.first)]
  | .dk => [(.dk,Lake.blank,Lake.blank),(.ng,Profile.first,Profile.first),(.nend,Profile.first,Lake.blank)]
  | .ng => [(.ng,Profile.first,Profile.first),(.nend,Lake.blank,Profile.first),(.nend,Profile.first,Lake.blank)]
  | .nend => [(.nend,Profile.first,Profile.first)]
  | .five => [(.five,solid,solid),(.fiveEnd,solid,Profile.first)]
  | .fiveEnd => []
  | .head5 => [(.head4,Lake.blank,solid)]
  | .head4 => [(.head4,solid,solid),(.head3,solid,behindH)]
  | .head3 => []

def final : Tag → List (Joint × Joint × Joint × Joint)
  | .base => []
  | .pairs => []
  | .flat => [(behindH,solid,solid,behindH)]
  | .side => []
  | .sidepair => []
  | .hgap => [(Profile.pair,solid,solid,behindH),(behindH,Profile.first,solid,behindH),(behindH,solid,Profile.first,behindH),(behindH,solid,solid,Profile.pair),(behindH,solid,behindH,behindH)]
  | .pp => []
  | .pg => []
  | .pafter => [(behindH,behindH,solid,behindH),(behindH,solid,behindH,behindH)]
  | .d9 => []
  | .dp => [(Profile.pair,Profile.pair,Profile.first,Profile.pair)]
  | .dend => [(Profile.pair,Profile.first,Profile.first,Profile.pair)]
  | .dk => []
  | .ng => [(lastN,Profile.first,Profile.first,Profile.pair),(Profile.pair,Lake.blank,Profile.first,Profile.pair),(Profile.pair,Profile.first,Lake.blank,Profile.pair)]
  | .nend => [(Profile.pair,Profile.first,Profile.first,Profile.pair)]
  | .five => []
  | .fiveEnd => [(behindH,solid,solid,behindH)]
  | .head5 => []
  | .head4 => []
  | .head3 => [(Profile.first,solid,solid,behindH)]

theorem progress {w z : Tag} {p q : Joint} {c : Context}
    (d : c ∈ states w) (e : (z,p,q) ∈ arrows w) : takeTwo p q c ∈ states z := by
  have ok : ((states w).all fun s => (arrows w).all fun a =>
    decide (takeTwo a.2.1 a.2.2 s ∈ states a.1)) = true := by
    cases w <;> decide +kernel
  rw [List.all_eq_true] at ok
  specialize ok c d
  rw [List.all_eq_true] at ok
  specialize ok _ e
  exact of_decide_eq_true ok

theorem finish {w : Tag} {p q y z : Joint} {c : Context}
    (d : c ∈ states w) (e : (p,q,y,z) ∈ final w) :
    doneAt q y z Profile.right (takeOne p c)=1 := by
  have ok : ((states w).all fun s => (final w).all fun a =>
    doneAt a.2.1 a.2.2.1 a.2.2.2 Profile.right (takeOne a.1 s) == 1) = true := by
    cases w <;> decide +kernel
  rw [List.all_eq_true] at ok
  specialize ok c d
  rw [List.all_eq_true] at ok
  specialize ok _ e
  exact beq_iff_eq.mp ok

#print axioms progress
#print axioms finish

inductive Good (f : Nat → Joint) : Tag → Nat → Prop
  | tail {w} (e : (f 4,f 3,f 2,f 1) ∈ final w) : Good f w 4
  | grow {w z n} (l : 4≤n) (e : (z,f (n+2),f (n+1)) ∈ arrows w)
      (d : Good f z n) : Good f w (n+2)

variable {f : Nat → Joint} {w z : Tag}

theorem Good.advance (h : Good f w (n+2)) (b : 4≤n) :
    ∃ z, (z,f (n+2),f (n+1)) ∈ arrows w ∧ Good f z n := by
  cases h with
  | tail _ => omega
  | grow _ e d => exact ⟨_,e,d⟩

theorem next {p q : Joint} {c : Context} (b : ∀ t, c≠.start t) :
    takeTwo p q c=.step (stepAt q (takeOne p c)) := by
  cases c with
  | start s => exact False.elim (b _ rfl)
  | _ => rfl

theorem middle {c : Context} (n : Nat)
    (h : Good f w (3+2*n+1)) (d : c ∈ states w) (b : ∀ t, c≠.start t) :
    CrestRead.inside f Profile.right n (takeOne (f (3+2*n+1)) c)=1 := by
  induction n generalizing c w with
  | zero =>
    change Good f w 4 at h
    cases h with
    | tail e => exact finish d e
    | grow l _ _ => omega
  | succ n ih =>
    have e : 3+2*(n+1)+1=3+2*n+1+2 := by omega
    rw [e] at h ⊢
    obtain ⟨_,u,z⟩:=h.advance (by omega)
    have t:=progress d u
    rw [next b] at t
    rw [CrestRead.inside]
    exact ih z t (by intro _ h;cases h)

theorem firstTwo (n s : Nat) (h : Good f w (3+2*n+3)) (d : Context.start s ∈ states w) :
    CrestRead.inside f Profile.right n (header n f s)=1 := by
  rw [show 3+2*n+3=3+2*n+1+2 by omega] at h
  obtain ⟨_,u,z⟩:=h.advance (by omega)
  exact middle n z (progress d u) (by intro _ h;cases h)

#print axioms firstTwo


variable {p q y g : Joint}
theorem close (e : (p,q,y,g) ∈ final w) (h₄ : f 4=p) (h₃ : f 3=q) (h₂ : f 2=y)
    (h₁ : f 1=g) : Good f w 4 :=
  .tail (by rwa [h₁,h₂,h₃,h₄])

theorem push (e : (z,p,q) ∈ arrows w) (l : 4≤n-2)
    (b : f n=p) (c : f (n-1)=q) (d : Good f z (n-2)) : Good f w n := by
  rw [show n=n-2+2 by omega]
  exact .grow l (by rwa [show n-2+2=n by omega,show n-2+1=n-1 by omega,b,c]) d

variable {L : Board}
theorem Good.pad (e : (w,p,p) ∈ arrows w) (l : 4≤r) (b : r≤n) (v : r%2=n%2)
    (a : ∀ j, r<j → j≤n → f j=p) (d : Good f w r) : Good f w n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases u : n=r
    · rwa [u]
    exact push e (by omega) (a _ (by omega) (by omega)) (a _ (by omega) (by omega))
      (ih _ (by omega) (by omega) (by omega) (fun j l u=>a _ l (by omega)))

theorem Good.change (d : Good f w n) (s : ∀ q ∈ arrows w, q ∈ arrows z)
    (t : ∀ q ∈ final w, q ∈ final z) : Good f z n := by
  cases d with
  | tail a => exact .tail (t _ a)
  | grow l a e => exact .grow l (s _ a) e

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

macro "quadPush " a:ident z:term:max p:ident q:ident : tactic =>
  `(tactic|
    (refine push (z:=$z) (p:=$p) (q:=$q) (by decide +kernel) (by omega)
      (($a _ (by omega) (by omega)).out (by simp [$p:ident, *] <;> omega))
      (($a _ (by omega) (by omega)).out (by simp [$q:ident, *] <;> omega)) ?_))

macro "quadEnd " a:ident p:ident q:ident y:ident g:ident : tactic =>
  `(tactic|
    (refine close (p:=$p) (q:=$q) (y:=$y) (g:=$g) (by decide +kernel)
      (($a _ (by omega) (by omega)).out (by simp [$p:ident, *] <;> omega))
      (($a _ (by omega) (by omega)).out (by simp [$q:ident, *] <;> omega))
      (($a _ (by omega) (by omega)).out (by simp [$y:ident, *] <;> omega))
      (($a _ (by omega) (by omega)).out (by simp [$g:ident, *] <;> omega))))


end Quad
end
end Screen.DuoPass.FifthHigh


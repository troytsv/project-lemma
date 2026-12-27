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
namespace Shade
open Lake (Context blank takeOne takeTwo stepAt Glyph Ripple Line rightLine sideLine darkLine glyph)
variable {h n t j : Nat}


inductive Tag
  | base
  | pairs
  | flat
  | side
  | sidepair
  | hgap
  | north
  | pp
  | pg
  | pafter
  | d9
  | dp
  | dend
  | dk
  | ng
  | nend
  | f0
  | f1
  | d0
  | d1
  | h0
  | h1
  | g0
  | g1
deriving DecidableEq

def states : Tag → List Context
  | .base => [.boot 52,.step 241,.start 7]
  | .pairs => [.boot 65,.boot 59,.step 248,.step 254,.step 262,.step 354,.step 367,.step 371,.step 412,.step 457,.step 461,.step 657,.step 661,.step 700,.step 948,.step 1218]
  | .flat => [.boot 73,.boot 70,.boot 60,.step 249,.step 259,.step 261,.step 323,.step 355,.step 370,.step 380,.step 386,.step 413,.step 415,.step 416,.step 458,.step 663,.step 699]
  | .side => [.boot 68,.step 257,.start 16]
  | .sidepair => [.boot 77,.boot 73,.step 249,.step 261,.step 265,.step 355,.step 370,.step 458,.step 470,.step 663,.step 699]
  | .hgap => [.boot 74,.step 262,.step 371,.step 417,.step 457,.step 700]
  | .north => [.boot 68,.step 257,.start 16]
  | .pp => [.boot 68,.step 257,.start 16]
  | .pg => [.boot 73,.step 249,.step 261,.step 355,.step 370,.step 663]
  | .pafter => [.boot 74,.step 262,.step 371,.step 417]
  | .d9 => [.boot 49,.step 238,.start 6]
  | .dp => [.boot 61,.step 250,.step 423]
  | .dend => [.step 421,.step 422]
  | .dk => [.boot 43,.step 99,.start 13]
  | .ng => [.boot 46,.step 102,.step 168]
  | .nend => [.boot 45,.step 101,.step 169]
  | .f0 => [.step 415,.step 249,.step 413,.step 718,.step 1022,.step 380,.step 458,.step 699]
  | .f1 => [.step 412,.step 311,.step 414,.step 262,.step 381,.step 1020,.step 460,.step 697,.step 371,.step 385,.step 446,.step 694]
  | .d0 => [.step 422,.step 169,.step 216]
  | .d1 => [.step 423,.step 418,.step 250,.step 167,.step 183]
  | .h0 => [.step 1020,.step 262,.step 412,.step 457,.step 700]
  | .h1 => [.step 415,.step 249,.step 413,.step 459,.step 701,.step 355,.step 447,.step 695]
  | .g0 => [.step 217]
  | .g1 => [.step 184]

def arrows : Tag → List (Tag × Joint × Joint)
  | .base => [(.base,blank,blank),(.pairs,solid,solid),(.pairs,Profile.first,Profile.first),(.flat,Profile.first,solid)]
  | .pairs => [(.pairs,solid,solid),(.pairs,Profile.first,Profile.first),(.flat,Profile.first,solid)]
  | .flat => [(.flat,solid,solid),(.f1,solid,behindH)]
  | .side => [(.side,blank,blank),(.sidepair,solid,solid),(.sidepair,Profile.first,Profile.first),(.hgap,Profile.first,solid),(.flat,Profile.first,Profile.first)]
  | .sidepair => [(.sidepair,solid,solid),(.sidepair,Profile.first,Profile.first),(.hgap,Profile.first,solid),(.flat,Profile.first,Profile.first)]
  | .hgap => [(.hgap,solid,solid),(.flat,Profile.first,solid),(.flat,solid,Profile.first),(.h1,solid,behindH),(.f1,Profile.first,behindH),(.f1,solid,Profile.pair)]
  | .north => [(.north,blank,blank),(.flat,blank,solid)]
  | .pp => [(.pp,blank,blank),(.pg,Profile.first,Profile.first),(.pafter,Profile.first,solid)]
  | .pg => [(.pg,solid,solid),(.pg,Profile.first,Profile.first),(.pafter,Profile.first,solid),(.pairs,behindH,solid),(.pairs,solid,behindH),(.pairs,Profile.pair,Profile.first),(.pairs,Profile.first,Profile.pair),(.flat,Profile.pair,solid),(.flat,Profile.first,behindH)]
  | .pafter => [(.pafter,solid,solid),(.flat,behindH,solid),(.flat,solid,behindH),(.f1,behindH,behindH),(.f0,solid,behindH)]
  | .d9 => [(.d9,lastN,lastN),(.dp,behindH,dropD)]
  | .dp => [(.dp,Profile.first,Profile.first),(.dend,Profile.first,Profile.pair),(.dend,Profile.pair,Profile.first),(.d1,Profile.pair,Profile.pair),(.d0,Profile.first,Profile.pair)]
  | .dend => [(.dend,Profile.first,Profile.first),(.d1,Profile.first,Profile.pair)]
  | .dk => [(.dk,blank,blank),(.ng,Profile.first,Profile.first),(.nend,Profile.first,blank)]
  | .ng => [(.ng,Profile.first,Profile.first),(.nend,blank,Profile.first),(.nend,Profile.first,blank),(.g1,Profile.first,Profile.pair),(.d1,blank,Profile.pair),(.d1,Profile.first,lastN)]
  | .nend => [(.nend,Profile.first,Profile.first),(.d1,Profile.first,Profile.pair)]
  | .f0 => [(.f0,behindH,behindH),(.f1,behindH,solid)]
  | .f1 => [(.f0,solid,behindH),(.f1,solid,solid)]
  | .d0 => [(.d0,Profile.pair,Profile.pair),(.d1,Profile.pair,Profile.first)]
  | .d1 => [(.d0,Profile.first,Profile.pair),(.d1,Profile.first,Profile.first)]
  | .h0 => [(.h0,behindH,behindH),(.f0,Profile.pair,behindH),(.f0,behindH,Profile.pair),(.h1,behindH,solid),(.f1,Profile.pair,solid),(.f1,behindH,Profile.first)]
  | .h1 => [(.h0,solid,behindH),(.f0,Profile.first,behindH),(.f0,solid,Profile.pair),(.h1,solid,solid),(.f1,Profile.first,solid),(.f1,solid,Profile.first)]
  | .g0 => [(.g0,Profile.pair,Profile.pair),(.d0,lastN,Profile.pair),(.d0,Profile.pair,lastN),(.g1,Profile.pair,Profile.first),(.d1,lastN,Profile.first),(.d1,Profile.pair,blank)]
  | .g1 => [(.g0,Profile.first,Profile.pair),(.d0,blank,Profile.pair),(.d0,Profile.first,lastN),(.g1,Profile.first,Profile.first),(.d1,blank,Profile.first),(.d1,Profile.first,blank)]

def final : Tag → List (Joint × Joint × Joint × Joint)
  | .base => []
  | .pairs => []
  | .flat => [(solid,behindH,solid,behindH)]
  | .side => []
  | .sidepair => []
  | .hgap => [(Profile.first,behindH,solid,behindH),(solid,Profile.pair,solid,behindH),(solid,behindH,Profile.first,behindH),(solid,behindH,solid,Profile.pair)]
  | .north => []
  | .pp => []
  | .pg => []
  | .pafter => [(behindH,behindH,solid,behindH),(solid,behindH,behindH,behindH)]
  | .d9 => []
  | .dp => [(Profile.pair,Profile.pair,Profile.first,Profile.pair),(Profile.first,Profile.pair,Profile.pair,Profile.pair)]
  | .dend => [(Profile.first,Profile.pair,Profile.first,Profile.pair)]
  | .dk => []
  | .ng => [(blank,Profile.pair,Profile.first,Profile.pair),(Profile.first,lastN,Profile.first,Profile.pair),(Profile.first,Profile.pair,blank,Profile.pair)]
  | .nend => [(Profile.first,Profile.pair,Profile.first,Profile.pair)]
  | .f0 => [(behindH,behindH,behindH,behindH),(behindH,solid,solid,behindH)]
  | .f1 => [(solid,behindH,behindH,behindH),(solid,solid,solid,behindH)]
  | .d0 => [(Profile.pair,Profile.pair,Profile.pair,Profile.pair),(Profile.pair,Profile.first,Profile.first,Profile.pair)]
  | .d1 => [(Profile.first,Profile.pair,Profile.pair,Profile.pair),(Profile.first,Profile.first,Profile.first,Profile.pair)]
  | .h0 => [(Profile.pair,behindH,behindH,behindH),(behindH,Profile.pair,behindH,behindH),(behindH,behindH,Profile.pair,behindH),(behindH,behindH,behindH,Profile.pair),(Profile.pair,solid,solid,behindH),(behindH,Profile.first,solid,behindH),(behindH,solid,Profile.first,behindH),(behindH,solid,solid,Profile.pair)]
  | .h1 => [(Profile.first,behindH,behindH,behindH),(solid,Profile.pair,behindH,behindH),(solid,behindH,Profile.pair,behindH),(solid,behindH,behindH,Profile.pair),(Profile.first,solid,solid,behindH),(solid,Profile.first,solid,behindH),(solid,solid,Profile.first,behindH),(solid,solid,solid,Profile.pair)]
  | .g0 => [(lastN,Profile.pair,Profile.pair,Profile.pair),(Profile.pair,lastN,Profile.pair,Profile.pair),(Profile.pair,Profile.pair,lastN,Profile.pair),(lastN,Profile.first,Profile.first,Profile.pair),(Profile.pair,blank,Profile.first,Profile.pair),(Profile.pair,Profile.first,blank,Profile.pair)]
  | .g1 => [(blank,Profile.pair,Profile.pair,Profile.pair),(Profile.first,lastN,Profile.pair,Profile.pair),(Profile.first,Profile.pair,lastN,Profile.pair),(blank,Profile.first,Profile.first,Profile.pair),(Profile.first,blank,Profile.first,Profile.pair),(Profile.first,Profile.first,blank,Profile.pair)]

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


end Shade
end
end Screen.DuoPass.FifthHigh


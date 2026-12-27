import EdgePassRise
namespace EdgePass
open Interval Rim
noncomputable section
variable {a c x y : Nat} {P : Board}

variable {i j : Nat}

theorem oddL (s : Size a c) (u : Odd a c i j P) (l : i<x) (r : x<a+4-2*c) (p : P x) :
    Return a c (Mode a c i) (cut a c P x) := by
  have := s.width; have := s.offset; have := s.odd; have := s.even
  obtain ⟨lo,mid,hi,b,oi,oj⟩ := u.idx
  have m : low a c x := ⟨by omega,r⟩
  by_cases h : x≤j
  · obtain ⟨v,w,t,e⟩ := block (show i+1≤x ∧ x<a+3-2*c by omega) (by omega)
    have f := u.keep v w (.inr t)
    have g := u.h0
    have z : w≤j ∧ w=v+1 := by unfold Adj at t; omega
    rcases e with rfl|rfl
    · exact reply (f.mp p) (by unfold D; omega)
        ⟨j,rise s u t p u.idx (by omega) z.1 (.inl rfl) g⟩
    apply reply (f.mpr p) (by unfold D; omega); rw [swapped]
    exact ⟨j,rise s u t (f.mpr p) u.idx (by omega) z.1 (.inl rfl) g⟩
  have d := u.shut (c+1) _ (.inl (by omega)) u.j0 (by unfold D; omega)
  have ap := survives (a:=a) (c:=c) (x:=x) d (by omega) (by omega)
  by_cases v : x%2=0 ∨ ¬P (2*a+1+x-c)
  · have e := suffix s u m (by omega) v
    have t := u.toLayer.useAp (I:=Six a c) s m p ap e (fun _ k => k)
    rcases t with g|⟨y,q,z|z⟩
    · exact .inl g
    · exact .inr ⟨_,q,.inr (six s z)⟩
    exact .inr ⟨_,q,.inr z⟩
  have g : P (2*a+1+x-c) := Classical.byContradiction (fun e => v (.inr e))
  have e : x%2=1 := by omega
  by_cases k : x<2*c
  · have t : Adj (i+1) (a+3-2*c) (x-1) x := by unfold Adj; omega
    have q := (u.keep _ _ (.inr t)).mpr p
    apply reply q (by unfold D; omega); rw [swapped]
    exact ⟨x,rise s u t q ⟨lo,by omega,by omega,k,oi,e⟩ (by omega) (by omega) (.inr rfl) g⟩
  have z : hCount a c (cut a c P x)=0 := by
    apply pop0; intro y l' r' t; exact t.2 (by unfold D; omega)
  unfold hCount at z
  exact .inr ⟨_,ap,.inr (six s ⟨u.toLayer.after (u.toFrame.two s
    (.inl ⟨m,⟨by omega,by omega⟩⟩) p ap),by rw [jayClear s (by omega)],
    by have d' := voidCut (a:=a) (c:=c) (x:=c+1) z; unfold hCount; rw [d']⟩)⟩

theorem countOdd {d l r t : Nat} (p : P d) (i : l≤d) (j : d<t) (k : t≤r)
    (m : ∀ x, l≤x → x<r → P x → d≤x ∧ x<t) (e : (d+1)%2=t%2)
    (h : Kept P (Adj (d+1) t)) : pop P l r%2=1 := by
  have b := evenBlock e h
  rw [popAdd P (show l≤t by omega) k,
    pop0 (l:=t) (by intro x u v w; have := m x (by omega) v w; omega),
    popAdd P (show l≤d+1 by omega) (show d+1≤t by omega),pop,ite_eq_left i,bit1 p,
    pop0 (l:=l) (r:=d) (by intro x u v w; have := m x u (by omega) w; omega)]
  omega

theorem oddBridge (s : Size a c) (u : Odd a c i j P) :
    Good a c (duo a c P (a+c+2) (2*a+1+j-c)) := by
  have := s.width; have := s.offset; have := s.odd; have := s.even
  obtain ⟨lo,mid,hi,b,oi,oj⟩ := u.idx
  have w : jCount a c P%2=1 := by
    apply countOdd (t:=a+i) u.j0 (by omega) (by omega) (by omega) _ (by omega)
    · intro v w m
      rw [show a+c+2+1=a+c+3 by omega] at m
      exact u.keep _ _ (.inl (.inr (.inl m)))
    intro y i' j' p; exact ⟨i',u.jmax _ ⟨i',j'⟩ p⟩
  have v : hCount a c P%2=1 := by
    apply countOdd (t:=2*a+c+1) u.h0 (by omega) (by omega) (by omega) _ (by omega)
    · intro v w m
      rw [show 2*a+1+j-c+1=2*a+2+j-c by omega] at m
      exact u.keep _ _ (.inl (.inr (.inr (.inr m))))
    intro y i' j' p; exact ⟨u.hmin _ ⟨i',j'⟩ p,j'⟩
  have q := survives (a:=a) (c:=c) (x:=a+c+2) u.h0 (by omega) (by omega)
  refine six s ⟨u.toLayer.after ((u.toFrame.stay s (by omega)).stay s (by omega)),?_,?_⟩
  · unfold duo; rw [jayStay s (by omega) (by unfold Jay; omega)]
    have m : jCount a c (cut a c P (a+c+2))+1=jCount a c P := dPop (by omega) (by omega) (by omega) u.j0
    omega
  have m : hCount a c (duo a c P (a+c+2) (2*a+1+j-c))+1=hCount a c (cut a c P (a+c+2)) :=
    dPop (by omega) (by omega) (by omega) q
  rw [highStay s (by omega) (by unfold High; omega)] at m
  omega
end
end EdgePass

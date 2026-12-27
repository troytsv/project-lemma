import GapPassWindLow
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

open DuoPass.FifthHigh
namespace Wind
variable {h v b d : Nat}


variable {F:Nat→Joint} {L L':Stage} {p q:Joint}

theorem finishQ (l:2≤i) (d:i≠3) (u:i≤x) (o:x%2=1) (v:5≤x)
    (one:F 1=behindH) (three:F 3=behindH) (hit:F i=behindH)
    (full:∀ j,2≤j→j≤x→j≠3→j≠i→F j=solid) : Trace F .fresh x:=by
  have t:Trace F .fq x:=by
    by_cases w:i=2
    · subst i
      refine pad (t:=3) (.stop ?_) (by omega) (by omega) ?_
      · intro s h _;rw [three,hit,one];exact of_decide_eq_true (jumpEnd h)
      intro j d r w;rw [full j (by omega) r (by omega) (by omega), full _ (by omega) (by omega) (by omega) (by omega)];decide
    exact slash (by omega) u o ⟨one,full _ (by omega) (by omega) (by omega) (by omega),three⟩ hit
      (by decide) (by decide) (fun j l u=>full j (by omega) u (by omega))
  cases t with
  | stop _=>omega
  | step h t=>exact Trace.step h t

theorem growPath (o:h%2=1) (e:r%2=1) (w:n%2=0) (l:h≤r) (u:r<n)
    (top:∀ j,r<j → j≤n → F j=p) (cont:(p,p,L)∈arrows L)
    (enter:r=h→Trace F L h)
    (skip:h<r→(F r,F (r-1),L')∈arrows L)
    (jump:∀ j,h<j→j<r→j%2=1→(F j,F (j-1),L')∈arrows L')
    (bottom:Trace F L' h) : Trace F L (n-1):=by
  refine pad (t:=r) ?_ (by omega) (by omega) ?_
  · by_cases t:r=h
    · rw [t];exact enter t
    exact climb (skip (by omega)) (pad bottom (by omega) (by omega)
      (fun j b c d=>jump j b (by omega) (by omega))) (by omega)
  intro j b c d;rw [top j b (by omega),top _ (by omega) (by omega)];exact cont

theorem small (h:5≤x) (o:x%2=1)
    (g:F 1=behindH ∧ F 2=solid ∧ F 3=Profile.pair ∨
       F 1=behindH ∧ F 2=first ∧ F 3=behindH ∨
       F 1=Profile.pair ∧ F 2=solid ∧ F 3=behindH)
    (full:∀ j,4≤j→j≤x→F j=solid) : Trace F .small x:=by
  refine pad (t:=3) (.stop ?_) (by omega) (by omega) ?_
  · intro s w d
    have b:=jumpEnd w
    unfold final at b
    simp [d] at b
    rcases g with g|g|g <;> rw [g.2.2,g.2.1,g.1]
    · exact b.1
    · exact b.2.1
    exact b.2.2
  intro j b e w;rw [full j (by omega) e,full _ (by omega) (by omega)];decide

#print axioms growPath
#print axioms finishQ
end Wind
end
end Screen.Coast.GapPass

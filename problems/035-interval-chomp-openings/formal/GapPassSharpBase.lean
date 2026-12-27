import GapPassSharp
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

structure EndTag (a k n : Nat) (P : Board) : Prop where
  last : P (4*a)
  miss : ¬P (3*a+k+n)
  hi : ∀ j, 1≤j → j<n → P (3*a+k+j)
  cap : ∀ j, n-1≤j → j≤n → P (3*a+j)
  slot : ¬P (3*a+(n-2))

theorem sharp (s : Bounds a c k n) (f : Room a c (3*a) P) (q0 : P (3*a))
    (q1 : ¬P (3*a+1)) (top : ∀ y, P y → y≤4*a)
    (d : Narrow.even a P) (b : EndTag a k n P)
    (v : pop (hole a P) (n+1) (k+1)=1 ∨ pop (hole a P) (n+1) (k+1)=0 ∧ edge a P (n-3)) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  refine readBoard s.toSize s.e (by omega) f q0 top (by omega) ?_
  intro m t l h g
  have bare (j) (l : 1≤j) (u : j<n) : joint a k P j ∈ bars := by
    have e : (joint a k P j).h=true:=onB.mpr (b.hi j l u)
    have w:=g j l (by omega)
    simp only [glyphs,List.mem_cons,List.not_mem_nil,or_false] at w
    rcases w with w|w|w|w <;> rw [w] at e ⊢ <;> first | contradiction | decide
  have a₀ : joint a k P n=first := by
    simp only [joint,first,Joint.mk.injEq,onB,offB]
    exact ⟨b.cap n (by omega) (by omega),f.haveAt _ (by omega) (by omega),b.miss,
      f.haveAt _ (by omega) (by omega)⟩
  have z : pop (hole a P) 1 (a+1)=1+blanks a P (3+2*m)+1+pop (hole a P) (n+1) (k+1)+1 := by
    rw [Rim.popAdd _ (j:=2) (by omega) (by omega),
        Rim.popAdd _ (l:=2) (j:=3+2*m+1) (by omega) (by omega),
        Rim.popAdd _ (l:=3+2*m+1) (j:=n+1) (by omega) (by omega),
        Rim.popAdd _ (l:=n+1) (j:=k+1) (by omega) (by omega)]
    rw [popSingle (x:=1) (by omega) (by omega) q1 (by intros;omega),
      popSingle (l:=3+2*m+1) (x:=n-2) (by omega) (by omega) b.slot (by
        intro j u w p;apply Classical.byContradiction;intro y;exact p (b.cap _ (by omega) (by omega))),
      popSingle (l:=k+1) (x:=k+n) (by omega) (by omega) (by rw [CrestPass.hole,←Nat.add_assoc];exact b.miss) (by
        intro j u w p
        by_cases e:j=a
        · exact False.elim (p (by rw [show 3*a+j=4*a by omega];exact b.last))
        obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show k≤j by omega)
        apply Classical.byContradiction;intro y
        exact p (by rw [←Nat.add_assoc];exact b.hi i (by omega) (by omega)))]
    unfold blanks;omega
  rw [onB.mpr b.last,header,show 3+2*m+3=n by omega,a₀,
    stamp (bare _ (by omega) (by omega)) (b.cap _ (by omega) (by omega)),
    stampOff (bare _ (by omega) (by omega)) (by rw [show 3+2*m+1=n-2 by omega];exact b.slot)]
  apply runEdge m (fun _ l u=>bare _ l (by omega)) q1
  unfold Narrow.even at d
  rcases v with v|⟨v,w⟩
  · rw [v] at h
    rw [show blanks a P (3+2*m)%2=0 by omega]
    left
    simp only [rim,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    have : t=15 ∨ t=16:=by omega
    rcases this with rfl|rfl <;> decide +kernel
  rw [v] at h
  simp only [rim,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  have : t=7:=by omega
  subst t
  exact .inr ⟨by decide +kernel,by omega,by rwa [show 3+2*m=n-3 by omega]⟩
#print axioms sharp
end
end Screen.Coast.GapPass

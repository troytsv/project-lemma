import EdgeEndsSingle
namespace EdgeEnds
open Interval Rim EdgePass
open Rim.EdgeFinish
noncomputable section
set_option maxHeartbeats 1000000
variable {a c x y t m : Nat} {P Q : Board} {I : Mark}

theorem Single.lastMove (s : Size a c) (w : Strips a c) (u : Single a c t P)
    (e : low a c x ∨ rim a x) (p : P x) : Good a c (duo a c P x c) := by
  have := s.width; have := s.offset; have := s.odd
  have := u.mn.1; have := u.last; have := u.odd
  have h := u.h; have o := u.o; have n := u.n; have z := u.z
  have i : c<x := by unfold low rim at e; omega
  have k : x<a-3 ∨ a≤x := by unfold low rim at e; omega
  have l : x<a+2 := by unfold low rim at e; omega
  have pc := survives (a:=a) (c:=c) (x:=x) u.pc (by omega) (by omega)
  have n1 : N c (cut a c P x)=N c P := cPop (by omega) (by omega)
  have n2 := nStep s (by omega) (by omega) pc
  have deck : Deck a c (duo a c P x c) := by
    refine ⟨floorD s u.toFloor (by omega) (by omega) k (by omega),?_⟩
    intro y b; have h := u.zone _ b.1.1; have m := b.2; unfold plain at h; unfold D at m; omega
  have mn := u.mn.after (x:=x) s (by omega) (by omega)
  have mn' := mn.after (x:=c) s (by omega) (by omega)
  have z' : Z a c (duo a c P x c)=1 := by
    apply popSingle (by omega) mn'.2.1 mn'.2.2.1
    intro y i j q
    by_cases b : y=a+2
    · exact False.elim (u.mn.2.2.2 y i (by omega) q.1.1)
    exact u.high s (by omega) j q.1.1
  have v := (u.shut.after s x).after s c
  have nn : N c (duo a c P x c)%2=0 := by unfold duo; omega
  have h1 := sameEdge (P:=cut a c P x) (x:=c) s (by omega) (by unfold rim; omega)
  have o1 : O a c (duo a c P x c)=O a c (cut a c P x) := cPop (by omega) (by omega)
  rcases e with ⟨l,r⟩|⟨l,r⟩
  · have o' : O a c (cut a c P x)+1=O a c P := dPop (by omega) l r p
    have h2 := sameEdge (P:=P) (x:=x) s (by omega) (by unfold rim; omega)
    exact eight s w ⟨v,deck,mn',by unfold duo; omega,by omega,by omega,by omega⟩
  have h2 := lessEdge s ⟨l,r⟩ p
  have o' := stayO (P:=P) (x:=x) s (by omega)
  exact w.three v deck nn (by omega) (by unfold duo; omega) (by omega)

theorem singleGood (s : Size a c) (w : Strips a c) (u : Single a c t P) : Good a c P := by
  have := s.width; have := s.offset; have := s.odd
  have := u.mn.1; have := u.last; have := u.odd
  have h := u.h; have o := u.o; have n := u.n; have z := u.z
  refine Play.all ?_ ?_
  · rintro (k|⟨_,_⟩)
    · exact k (u.quiet s)
    omega
  suffices ∀ x, P x → Return a c (fun _ => False) (cut a c P x) by
    intro x p
    rcases this x p with b|⟨y,q,g|g⟩
    · exact .exit b
    · exact False.elim g
    exact .pick q g
  intro x p
  by_cases safe : mark a c (cut a c P x)
  · exact .inl safe
  by_cases l : x≤2
  · exact u.pin s l safe
  have b := u.zone _ p; unfold plain at b
  by_cases r : x<c+1
  · by_cases e : x+a≤t
    · have j := u.e
      obtain ⟨y,i,k,q⟩ := popPoint (show pop P (a+c+2) (2*a+1)≠0 by omega)
      have := u.lo y i q
      exact .inr ⟨_,show cut a c P x y from ⟨q,by unfold D; omega⟩,
        .inr (u.fix s w (by omega) e p i k q)⟩
    have j := u.mn.after (x:=x) s (by omega) (by omega)
    have k : Z a c (cut a c P x)=1 := by
      apply popSingle (by omega) j.2.1 j.2.2.1
      intro y i m q
      have g : t≤y := Nat.le_of_not_gt fun b => u.mn.2.2.2 y i b q.1
      exact u.high s (by omega) m q.1
    have k' := nStep s (by omega) r p
    have o' : O a c (cut a c P x)=O a c P := cPop (by omega) (by omega)
    have op := u.op
    refine takeEight s w (u.shut.after s x) (u.toFloor.after s (lowerFlag s (by omega) (by omega)))
      ((u.zone.after x).enlarge (by omega)) j ?_ (by omega) (by omega) (by omega) (by omega)
    rw [sameEdge s (by omega) (by unfold rim; omega)]; exact h
  by_cases i : a-3≤x ∧ x<a
  · exact False.elim (safe (.inl (qLock s u.toFloor i.1 i.2 h)))
  by_cases j : x<a+2
  · exact .inr ⟨_,survives u.pc (by omega) (by omega),.inr
      (u.lastMove s w (by unfold low rim; omega) p)⟩
  by_cases k : x<a+c+1
  · have z1 : Z a c (cut a c P x)+1=Z a c P := dPop (by omega) (by omega) k p
    have n1 : N c (cut a c P x)=N c P := cPop (by omega) (by omega)
    exact .inl (.inr ⟨by rw [sameFlag s (by omega),u.sum]; omega,by omega⟩)
  obtain ⟨q,i,m,_⟩ := u.mn.lower s u.toFloor
  refine .inr ⟨_,survives q (by omega) (by omega),.inr ?_⟩
  change Good a c (duo a c P x (t-a))
  rw [swapped]; exact u.fix s w i (by omega) q (by omega) (by omega) p

#print axioms singleGood
end
end EdgeEnds

import NearLineMiddlePassIsleStepSpec
import NearLineMiddlePassFlexRun
import NearLineMiddleFlexCTallNear
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1800000

open Anchor.Reserve
variable {u v w q d : Nat}


theorem Flex.nearIsle (s : Size a c) (f : Flex a c i P) (short : i<a-4)
    (blank : ¬P (3*a-3)) (xy : P (3*a-2) ↔ P (3*a-1))
    (n : ¬Bad a c P) (odd : weight a c P%2=1) (z : P (3*a) → P (3*a+1)) (v : t<c-2) :
    Quiet a c P (2*a+t) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=f.odd
  by_cases b : t%2=0 ∨ P (3*a+(t-1))
  · exact f.shallow s v b
  have o : t%2=1:=by omega
  by_cases e : t<c-3
  · exact refute (f.pen s (pen s) e o blank (by omega))
  rw [show t=c-3 by omega]
  have d : ¬P (3*a+(c-4)) := fun y=>b (.inr (by rwa [show t-1=c-4 by omega]))
  rcases Flex.lastFault (P:=P) (a:=a) (t:=c-3) (n:=c-3) (w:=2) (by omega) (by omega) rfl with al|⟨w,l,h,d',q,r⟩
  case inr =>
    exact Tall.cutPair s f (by omega) (by omega) (by rwa [show c-3-1=c-4 by omega]) l h d' q r
  by_cases same:P (3*a) ↔ P (3*a+1)
  · apply refute (f.extended s (pen s) (by omega) f.roof blank xy _ d)
    have :=Tall.aligned (a:=a) (P:=P) (t:=c-3) (by omega) al (.inr same)
    rwa [show c-3-1=c-4 by omega] at this
  have g : P (3*a+1) := Classical.byContradiction (fun h=>same ⟨z,fun p=>False.elim (h p)⟩)
  have k : ¬P (3*a) := fun p=>same (iff_of_true p g)
  have cnt : pop P (3*a+1) (3*a+(c-2))%2=1 := by
    unfold weight at odd
    rw [Gap.add _ (j:=3*a+1) (by omega) (by omega),pop0 (l:=3*a) (r:=3*a+1)
      (by intro t l h;rw [show t=3*a by omega];exact k)] at odd
    omega
  rcases Flex.onset (t:=c-3) (by omega) (by omega) g al with h|⟨w,l,h,j,p,v,r⟩
  case inr =>exact False.elim (n (Flex.onsetBad s l (by omega) j p v r cnt))
  rw [show c-3-1=c-4 by omega] at h
  let Q := duo a c P (2*a+(c-3)) (a+(c-1))
  apply refute (y:=a+(c-1))
  refine ⟨survives (f.fullB _ (by omega) (by omega)) (by omega) (by omega),
    brief s (P:=Q) (duoFrame f.toFrame (by omega) (by omega)) ?_ ?_ ?_⟩
  · intro z j h;unfold Q;rw [duoEq,and_iff_right (f.fullB _ j h)];unfold D;omega
  · intro z j h;unfold Q;rw [duoEq];unfold D
    exact ⟨by rintro ⟨_,_⟩;omega,fun p=>⟨f.before s j (by omega),by omega⟩⟩
  intro x j;unfold Q;rw [duoEq];unfold D
  constructor
  · rintro ⟨p,e⟩
    have : x≠3*a := fun v=>k (v ▸ p)
    have : x≠3*a+(c-4) := fun v=>d (v ▸ p)
    omega
  intro p;exact ⟨h _ (by omega) (by omega),by omega⟩

theorem isleEarly (s : Size a c) (f : Core a c i P) (last : ¬P (3*a-1))
    (z : P (3*a)) (island : Island a c P) (low : 2≤t) (v : t<c-2) (e : t%2=0) :
    Quiet a c P (a+t) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have m : ∀ z, 2*a≤z → z<2*a+t → P z := fun _ j r=>f.before s j (by omega)
  by_cases ev:Anchor.far a c (cut a c P (a+t))%2=0
  · obtain ⟨u,d,p,h,tail⟩:=island.resolve_left (fun p=>p z)
    by_cases l:t-1≤u
    · obtain ⟨_,tr⟩:=h
      rcases tr.trim (i:=3*a+(t-1)) (by omega) (by omega) with y|⟨j,_,_,_,_,q,g,w⟩
      · exact Flex.enterCut s f last low v e ev (r:=t-1) (x:=a+(t-1)) (by omega)
          (.inl (by omega)) (.inl ⟨by omega,rfl⟩) ⟨_,y⟩ (by intros;omega)
      rw [show 3*a+(t-1)-1=3*a+(t-2) by omega] at q g
      exact Flex.enterCut s f last low v e ev (r:=t) (x:=3*a+(t-1)) (u:=t-2) (by omega)
        (.inr ⟨rfl,rfl,w⟩) (.inr ⟨by omega,by omega,by omega,g⟩) ⟨_,q⟩ (by intros;omega)
    rcases tail with h'|⟨o,d,n,w⟩
    · omega
    by_cases j:t=u+3
    · exact Flex.enterCut s f last low v e ev (r:=t) (x:=3*a+(t-1)) (u:=u) (by omega)
        (.inr ⟨rfl,rfl,by rw [show t-1=u+2 by omega];exact w⟩)
        (.inr ⟨by omega,by omega,by omega,p⟩) h
        (fun z b d g=>by rw [show z=3*a+(u+1) by omega];exact n)
    exact Flex.enterCut s f last low v e ev (r:=u+2) (x:=a+(u+2)) (u:=u) (by omega)
      (.inl (by omega)) (.inr ⟨by omega,by omega,by omega,p⟩) h
      (fun z b d g=>by rw [show z=3*a+(u+1) by omega];exact n)
  exact Fold.oddTail s f.toFrame f.fullB (m _ (by omega) (by omega)) (m _ (by omega) (by omega)) low
    (by omega) (by rw [Fold.tally s (by omega) m];omega)

end
end NearPass.Index

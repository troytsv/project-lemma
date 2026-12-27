import NearLineMiddlePassShiftEnd
namespace NearPass.Origin
open Interval NearRim Hall
noncomputable section
variable {a c x y i j l r z b t h m : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem signalCut (s : Size a c) (j : 2*a≤x) :
    Signal a c (cut a c P x) ↔ Signal a c P := by
  have := s.width;have := s.offset
  have h : ∀ i b, i<c-1 → b<i →
      (FirstB a (cut a c P x) b ↔ FirstB a P b) ∧
      U a (cut a c P x) i=U a P i ∧ H a c (cut a c P x) i=H a c P i := by
    intro i b l t
    refine ⟨?_,cPop (by omega) (by omega),cPop (by omega) (by omega)⟩
    exact ⟨fun m => ⟨m.1,m.2.1.1,fun _ r q p => m.2.2 _ r q (survives p (by omega) (by omega))⟩,
      fun m => ⟨m.1,survives m.2.1 (by omega) (by omega),fun _ r q p => m.2.2 _ r q p.1⟩⟩
  constructor
  · rintro ⟨b,i,l,t,m,o,n,r⟩
    obtain ⟨e,g,f⟩ := h i b l t
    exact ⟨b,i,l,t,e.mp m,o,by omega,by omega⟩
  rintro ⟨b,i,l,t,m,o,n,r⟩
  obtain ⟨e,g,f⟩ := h i b l t
  exact ⟨b,i,l,t,e.mpr m,o,by omega,by omega⟩

theorem more (s : Size a c) (f : AtZero a c P) (l : 2*a<x) :
    AtZero a c (cut a c P x) := by
  have := s.width
  exact ⟨f.toFrame.keep (by omega),survives f.zero (by omega) (by omega),fun p => f.last p.1,
    survives f.origin (by omega) (by omega),fun _ p=> f.bound _ p.1,fun _ p=>f.gap _ p.1⟩

theorem lastFar (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (f : AtZero a c P) (u : above a P%2=1) (v : F a c P=1)
    (e : ¬Signal a c P) (l : 2*a<x) (p : P x) : ¬Loss a c off (cut a c P x) := by
  have := s.width; have := s.offset
  have q := more s f l
  have g := offFar s q
  have k' := q.toFrame.keep (Nat.le_refl a)
  have m := (farForced s f.toFrame p (f.gap _ p l) (f.bound _ p)).1
  have cm : above a (cut a c P x)=above a P := cPop (by omega) (by omega)
  have cn : above a (duo a c P x a)+1=above a (cut a c P x) :=
    dPop (by omega) (by omega) (by omega) q.zero
  have fz : F a c (cut a c P x)+1=F a c P :=
    dPop (by omega) (f.gap _ p l) (f.bound _ p) p
  apply done q.zero
  refine (Hall.pure s ll hl k' ?_).mpr ⟨show above a (duo a c P x a)%2=0 by omega,?_⟩
  · intro i t
    by_cases j : i<2*a
    · exact j
    exact False.elim (popVoid (show F a c (cut a c P x)=0 by omega) (g _ t (by omega))
      (q.bound _ t.1) t.1)
  apply classify s ll hl k'
  · rintro i l' ⟨n,r,⟨_,b,t,m',o⟩|⟨z,_⟩⟩
    · have cnt : U a (duo a c P x a) i+1=U a (cut a c P x) i :=
        dPop (by omega) (by omega) (by omega) q.zero
      have hs : H a c (duo a c P x a) i=H a c (cut a c P x) i :=
        cPop (by omega) (by unfold k;omega)
      apply e
      exact (signalCut s (by omega : 2*a≤x)).mp
        ⟨b,i,l',t,away s m' (by omega),o,by unfold duo at cnt;omega,by rw [←hs];exact r⟩
    have := g _ z (by omega); unfold k at this;omega
  intro _ _ v'
  exact v'.middle (c-1) (by omega) (by unfold d;omega)
    (survives (survives m (by omega) (by omega)) (by omega) (by omega))

theorem readyPair (s : Size a c) (w : Ready a c P)
    (l : 2*a<x) (r : 2*a<y) (p : P x) (q : P y) (d : y≠x) :
    Ready a c (duo a c P x y) := by
  obtain ⟨f,o,e⟩ := w
  have j := f.bound _ q
  have z := survives (x:=x) (a:=a) (c:=c) q d (by omega)
  have f' := more s f l
  have cm : above a (duo a c P x y)=above a P :=
    Eq.trans (cPop (by omega) (by omega)) (cPop (by omega) (by omega))
  have e' : Signal a c (duo a c P x y) ↔ Signal a c P :=
    (signalCut s (by omega : 2*a≤y)).trans (signalCut s (by omega))
  have t : F a c (cut a c P x)+1=F a c P := dPop (by omega) (f.gap _ p l) (f.bound _ p) p
  have t' : F a c (duo a c P x y)+1=F a c (cut a c P x) := dPop (by omega) (f.gap _ q r) j z
  refine ⟨more s f' r,by omega,?_⟩
  rw [e']
  exact e.imp (fun h => ⟨by omega,h.2⟩) (fun h => ⟨by omega,h.2⟩)

end
end NearPass.Origin

import NearLineMiddlePassSignalCut
namespace NearPass.Origin
open Interval NearRim Hall
noncomputable section
variable {a c x y i j l r z b t h m : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem removeZero (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (f : AtZero a c P) (u : above a P%2=0) (w : F a c P%2=0) : ¬Loss a c off P := by
  have := s.width;have := s.offset
  have z : F a c (cut a c P (2*a))=F a c P := cPop (by omega) (by unfold k;omega)
  have d : above a (cut a c P (2*a))=above a P := cPop (by omega) (by omega)
  have g : Far a c (cut a c P (2*a)) := by
    intro i p l
    exact f.gap _ p.1 (Nat.lt_of_le_of_ne l (fun eq => p.2 (.inl eq)))
  exact done f.origin (farLoss s ll hl (f.toFrame.keep (by omega)) (fun _ p => f.bound _ p.1)
    g (by omega) (by omega) (free0 s ll hl (f.toFrame.keep (by omega))
      (survives f.zero (by omega) (by omega)) (fun p => p.2 (.inl rfl))))

theorem origin (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (v : Ready a c P) : Loss a c off P := by
  have := s.width;have := s.offset
  induction eq : count P (3*a) using Nat.strongRecOn generalizing P with
  | ind _ ih =>
    obtain ⟨f,w,e⟩ := v
    apply recursion.mpr
    refine ⟨fun h => h,?_⟩
    rintro ⟨x,p,q⟩
    by_cases j : x<a
    · apply classify s ll hl f.toFrame _ _ x j ⟨p,q⟩
      · rintro _ _ ⟨_,_,⟨_,_,_,m,o⟩|⟨_,_,_,h⟩⟩
        · exact m.2 0 (by omega) f.zero
        exact f.last h
      intro _ _ t
      obtain ⟨_,_,m,o,_⟩ := t.minOdd
      exact m.2 0 (by omega) f.zero
    have l := dropSize a c p _ (f.bound _ p)
    have follow : ∀ y, cut a c P x y → Ready a c (duo a c P x y) → False := by
      intro y m u
      have v := dropSize a c m _ (f.bound _ m.1)
      exact done m (ih _ (by omega) u rfl) q
    by_cases b : x=a
    · subst x
      rcases e with d|d
      · exact signalWin s ll f d.2 q
      exact missing s ll hl f w d.2 d.1 q
    by_cases t : x<2*a
    · have s' := keepB s f (i:=x-a) (by omega) (by omega)
      rw [show a+(x-a)=x by omega] at s'
      have cm : above a (cut a c P x)+1=above a P := dPop (by omega) (by omega) t p
      by_cases g : F a c (cut a c P x)%2=0
      · exact removeZero s ll hl s' (by omega) g q
      obtain ⟨_,_,_,y,u⟩ := findShift s s' (by omega) (by omega)
      exact follow _ y u
    by_cases g : x=2*a
    · subst x
      have cm : above a (cut a c P (2*a))=above a P := cPop (by omega) (by omega)
      refine farOdd s ll hl (f.toFrame.keep (by omega)) (by omega)
        (fun _ d => f.bound _ d.1) ?_ q
      exact fun _ d r => f.gap _ d.1 (Nat.lt_of_le_of_ne r (fun eq => d.2 (.inl eq)))
    by_cases y : ∃ i, 2*a+k a c≤i ∧ i<3*a ∧ P i ∧ i≠x
    · obtain ⟨i,d,r,z,n⟩ := y
      have d' : 2*a<i := by unfold k at d;omega
      exact follow i (survives z n (by omega)) (readyPair s ⟨f,w,e⟩ (by omega) d' p z n)
    have u : F a c P=1 := popSingle (f.gap _ p (by omega)) (f.bound _ p) p (by
      intro i l r z
      exact Classical.byContradiction (fun n => y ⟨_,l,r,z,n⟩))
    exact lastFar s ll hl f w u (e.resolve_left (by intro h;omega)).2 (by omega) p q

theorem evenOrigin (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (f : AtZero a c P) (u : above a P%2=0) : ¬Loss a c off P := by
  by_cases e : F a c P%2=0
  · exact removeZero s ll hl f u e
  obtain ⟨_,_,_,y,v⟩ := findShift s f u (by omega)
  exact done y (origin s ll hl v)

#print axioms origin
#print axioms evenOrigin

end
end NearPass.Origin

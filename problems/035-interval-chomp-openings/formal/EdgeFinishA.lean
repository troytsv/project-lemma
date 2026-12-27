import EdgeFinishMain
namespace Rim.EdgeFinish
open Interval EdgePass EdgeEnds
noncomputable section
variable {a c x y z i j : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


theorem pathGood (s : Start a c x) (v : Path a c x P) : Good a c P := by
  have b : bounded P := ⟨2*a+x,fun i p => by
    have m := v.zone s p; have := s.width; have := s.offset; omega⟩
  apply strategy _ _ b v
  intro Q h
  refine ⟨h.safe s,?_⟩
  intro y p
  rcases mainCover s h p with k|k|k
  · exact h.fixedReply s p k
  · exact h.risk s p k
  exact mainPair s h p k

theorem Endgame.path (s : Start a c x) (u : Endgame a c P) (p : P (2*a)) :
    Path a c x (duo a c P x (2*a+2)) := by
  have := s.width; have := s.offset; have := s.lt; have := s.rt; have := s.even; have := s.oddT
  have sub : ∀ i, duo a c P x (2*a+2) i → top a c x i :=
    fun _ pi => ⟨(u.shape s.toSize pi.1.1).1,pi.1.2⟩
  have keep : ∀ i, top a c x i → i≤2*a → duo a c P x (2*a+2) i := by
    intro i hi l
    have h := (Rim.shape s i).mp hi
    rw [duo_eq]
    have v : P i := by
      by_cases j : i=2*a
      · rwa [j]
      exact (u.before i (by omega)).mpr ⟨hi.1,by omega⟩
    exact ⟨v,fun m => m.elim hi.2 (by unfold D; omega)⟩
  refine ⟨floorD s.toSize (u.floor s.toSize) (by omega) (by omega) (by omega) (by omega),
    sub,fun i h => keep i (fixedOK s h) (by unfold fixed at h; omega),?_⟩
  intro i j b
  obtain ⟨pi,pj⟩ := alignOK s b
  unfold align pair Adj at b
  by_cases low : j≤2*a
  · exact iff_of_true (keep i pi (by omega)) (keep j pj low)
  by_cases e : i=2*a+1
  · have h : j=2*a+2 := by omega
    exact iff_of_false (fun v => u.alt ⟨p,e ▸ v.1.1⟩) (fun v => v.2 (.inl h.symm))
  have hp : HP a c i j := by unfold HP Adj; omega
  exact ⟨fun m => ⟨⟨(u.paired i j hp).mp m.1.1,pj.2⟩,by unfold D; omega⟩,
    fun m => ⟨⟨(u.paired i j hp).mpr m.1.1,pi.2⟩,by unfold D; omega⟩⟩

theorem Endgame.replyA (s : Size a c) (u : Endgame a c P)
    (l : 3≤x) (r : x≤c) (p : P x) (h : ¬mark a c (cut a c P x)) :
    Return a c I (cut a c P x) := by
  have := s.width; have := s.offset; have := s.even
  obtain ⟨n,o,g,_⟩ := u.data s
  have odd : x=c ∨ x%2=1 := by
    by_cases e : x=c
    · exact .inl e
    have v := mustZ s (u.floor s) n l r p h
    unfold Z at v
    rw [popAdd _ (show a+2≤a+x by omega) (show a+x≤a+c+1 by omega),
      popfull (r:=a+x) (by
        intro i w k
        exact survives (u.mid s (by omega) (by omega) (by omega)) (by omega) (by omega)),
      pop0 (l:=a+x) (by intro i w k pi; unfold cut D at pi; omega)] at v
    omega
  by_cases m : cut a c P x (2*a)
  · have lt : x<c := by unfold cut D at m; omega
    have j : Start a c x := ⟨s,l,lt,by omega⟩
    exact solved (u.link.mpr (.inl m.1)) (by unfold D; omega) (pathGood j (u.path j m.1))
  apply solved (u.floor s).three.2.1 (by unfold D; omega)
  apply finishX s (u.floor s) n o (u.mid s (by omega) (by omega) (by omega)) l r p
    (fun _ pi => (u.shape s pi).1) m _ (fun _ => g)
  unfold W
  by_cases e : x=c
  · rw [pop0 (by intro i w k pi; unfold cut D at pi; omega)]
  rw [popAdd _ (show 2*a+4-c≤2*a+1+x-c by omega) (show 2*a+1+x-c≤2*a by omega),
    pop0 (r:=2*a+1+x-c) (by intro i w k pi; unfold cut D at pi; omega),
    popfull (l:=2*a+1+x-c) (by
      intro i w k
      exact ⟨u.mid s (by omega) (by omega) (by omega),by unfold D; omega⟩)]
  omega

#print axioms Endgame.replyA

end
end Rim.EdgeFinish

import NearLineMiddleLowCTwin
namespace NearPass.LowC
open NearPass.Band
open Interval NearRim Hall Guarded
noncomputable section
variable {a c x y z i j r m b : Nat} {t l v : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


theorem clearB (s : Size a c) (hh : HallLaw a c) (u : Twin a c 2 P)
    (n : above a P%2=0) (l : 0<i) (r : i<a) (p : P (a+i))
    (g : AFree a c (duo a c P (a+i) a)) : ¬Loss a c off (cut a c P (a+i)) := by
  have := s.width; have := s.offset
  have d : above a (duo a c P (a+i) a)+2=above a P := duoCount p u.2.1
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  apply done (survives u.2.1 (by omega) (by omega))
  refine (hh.pure (duoFrame u.1 (by omega) (by omega)) ?_).mpr ⟨by omega,g⟩
  intro z q; have := twinBound s (by omega) u z q.1.1; unfold duo cut D at q; omega

theorem quietAfter (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (u : Twin a c 2 P) (_b2 : P (a+2)) (_l : 0<i)
    (low : ∀ x, 2≤x → x<c-1 → U a (duo a c P (a+i) a) x%2=1 →
      H a c (duo a c P (a+i) a) x%2=0)
    (high : ∀ y, y<c-1 → ¬HighTest a c (duo a c P (a+i) a) y) :
    AFree a c (duo a c P (a+i) a) := by
  have := s.width; have := s.offset
  apply classify s ll hl (duoFrame u.1 (by omega) (by omega)) _ high
  rintro x r ⟨o,v,⟨_,b,j,mb,t⟩|⟨m,_⟩⟩
  · have := low x (by omega) r o; omega
  exact m.2 (by unfold D; omega)

theorem minTwo (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (u : Twin a c 2 P) (b2 : P (a+2)) :
    AFree a c (duo a c P (a+1) a) := by
  have := s.width; have := s.offset
  have mn : ∀ b, MinB a (duo a c P (a+1) a) b → b%2=1 → False := by
    intro b m e
    have b' : b≠1 := fun h => m.1.1.2 (.inl (by omega))
    exact m.2 2 (by omega) ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr b2)
  apply classify s ll hl (duoFrame u.1 (by omega) (by omega))
  · rintro _ _ ⟨_,_,⟨_,b,_,m,e⟩|⟨p,_⟩⟩
    · exact mn b m e
    exact p.2 (by unfold D; omega)
  intro y _ h
  obtain ⟨b,_,m,e,_⟩ := h.minOdd; exact mn b m e

theorem emptyReply (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (u : Twin a c 2 P) (h : H a c P 2=0)
    (b2 : P (a+2)) (l : 0<i) (e : ∃ j, 3≤j ∧ j<c-2 ∧ P (a+j)) :
    AFree a c (duo a c P (a+i) a) := by
  have := s.width; have := s.offset
  by_cases v : i=1
  · subst i; exact minTwo s ll hl u b2
  apply quietAfter s ll hl u b2 l
  · intro x j _ _
    rw [show H a c (duo a c P (a+i) a) x = 0 from
      pop0 (fun _ m t q => popVoid h (by omega) t q.1.1)]
  intro y r g
  obtain ⟨b,w,m,odd,le,one⟩ := g.minOdd
  have p1 : duo a c P (a+i) a (a+1) :=
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.2.2.1
  have eq : b=1 := by
    by_cases j : 1<b
    · exact False.elim (m.2 1 j p1)
    omega
  subst b
  obtain ⟨z,low,up,p⟩ := popPoint (show pop (duo a c P (a+i) a) (a+k a c) (a+k a c+y)≠0 by
    have := g.farOdd; omega)
  have zy : z<a+k a c+2 := Nat.lt_of_not_ge (fun q => popVoid h q
    (by unfold k at up; omega) p.1.1)
  have : 1≤z-(a+k a c) := le _ (by omega) (by rwa [Nat.add_sub_of_le low])
  have eq : z=a+k a c+1 := by omega
  subst z
  have o := one (by omega) p
  obtain ⟨j,j1,j2,pj⟩ := e
  obtain ⟨t,r1,r2,q⟩ : ∃ t, 2≤t ∧ t<c-2 ∧ duo a c P (a+i) a (a+t) := by
    by_cases z : i=2
    · exact ⟨j,by omega,j2,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr pj⟩
    exact ⟨2,by omega,by omega,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr b2⟩
  have := oneAt p1 (l:=a) (r:=a+(c-1)) (by omega) (by omega) (by omega) (by omega) o q
  omega

theorem emptyTwo (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (u : Twin a c 2 P) (n : above a P%2=0) (b2 : P (a+2))
    (h : H a c P 2=0) (e : ∃ j, 3≤j ∧ j<c-2 ∧ P (a+j)) :
    Loss a c off P := by
  have := s.width; have := s.offset
  have no : ¬P (2*a-1) := popVoid h (by unfold k; omega) (by omega)
  have b := twinBound s (by omega) u
  apply recursion.mpr
  refine ⟨id,?_⟩
  rintro ⟨x,p,w⟩
  by_cases v : x<a
  · exact aQuiet s ll hl u.1 u.2.1 (fun _ _ _ g => False.elim (no g)) _ v ⟨p,w⟩
  by_cases k' : 2*a≤x
  · exact twinHigh s hh (by omega) (by omega) u n k' p w
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show a≤x by omega)
  by_cases m : i=0
  · subst i; exact pure0 s hh u.1 b n p w
  exact clearB s hh u n (by omega) (by omega) p
    (emptyReply s ll hl u h b2 (by omega) e) w

#print axioms emptyTwo

end
end NearPass.LowC

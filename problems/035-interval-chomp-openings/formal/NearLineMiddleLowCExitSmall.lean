import NearLineMiddleLowCExitStart
namespace NearPass.LowC
open NearPass.Band
open Interval NearRim Hall Guarded
noncomputable section
variable {w g h u a c x y z i j r m b : Nat} {t l v : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


theorem Start.step (s : Size a c) (u : Start a c i h P)
    (r : j+1<c-2) (o : j%2=0) (p : P (a+j)) (q : P (a+j+1)) :
    Trim a c (c-2) j (j+1) h (duo a c P (a+j) (a+j+1)) := by
  have := s.offset;have := s.width;have := u.lo;have := u.hi;have := u.lim
  have km : k a c=a+1-c := rfl
  refine ⟨(u.dock s).drop s (by omega) (by omega) (by omega) p q,
    by omega,o,by omega,by omega,by omega,u.odd,by omega,?_⟩
  intro z b
  by_cases d : z<3*a
  · rw [pairShape s (by omega) b d,u.q _ b];omega
  exact iff_of_false (fun t => d (u.bound s z t.1.1)) (by omega)

theorem Start.small (s : Size a c) (u : Start a c (c-3) h P) (b : h≤c-4)
    (l : a+(c-2)≤x) (r : x<2*a) (p : P x) :
    Trim a c (c-4) (c-4) (c-3) 1 (duo a c P x (a+(c-4))) := by
  have := s.offset;have := s.width;have := s.even;have := (u.dock s).n
  have km : k a c=a+1-c := rfl
  let Q := duo a c P x (a+(c-4))
  change Trim a c (c-4) (c-4) (c-3) 1 Q
  have q := (u.b (a+(c-4)) (by omega) (by omega)).mpr (by omega)
  have n : above a Q+2=above a P := duoCount p q (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) c
  have lo (z : Nat) (b : a≤z) (r : z<2*a) : Q z ↔ z≠2*a-1 ∧ z≠x ∧ z≠a+(c-4) := by
    unfold Q;rw [duoBefore (by omega) (by omega),u.b _ b r]
  refine ⟨⟨duoFrame u.toFrame (by omega) (by omega),.inr rfl,by omega,
    fun t => (u.dock s).last t.1.1,?_,?_,?_,.inr ⟨rfl,fun t => t.2 (.inl rfl),
      (lo _ (by omega) (by omega)).mpr (by omega)⟩⟩,
    by omega,by omega,by omega,by omega,by omega,rfl,by omega,?_⟩
  · intro z b h e;rw [lo _ b (by omega),lo _ (by omega) (by omega)];omega
  · by_cases t : x=a+c
    · exact ⟨c-1,by omega,by omega,(lo _ (by omega) (by omega)).mpr (by omega)⟩
    exact ⟨c,by omega,by omega,(lo _ (by omega) (by omega)).mpr (by omega)⟩
  · rw [lo _ (by omega) (by omega),lo _ (by omega) (by omega)];omega
  intro z e; unfold Q;rw [duoEq,u.q _ e];unfold D;omega

theorem startGood (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (pr : ProtectedLaw a c) (tw : TwoRowsLaw a c)
    (u : Start a c i h P) (small : i=c-3 → h≤c-4) : Loss a c off P := by
  have := s.width;have := s.offset;have := u.lo;have := u.lim
  have km : k a c=a+1-c := rfl
  apply recursion.mpr
  refine ⟨id,?_⟩
  rintro ⟨x,p,r⟩
  by_cases a' : x<a
  · exact (u.dock s).free s ll hl x a' ⟨p,r⟩
  by_cases high : 2*a≤x
  · exact u.cAnswer s tw high p r
  by_cases b : x<a+(c-2)
  · rcases lowBPair (I:=Trims a c (c-2) h) s (u.dock s) (by omega) b p
      (fun j l e v w => ⟨_,_,u.step s l e v w⟩) with n | ⟨y,q,_,_,t⟩
    · exact n r
    exact done q (trimGood s ll hl pr tw t) r
  by_cases d : i=c-3
  · subst i
    have q := (u.b (a+(c-4)) (by omega) (by omega)).mpr (by omega)
    exact done (survives q (by omega) (by omega))
      (trimGood s ll hl pr tw (u.small s (small rfl) (by omega) (by omega) p)) r
  exact (u.dock s).high (v:=c-2) s pr (by omega) (by omega) (by have := s.even;omega)
    (fun z b h => (u.q _ b).mpr (by omega))
    (by intro z p r; have := (u.q _ (by omega)).mp p;omega)
    (by omega) (by omega) (by omega) p r

#print axioms startGood

end
end NearPass.LowC

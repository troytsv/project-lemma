import NearLineMiddleHallMate
namespace NearPass.Hall
open Interval NearRim
noncomputable section
variable {a c x y z i j r m b : Nat} {P Q : Board}

set_option maxHeartbeats 1000000


theorem zeroOdd (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (u : Even a c P) : ¬Loss a c off (cut a c P a) := by
  have := s.width
  apply farOdd s ll hl (u.toFrame.keep (by omega)) (bOdd u (by omega) (by omega) u.zero)
    (fun _ h => u.bound _ h.1)
  intro i p l
  have := ((bMove s (by omega) (by omega) l (u.bound _ p.1)).mp p).2
  omega

theorem afterMate (s : Size a c) (l : m≤c-2)
    (h : HallMate a m P) (j : a≤x) (r : x<2*a) (k' : i≤m) :
    HallMate a i (cut a c P x) := by
  have := s.width; have := s.offset
  apply subsetMate h (fun _ _ t => t.1) _ k'
  intro y v p z d q
  have t := ((bMove s j r (by omega) (by omega)).mp p).2
  unfold k at t
  exact survives q (by omega) (by omega)

def Band (a c m : Nat) (P : Board) :=
  Even a c P ∧ HallMate a m P ∧
    ∀ z, P z → 2*a≤z → z<2*a+m ∨ 2*a+k a c+m≤z

theorem band (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (l : m≤c-2) (v : Band a c m P) : Loss a c off P := by
  apply defend s ll hl _ v
  rintro Q ⟨u,h,g⟩
  refine ⟨u,?_⟩
  intro x j p
  by_cases r : x<2*a
  · left
    by_cases b : x=a
    · subst x; exact zeroOdd s ll hl u
    let t := min m (x-a)
    have w : t≤m := Nat.min_le_left _ _
    apply splitOdd (m:=t) s ll hl (u.toRows.keep (by omega)) (bOdd u j r p)
      (by omega) (afterMate s l h j r w)
    intro i q n
    have := g i q.1 n
    have := ((bMove s j r n (u.bound _ q.1)).mp q).2
    unfold t; omega
  obtain ⟨y,k',q,ne,hm⟩ := partner s u l h (by omega) p
  exact usePair u (by omega) k' q ne ⟨evenPair u (by omega) k' p q ne,hm,fun _ t => g _ t.1.1⟩

end
end NearPass.Hall

namespace NearPass
open Interval NearRim
theorem bandOneLaw {a c : Nat} (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) :
    BandOneLaw a c := by
  intro y P f l r g h t m
  have := s.width; have := s.offset; have := s.odd
  have b : above a P+1=2*a-a := by
    apply cutCount (x:=a+y) (by omega) (by omega)
    intro z i j
    rw [show z=a+(z-a) by omega,g _ (by omega)]; omega
  have u : Hall.Rows a c P := by
    refine ⟨f,?_,(g 0 (by omega)).mpr (by omega),?_⟩
    · intro z p; by_cases v : z<2*a
      · omega
      have := h _ p (by omega); omega
    intro p
    have v := h _ p (by omega); unfold k at v; omega
  exact Hall.band s ll hl r ⟨⟨u,by omega,t⟩,m,
    fun _ p v => (h _ p v).imp And.right And.left⟩

#print axioms bandOneLaw
end NearPass

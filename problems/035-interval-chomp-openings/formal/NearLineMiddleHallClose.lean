import NearLineMiddleHallOne
namespace NearPass.Hall
open Interval NearRim
noncomputable section
variable {a c x y z i j r m b : Nat} {P Q : Board}

set_option maxHeartbeats 1000000


theorem Odd.trim (s : Size a c) (h : m≤c-2) (u : Odd a c m P)
    (l : 2*a+k a c≤z) (p : P z) (w : pop P (2*a) z%2=0) :
    Answer a c (Stable a c m) P := by
  have := s.width; have := s.offset
  have hi := u.bound _ p
  have f : P (z-a) := by
    rw [show z-a=a+(z-2*a) by omega]
    apply forced s u.toFrame p (by omega) hi (by omega)
    unfold k; omega
  apply u.restore s h (by omega) (by omega) f
  unfold T
  have n : pop (cut a c P (z-a)) (2*a) z=pop P (2*a) z := cPop (by omega) (by omega)
  rw [Gap.add _ (j:=z) (by omega) (by omega),n,
    pop0 (l:=z) (by
      intro i v r q
      have d := ((bMove s (by omega) (by omega) (by omega) (by omega)).mp q).2
      unfold k at l d; omega)]
  omega

theorem Odd.finish (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (h : m≤c-2) (u : Odd a c m P) : Answer a c (Stable a c m) P := by
  by_cases g : F a c P=0
  · exact .inl (nearOdd s ll hl u.toFrame u.unpaired u.gap
      (fun i p => Nat.lt_of_not_ge (fun v => popVoid g v (u.bound _ p) p)))
  obtain ⟨z,l,r,p,mx⟩ := maxPoint g
  have t : T a P a=pop P (2*a) z+1 := by
    unfold T
    rw [Gap.add _ (j:=z) (by omega) (by omega),
      popSingle (l:=z) (by omega) (by omega) p (by
        intro i v w pi; exact Nat.le_antisymm (Nat.le_of_not_lt (fun b => mx _ b (by omega) pi)) v)]
  by_cases j : pop P (2*a) z%2=0
  · exact u.trim s h l p j
  by_cases k' : pop P (2*a+k a c) z=0
  · apply u.one s ll hl h l p _ (by omega)
    intro i pi v
    by_cases b : i<z
    · exact False.elim (popVoid k' v b pi)
    exact Nat.le_antisymm (Nat.le_of_not_lt (fun b => mx _ b (u.bound _ pi) pi)) (by omega)
  obtain ⟨y,v,w,q,mm⟩ := maxPoint k'
  have s1 : pop P y z=1 :=
    popSingle (by omega) w q (fun i j r pi => Nat.le_antisymm (Nat.le_of_not_lt (fun t => mm _ t r pi)) j)
  rw [Gap.add _ (j:=y) (by omega) (by omega),s1] at j
  exact u.trim s h v q (by omega)

theorem stable (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (h : m≤c-2) (v : Stable a c m P) : Loss a c off P := by
  have := s.width; have := s.offset
  apply defend s ll hl _ v
  rintro Q ⟨u,g,t,w⟩
  refine ⟨u,?_⟩
  intro x j p
  by_cases r : x<2*a
  · by_cases b : x=a
    · subst x; exact .inl (zeroOdd s ll hl u)
    by_cases hi : a+k a c≤x
    · exact Odd.finish s ll hl h ⟨u.toRows.keep (by omega), bOdd u j r p,
        fun i d => survives (g i d) (by omega) (by omega),
        afterMate s h t j r (by omega),fun _ q => w _ q.1⟩
    by_cases y : x-a≤m
    · left
      apply splitOdd s ll hl (u.toRows.keep (by omega)) (bOdd u j r p)
        (Nat.le_trans y h) (afterMate s h t j r y)
      intro i q n
      have := ((bMove s j r n (u.bound _ q.1)).mp q).2
      omega
    left
    apply nearOdd s ll hl (u.toFrame.keep j) (bOdd u j r p) (fun q => u.gap q.1)
    intro i q
    by_cases k' : i<2*a
    · omega
    have := ((bMove s j r (by omega) (u.bound _ q.1)).mp q).2
    have := w i q.1; omega
  obtain ⟨y,h',q,ne,hm⟩ := partner s u h t (by omega) p
  refine usePair u (by omega) h' q ne ⟨evenPair u (by omega) h' p q ne,?_,hm,fun _ z => w _ z.1.1⟩
  intro i le
  unfold k at le
  exact (duo_eq ..).mpr ⟨g i le,by unfold Gone D; omega⟩

end
end NearPass.Hall

namespace NearPass
open Interval NearRim
theorem hallLaw {a c : Nat} (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) : HallLaw a c := by
  refine ⟨fun f v => Hall.pure s ll hl f v, fun f => Hall.near s ll hl f,?_⟩
  intro m P f l w g gap n o t
  have := s.width; have := s.offset
  have u : Hall.Rows a c P :=
    ⟨f,fun i p => by have v := w i p; unfold k at v; omega,g 0 (by unfold k; omega),gap⟩
  exact Hall.stable s ll hl l ⟨⟨u,n,o⟩,g,t,w⟩

#print axioms hallLaw
end NearPass


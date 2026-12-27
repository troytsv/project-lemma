import NearLineMiddleLowCExitSpec
import NearLineMiddleLowCBasic
namespace NearPass.LowC
open NearPass.Band
open Interval NearRim Hall Guarded
noncomputable section
variable {w g h u a c x y z i j r m b : Nat} {t l v : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


structure Dock (a c w : Nat) (P : Board) : Prop extends Frame a c P where
  size : w=c-2 ∨ w=c-4
  n : above a P%2=0
  last : ¬P (2*a-1)
  pair : pairs P a (a+w)
  mid : ∃ i, c-1≤i ∧ i≤c ∧ P (a+i)
  stock : P (a+(c-1)) ∨ P (a+k a c)
  guard : (w=c-2 ∧ P (a+w)) ∨ (w=c-4 ∧ ¬P (a+w) ∧ P (a+(w+1)))

theorem Dock.free (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (v : Dock a c w P) : AFree a c P := by
  have := s.offset;have := s.width;have := s.even
  have := v.size
  apply classify s ll hl v.toFrame
  · rintro x l ⟨_,j,⟨_,b,u,⟨p,g⟩,o⟩|⟨_,_,_,last⟩⟩
    · by_cases h : b<w
      · have k := (v.pair (a+(b-1)) (by omega) (by omega) (by omega)).mpr
          (by rwa [show a+(b-1)+1=a+b by omega])
        exact g (b-1) (by omega) k
      have e : x=c-2 := by omega
      subst x
      unfold H k at j
      rw [pop0 (by intro z b r p;exact v.last ((show z=2*a-1 by omega) ▸ p))] at j
      omega
    exact v.last last
  intro r _ t
  rcases v.stock with p|p
  · exact t.middle (c-1) (by omega) (by unfold d;omega) p
  exact t.blocksK p

theorem Dock.preserve (s : Size a c) (v : Dock a c w P) (f : Frame a c Q)
    (same : ∀ z, a≤z → z<2*a → (Q z ↔ P z)) : Dock a c w Q := by
  have := s.width;have := s.offset;have := s.even;have := v.size
  have e : above a Q=above a P := popEq same
  refine ⟨f,v.size,e.symm ▸ v.n,fun t => v.last ((same _ (by omega) (by omega)).mp t),
    v.pair.byEq (by omega) (fun z l r => same z l (by omega)),?_,?_,?_⟩
  · obtain ⟨i,b,h,p⟩ := v.mid; exact ⟨i,b,h,(same _ (by omega) (by omega)).mpr p⟩
  · have ke : k a c=a+1-c := rfl
    rw [same _ (by omega) (by omega), same _ (by omega) (by omega)]
    exact v.stock
  rw [same _ (by omega) (by omega), same _ (by omega) (by omega)];exact v.guard

theorem Dock.drop (s : Size a c) (v : Dock a c w P)
    (b : a≤x) (r : x+1<a+w) (e : x%2=a%2) (p : P x) (q : P (x+1)) :
    Dock a c w (duo a c P x (x+1)) := by
  have := s.width;have := s.offset;have := s.even;have := v.size;have := v.n
  have n : above a (duo a c P x (x+1))+2=above a P := duoCount p q (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) c
  have d (z : Nat) (l : a+w≤z) (r : z<2*a) : duo a c P x (x+1) z ↔ P z :=
    duoSame (by omega) (by omega) (by omega) (by omega)
  refine ⟨duoFrame v.toFrame b (by omega),v.size,by omega,fun t => v.last t.1.1,
    v.pair.drop (by omega) (fun z _ h => duoBefore (by omega) (by omega)) e,?_,?_,?_⟩
  · obtain ⟨i,b,h,p⟩ := v.mid;exact ⟨i,b,h,(d _ (by omega) (by omega)).mpr p⟩
  · have ke : k a c=a+1-c := rfl
    rw [d _ (by omega) (by omega), d _ (by omega) (by omega)]
    exact v.stock
  rw [d _ (by omega) (by omega), d _ (by omega) (by omega)];exact v.guard

theorem Dock.choiceB (s : Size a c) (v : Dock a c w P)
    (l : a+w≤x) :
    ∃ y, P y ∧ a+w≤y ∧ y<2*a ∧ y≠x ∧ (w=c-4 → x=a+(w+1) ∨ y=a+(w+1)) ∧
      (w=c-2 → x=a+w ∨ y=a+w) := by
  have := s.width;have := s.offset
  obtain ⟨i,b,h,q⟩ := v.mid
  rcases v.guard with ⟨g,t⟩|⟨g,k,t⟩
  · by_cases d : x=a+w
    · exact ⟨_,q,by omega⟩
    exact ⟨_,t,by omega⟩
  by_cases d : x=a+(w+1)
  · exact ⟨_,q,by omega⟩
  exact ⟨_,t,by omega⟩

end
end NearPass.LowC

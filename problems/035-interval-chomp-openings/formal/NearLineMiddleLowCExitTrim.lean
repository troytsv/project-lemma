import NearLineMiddleLowCExitCut
namespace NearPass.LowC
open NearPass.Band
open Interval NearRim Hall Guarded
noncomputable section
variable {w g h u a c x y z i j r m b : Nat} {t l v : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


theorem lowBPair {I : Mark} (s : Size a c) (u : Dock a c w P)
    (l : a≤x) (r : x<a+w) (p : P x)
    (step : ∀ i, i+1<w → i%2=0 → P (a+i) → P (a+i+1) →
      I (duo a c P (a+i) (a+i+1))) : Answer a c I (cut a c P x) := by
  have := s.width;have := s.offset;have := s.even;have := u.size
  obtain ⟨z,b,h,e,t,q,g⟩ := u.pair.mate p l r (by omega)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le b
  have v := step i (by omega) (by omega) t q
  rcases g with rfl|rfl
  · exact .inr ⟨_,survives q (by omega) (by omega),v⟩
  refine .inr ⟨_,survives t (by omega) (by omega),?_⟩
  change I (duo a c P (a+i+1) (a+i))
  rw [swapped];exact v

theorem pairShape (s : Size a c) (h : i+1≤c-2) (b : 2*a≤z) (r : z<3*a) :
    duo a c P (a+i) (a+i+1) z ↔ P z ∧ (z<2*a+i ∨ 2*a+k a c+(i+1)≤z) := by
  have := s.width;have := s.offset
  rw [duoEq];apply and_congr_right;intro _;unfold D k;omega

theorem Trim.step (s : Size a c) (u : Trim a c w v g h P)
    (l : i+1<w) (o : i%2=0) (p : P (a+i)) (q : P (a+i+1)) :
    Trims a c w h (duo a c P (a+i) (a+i+1)) := by
  have := s.width;have := s.offset;have := u.dock.size;have := u.le;have := u.lim
  have := u.od;have := u.ev;have := u.sep;have km : k a c=a+1-c := rfl
  refine ⟨min v i,max g (i+1), u.dock.drop s (by omega) (by omega) (by omega) p q,
    by omega,by omega,by omega,by omega,u.lim,u.top,fun e => by have := u.void e;omega,?_⟩
  intro z b
  by_cases d : z<3*a
  · rw [pairShape s (by omega) b d,u.shape _ b];omega
  exact iff_of_false (fun t => d (u.bound s z t.1.1)) (by omega)

theorem trimGood (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (pr : ProtectedLaw a c) (tw : TwoRowsLaw a c) (u : Trim a c w v g h P) :
    Loss a c off P := by
  have := s.width;have := s.offset
  refine inductionOnBoard (Trims a c w h) ?_ ⟨v,g,u⟩
  rintro Q ⟨r,y,t⟩
  have := t.dock.size;have := t.le;have := t.lim
  refine ⟨fun z p => by have := t.bound s z p;omega,t.dock.free s ll hl,?_⟩
  intro x l p
  by_cases d : r=0
  · have v : OnlyFar a c w Q := ⟨t.dock,t.bound s,fun z p b => by
      have := (t.shape _ b).mp p;omega,t.even s⟩
    exact .inl (fun n => done p n (onlyFar s ll hl v))
  by_cases b : 2*a≤x
  · exact .inl (t.cAnswer s tw (by omega) b p)
  by_cases v : x<a+w
  · exact lowBPair s t.dock l v p (fun _ l e p q => t.step s l e p q)
  refine .inl (t.dock.high s pr (by omega) t.le t.ev
    (fun z b e => (t.shape z b).mpr (.inl e)) ?_ ?_ (by omega) (by omega) p)
  · intro z p r;have := (t.shape _ (by omega)).mp p;omega
  intro e z p r;have := (t.shape _ (by omega)).mp p;have := t.void e;omega

#print axioms trimGood

end
end NearPass.LowC

import NearLineMiddleLowCExitDock
namespace NearPass.LowC
open NearPass.Band
open Interval NearRim Hall Guarded
noncomputable section
variable {w g h u a c x y z i j r m b : Nat} {t l v : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


theorem Dock.high (s : Size a c) (pr : ProtectedLaw a c) (u : Dock a c w P)
    (b : 0<v) (r : v≤w) (e : v%2=0)
    (lo : ∀ z, 2*a≤z → z<2*a+v → P z)
    (hi : ∀ z, P z → 2*a+v≤z → 2*a+k a c≤z ∧ z<2*a+k a c+w ∨
      2*a+w≤z ∧ z<2*a+k a c)
    (extra : w=c-4 → ∀ z, P z → 2*a+v≤z → False)
    (l : a+w≤x) (h : x<2*a) (p : P x) : ¬Loss a c off (cut a c P x) := by
  have := s.width;have := s.offset; have := s.even;have := u.n;have := u.size
  have km : k a c=a+1-c := rfl
  obtain ⟨y,q,j,t,d,m,n⟩ := u.choiceB s l
  let Q := duo a c P x y
  have cq (z : Nat) (a' : 2*a≤z) : Q z ↔ z<2*a+v := by
    refine ⟨fun h => ?_,fun h => (duoSame (by omega) (by omega) (by omega) (by omega)).mpr
      (lo z a' h)⟩
    by_cases j' : z<2*a+v
    · exact j'
    have t' := hi z h.1.1 (by omega)
    have eq : w=c-2 := by
      by_cases v' : w=c-4
      · exact False.elim (extra v' _ h.1.1 (by omega))
      omega
    have := n eq;unfold Q duo cut D at h;omega
  have g : above a Q+2=above a P := duoCount p q (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) c
  apply done (survives q d (by omega))
  refine pr.even (P:=Q) (duoFrame u.toFrame (by omega) (by omega)) ?_ b (by omega) e
    (fun z h => (cq _ (by omega)).mpr (by omega)) (fun t => by have := (cq _ (by omega)).mp t;omega)
    ?_ (by omega) (fun t => False.elim (u.last t.1.1)) ⟨fun i => i-1,?_⟩
  · intro z t;by_cases j : 2*a≤z
    · have := (cq _ j).mp t;omega
    omega
  · unfold T;rw [Gap.add _ (j:=2*a+v) (by omega) (by omega),
      popfull (r:=2*a+v) (by intro z b h; exact (cq z b).mpr h),
      pop0 (l:=2*a+v) (by intro z l r p;have := (cq _ (by omega)).mp p;omega)]
    omega
  dsimp only
  intro i low cap p' o
  have z : i<w := by
    by_cases t : i<w
    · exact t
    have := m (by omega)
    unfold Q duo cut D at p'; omega
  have a' := (u.pair (a+(i-1)) (by omega) (by omega) (by omega)).mpr
    (by rw [show a+(i-1)+1=a+i by omega];exact p'.1.1)
  exact ⟨by omega,by omega,by omega,(duoSame (by omega) (by omega)
    (by omega) (by omega)).mpr a',by intros;omega⟩

structure OnlyFar (a c w : Nat) (P : Board) : Prop where
  dock : Dock a c w P
  bound : ∀ z, P z → z<3*a
  far : Far a c P
  even : T a P a%2=0

theorem onlyFar (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (u : OnlyFar a c w P) : Loss a c off P := by
  refine inductionOnBoard (OnlyFar a c w) ?_ u
  intro Q f
  refine ⟨fun z p => by have := f.bound _ p;omega,f.dock.free s ll hl,?_⟩
  intro x l p
  have h := f.bound _ p
  by_cases b : x<2*a
  · have n : above a (cut a c Q x)+1=above a Q := dPop (by omega) (by omega) (by omega) p
    have := f.dock.n
    exact .inl (farOdd s ll hl (f.dock.toFrame.keep l) (by omega)
      (fun z p => f.bound z p.1) (fun z p => f.far z p.1))
  obtain ⟨y,j,r,q,d⟩ := popOther (by omega) (by omega) p f.even
  have o : T a (duo a c Q x y) a+2=T a Q a := duoCount p q (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := f.even
  exact .inr ⟨_,survives q d (by omega),show OnlyFar a c w (duo a c Q x y) from
    ⟨f.dock.preserve s (duoFrame f.dock.toFrame l (by omega))
      (fun z _ r => duoSame (by omega) (by omega) (by omega) (by omega)),
      fun z p => f.bound z p.1.1,fun z p => f.far z p.1.1,by omega⟩⟩

#print axioms onlyFar

end
end NearPass.LowC

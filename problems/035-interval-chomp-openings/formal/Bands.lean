import ArchEnd
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}

def wall (a m : Nat) := 2*a+m-3
def Ready (a c m : Nat) (P : Board) := Front a c allPts (wall a m) P

theorem Ready.get (h : Ready a c m P) (i : x<2*a+m-3) : P x :=
  h.2.1 _ i trivial

theorem readyClosed (h : Ready a c m P) : ∀ y, P y → ∀ x, D a c x y → P x :=
  fun y p x d => h.2.2 y p x trivial d

structure Bar (a c r m i : Nat) (P : Board) : Prop extends Ridge a c r m P where
  d : i%2=1
  b : i+3≤m
  na : bot a P%2=1
  allL : ∀ j, j<r → (T a P j ↔ j<i)
  allR : ∀ j, r≤j → j<a → (T a P j ↔ r+i≤j)
  allC : ∀ j, top a P j ↔ j<i
  mid : P (m-1)

theorem Bar.nb (s : Bar a c r m i P) : low a r P=i := by
  have := s.b
  have := s.away
  unfold low
  rw [Gap.add _ (j:=i) (by omega) (by omega),popfull (l:=0) (r:=i)
    (fun j _ h => (s.allL _ (by omega)).mpr h),pop0 (l:=i) (r:=r) (by
      intro j l u t; have := (s.allL _ u).mp t; omega)]
  omega

theorem Bar.nh (s : Bar a c r m i P) : high a r P=m-i := by
  have := s.b
  have := s.length
  unfold high
  rw [Gap.add _ (j:=r+i) (by omega) (by omega),pop0 (l:=r) (r:=r+i) (by
      intro j l u t; have := (s.allR _ l (by omega)).mp t; omega),
    popfull (l:=r+i) (r:=a) (fun j l h => (s.allR _ (by omega) h).mpr l)]
  omega

theorem Bar.nc (s : Bar a c r m i P) : num a P=i := by
  have := s.b
  have := s.length
  unfold num
  rw [Gap.add _ (j:=i) (by omega) (by omega),popfull (l:=0) (r:=i)
    (fun j _ h => (s.allC _).mpr h),pop0 (l:=i) (r:=a) (by
      intro j l u t; have := (s.allC _).mp t; omega)]
  omega

theorem Bar.endA (s : Bar a c r m i P) :
    Loss a c off (cut a c P (m-1)) := by
  have := s.away
  have := s.length
  have := s.cm
  have := s.size
  have := s.d
  have := s.b
  have := s.nb
  have := s.na
  have := s.nc
  have := bd (a:=a) (by omega) s.mid c
  have l : low a r (cut a c P (m-1))=low a r P := by
    apply popEq; intro j _ d; rw [hitLow s.toRange (by omega) d]
    exact ⟨fun h => h.1,fun h => ⟨h,by have := (s.allL _ d).mp h; omega⟩⟩
  have cc (j) : top a (cut a c P (m-1)) j ↔ top a P j := by
    refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
    have := (s.allC _).mp h
    unfold D; omega
  have t : num a (cut a c P (m-1))=num a P := popEq (fun j _ _ => cc j)
  have f : Fork a c r m (cut a c P (m-1)) := by
    refine ⟨s.stay _,⟨s.firstB,by unfold D; omega⟩,fun i d p => s.lowEnd _ d p.1,
       ⟨(s.allR _ (by omega) (by omega)).mpr (by omega),by unfold D; omega⟩,?_⟩
    intro j k e q
    have u := q.2; unfold D at u; omega
  exact star ⟨f,by omega,by omega,(cc 0).mpr ((s.allC _).mpr (by omega)),by omega⟩

theorem Bar.endC (s : Bar a c r m i P) (j) (k : j<i) :
    Loss a c off (cut a c P (2*a+j)) := by
  have := s.length
  have := s.d
  have := s.b
  have := s.em
  have := s.nb
  have := s.na
  have := s.nc
  have := s.nh
  have := numCut s.toCeiling ((s.allC _).mpr k)
  obtain ⟨e,t⟩ := keepAB a c j P
  have q := s.sub (s.stay (2*a+j)) (fun _ h => h.1) ((t _ (by omega)).mpr s.firstB)
  have d : low a r (cut a c P (2*a+j))=low a r P := popEq (fun _ _ u => t _ (by omega))
  have g : high a r (cut a c P (2*a+j))=high a r P := popEq (fun _ _ u => t _ u)
  exact arch ⟨q,by omega,by omega,by omega,by omega,
    fun _ _ => (t _ (by omega)).mpr ((s.allR _ (by omega) (by omega)).mpr (by omega))⟩

theorem Params.a0 (s : Params a c r m) : a%2=0 := by
  have := s.length
  have := s.em
  have := s.even
  omega

theorem bcount (s : Params a c r m) (h : Ready a c m P) : bot a P=a := by
  have := s.size
  rw [bot,popfull (by intro j _ u; exact h.get (by omega)),Nat.sub_zero]

theorem arc (s : Params a c r m) (h : Ready a c m P) (d : i%2=1) (l : i+3≤m) :
    Bar a c r m i (cut a c P i) := by
  have := s.a0
  have := s.away
  have := s.length
  have := s.cm
  have := s.size
  have := bcount s h
  have := bd (a:=a) (x:=i) (by omega) (h.get (by omega)) c
  have mc (t) (u : t<a) : T a (cut a c P i) t ↔ t<i ∨ i+r≤t := by
    have p : P (a+t) := h.get (by omega)
    unfold T cut
    rw [s.compare (by omega) u,and_iff_right p]; omega
  have cc (t) : top a (cut a c P i) t ↔ t<i := by
    constructor
    · intro p; have := p.2; unfold D at this; omega
    · intro q; exact ⟨h.get (by omega),by unfold D; omega⟩
  have z : Ceiling a c r m (cut a c P i) := by
    refine ⟨s,fun t q => ?_,?_⟩
    · have := q.2; unfold D at this; omega
    exact fun y p x d => ⟨readyClosed h y p.1 x d,fun w => p.2 (D.trans w d)⟩
  have g : Roof a c r m (cut a c P i) := ⟨z,fun j p => by have := (cc _).mp p; omega⟩
  have ll (t) (u : t<r) : T a (cut a c P i) t ↔ t<i := by rw [mc _ (by omega)]; omega
  have rr (t) (w : r≤t) (u : t<a) : T a (cut a c P i) t ↔ r+i≤t := by rw [mc _ u]; omega
  have f : Ridge a c r m (cut a c P i) := by
    refine ⟨g,?_,(ll _ (by omega)).mpr (by omega),?_⟩
    · intro t u p j d e q; have := (ll _ u).mp p; have := (rr _ d e).mp q; omega
    · intro t u p; have := (ll _ u).mp p; omega
  exact ⟨f,d,l,by omega,ll,rr,cc,⟨h.get (by omega),by unfold D; omega⟩⟩
end
end Layers

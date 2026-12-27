import NearLineMiddlePassSignal
namespace NearPass.Origin
open Interval NearRim Hall
noncomputable section
variable {a c x y i j l r z b t h m : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


def Shift (a c : Nat) (P : Board) :=
  ∃ i, 0<i ∧ i<a ∧ P (a+i) ∧ Ready a c (cut a c P (a+i))

theorem keepB (s : Size a c) (f : AtZero a c P) (l : 0<i) (r : i<a) :
    AtZero a c (cut a c P (a+i)) := by
  have := s.width
  exact ⟨f.toFrame.keep (by omega),survives f.zero (by omega) (by omega),fun p=> f.last p.1,
    survives f.origin (by omega) (by omega),fun _ p => f.bound _ p.1,fun _ p => f.gap _ p.1⟩

theorem shift (s : Size a c) (f : AtZero a c P) (u : above a P%2=0)
    (l : 0<i) (r : i<a) (p : P (a+i))
    (h : let Q := cut a c P (a+i)
         F a c Q%2=0 ∧ Signal a c Q ∨ F a c Q%2=1 ∧ ¬Signal a c Q) :
    Shift a c P := by
  have d : above a (cut a c P (a+i))+1=above a P := dPop (by omega) (by omega) (by omega) p
  exact ⟨i,l,r,p,keepB s f l r,by omega,h⟩

theorem prefix2 (s : Size a c) (f : AtZero a c P) (m : FirstB a P b) (l : b<c-1) :
    U a P (b+1)=2 := by
  have := s.width; have := s.offset; have := m.1
  have eq : U a (cut a c P a) (b+1)+1=U a P (b+1) := dPop (by omega) (by omega) (by omega) f.zero
  rw [leastU (bCut s m l)] at eq
  exact eq.symm

theorem chosenB (s : Size a c) (f : AtZero a c P) (w : F a c P%2=1) :
    ∃ b, b≤c-1 ∧ FirstB a P b := by
  have := s.width;have := s.offset
  obtain ⟨z,j,r,p⟩ := popPoint (show F a c P≠0 by omega)
  have q := (farForced s f.toFrame p j r).1
  have nz : pop P (a+1) (a+c)≠0 := fun h => popVoid h (by omega) (by omega) q
  obtain ⟨x,l,t,v,m⟩ := popMin nz
  rw [show x=a+(x-a) by omega] at v
  exact ⟨x-a,by omega,by omega,v,fun i u h => m _ (by omega) (by omega)⟩

theorem shorten (s : Size a c) (r : t<c-1) :
    F a c (cut a c P (a+(k a c+t)))=pop P (2*a+k a c) (2*a+k a c+t) := by
  have := s.width;have := s.offset
  have m : c-1<k a c := by unfold k; omega
  have h : 2*a+k a c+t<3*a := by unfold k; omega
  have l : 3*a≤2*a+k a c+k a c := by unfold k; omega
  unfold F
  rw [Gap.add _ (j:=2*a+k a c+t) (by omega) (by omega),
    pop0 (l:=2*a+k a c+t) (by
      intro i j z p
      have := ((bMove s (by omega) (by omega) (by omega) z).mp p).2; omega),Nat.add_zero]
  apply popEq
  intro i j u
  exact ⟨fun p => p.1,fun p => survives p (by omega) (by omega)⟩

theorem carry (s : Size a c) (m : FirstB a P b) (d : i≠b) (r : b≤c-1) :
    FirstB a (cut a c P (a+i)) b := by
  have := s.width
  exact ⟨m.1,survives m.2.1 (by omega) (by omega),fun _ j k p => m.2.2 _ j k p.1⟩

theorem highFlag (s : Size a c) (f : AtZero a c P) (u : above a P%2=0)
    (w : F a c P%2=1) (e : Signal a c P) : Shift a c P := by
  have := s.width;have := s.offset
  have d : c-1<k a c := by unfold k; omega
  have d' : k a c<a := by unfold k; omega
  obtain ⟨z,j,r,p⟩ := popPoint (show F a c P≠0 by omega)
  have p' := (farForced s f.toFrame p j r).2
  apply shift s f u (by omega) d' p'
  left
  obtain ⟨b,x,h,l,m,o,v,q⟩ := e
  have g : F a c (cut a c P (a+k a c))=0 :=
    (shorten (P:=P) s (by omega : 0<c-1)).trans (pop0 (by intro _ j k; omega))
  refine ⟨by omega,b,x,h,l,carry s m (by omega) (by omega),o,?_,?_⟩
  · have a' : U a (cut a c P (a+k a c)) x=U a P x := cPop (by omega) (by omega)
    omega
  have a' : H a c (cut a c P (a+k a c)) x=H a c P x := cPop (by omega) (by omega)
  omega

theorem noFlag (s : Size a c) (f : AtZero a c P) (e : ¬Signal a c P)
    (m : FirstB a P b) (o : b%2=1) (l : b+1<c-1) :
    H a c P (b+1)%2=0 := by
  by_cases t : H a c P (b+1)%2=0
  · exact t
  exact False.elim (e ⟨b,b+1,l,by omega,m,o,by rw [prefix2 s f m (by omega)],by omega⟩)

end
end NearPass.Origin

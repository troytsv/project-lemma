import NearLineMiddleProtectedMatch
namespace NearPass.Guarded
open Interval NearRim Band Hall
noncomputable section
variable {a c i j t b l m r x y z : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

variable {f : Nat → Nat}

def Guard (a c : Nat) (P : Board) := P (2*a-1) →
  ∃ j, j<c-2 ∧ P (a+k a c+j) ∧ ∀ i, P (2*a+i) → i≤j

structure E (a c r : Nat) (P : Board) : Prop extends Core a c r P where
  even : r%2=0
  ec : T a P a%2=0
  eb : above a P%2=0
  guard : Guard a c P
  mate : EvenMate a c r P

def EvenState (a c : Nat) (P : Board) := ∃ r, E a c r P

theorem E.free (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (u : E a c r P) :
    AFree a c P := by
  have := s.width; have := s.offset
  have b0 := u.toCore.b0 s
  apply classify s ll hl u.toFrame
  · rintro x j ⟨_,_,⟨_,m,_,mi,o⟩|⟨_,z,g,w⟩⟩
    · exact mi.2 0 (by omega) b0
    obtain ⟨y,l,p,q⟩ := u.guard w
    by_cases g' : x≤y
    · have l : a+k a c+x≤a+k a c+y := by omega
      have h : a+k a c+y<2*a-1 := by unfold k; omega
      have n : cut a c P (2*a-1) (a+k a c+y) := survives p (by omega) (by omega)
      have m := dPop (a:=a) (c:=c) (l:=a+k a c+x) (r:=2*a) (by omega) (by omega) (by omega) w
      unfold H at g
      exact popVoid (show pop (cut a c P (2*a-1)) (a+k a c+x) (2*a)=0 by omega) l (by omega) n
    have e := u.ec; unfold T at e z
    rw [Gap.add _ (j:=2*a+x) (by omega) (by omega),pop0 (l:=2*a+x) (by
      intro t i j p
      obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2*a≤t)
      have := q z p; omega)] at e
    omega
  intro y _ h; obtain ⟨m,_,mi,o,_⟩ := h.minOdd; exact mi.2 0 (by omega) b0

theorem extendMate (s : Size a c) (u : E a c r P)
    (same : ∀ z, r≤z → z<c-2 → (Q (a+z) ↔ P (a+z)))
    (fill : ∀ z, t≤z → z<r → Q (a+z) → z%2=1 → Q (a+(z-1))) (ev : t%2=0)
    (l : t≤r) : EvenMate a c t Q := by
  have := s.width; have := u.le; have := u.even
  obtain ⟨f,m⟩ := linkOf u.mate
  let g := fun i => if i<r then i-1 else f i
  suffices Link a c t Q g from this.mate
  have back : ∀ i, r≤i → Red a c t Q i → Red a c r P i := by
    rintro i j ⟨_,k,p,o⟩; exact ⟨j,k,(same i j k).mp p,o⟩
  constructor
  · intro i h
    obtain ⟨a1,a2,p,o⟩ := h
    unfold g; split
    · exact ⟨by omega,by omega,by omega,fill i a1 (by omega) p o⟩
    obtain ⟨k,h,b,w⟩ := m.path i (back i (by omega) ⟨a1,a2,p,o⟩)
    exact ⟨by omega,h,b,(same _ k (by omega)).mpr w⟩
  intro i j a b e
  have := a.2.2.2; have := b.2.2.2
  unfold g at e
  by_cases il : i<r
  · by_cases jl : j<r
    · rw [ite_eq_left il,ite_eq_left jl] at e; omega
    have := (m.path _ (back _ (by omega) b)).1
    rw [ite_eq_left il,ite_eq_right jl] at e; omega
  have := (m.path _ (back _ (by omega) a)).1
  by_cases jl : j<r
  · rw [ite_eq_right il,ite_eq_left jl] at e; omega
  rw [ite_eq_right il,ite_eq_right jl] at e
  exact m.inj _ _ (back _ (by omega) a) (back _ (by omega) b) e

theorem E.cutC (s : Size a c) (hh : HallLaw a c) (u : E a c r P) (p : P (2*a+i)) :
    Answer a c (EvenState a c) (cut a c P (2*a+i)) := by
  have := s.width; have := s.offset; have := u.bound _ p; have := u.even; have := u.le
  obtain ⟨j,t,q,n,g,h,mode,_,f⟩ := u.toCore.cPair s (by rw [u.ec,u.even]) p (by omega)
  obtain ⟨e,b,z,m⟩ := pairFacts s u.toCore p q n.symm
  have := u.ec; have := u.eb; have := u.pos
  have v := survives (x:=2*a+i) (a:=a) (c:=c) q (by omega) (by have := u.bound _ q; omega)
  by_cases k : t=0
  · left; apply done v
    apply hh.near (duoFrame u.toFrame (by omega) (by omega))
    · intro z p; have := u.bound _ p.1.1; unfold NearPass.k; omega
    · exact (m _ (by omega)).mpr (u.toCore.b0 s)
    · intro p; have := p.1.2; have := p.2; unfold D at *; omega
    · omega
    omega
  refine .inr ⟨_,v,t,f (by omega),by omega,by unfold duo at z; omega,by unfold duo at e; omega,?_,?_⟩
  · intro w
    obtain ⟨y,l,d,low⟩ := u.guard w.1.1
    exact ⟨y,l,(m _ (by unfold NearPass.k; omega)).mpr d,fun _ p => low _ p.1.1⟩
  refine extendMate s u (fun z _ k => m _ (by omega)) ?_ (by omega) h
  intro y l r _ _
  exact (m _ (by omega)).mpr (u.toCore.below s (by omega))

theorem Guard.down (s : Size a c) (u : Guard a c P) (e : SameB a i j P Q)
    (sub : ∀ y, Q y → P y) (g : (i<c-2 ∧ j<c-2) ∨ ¬Q (2*a-1)) : Guard a c Q := by
  have := s.width; have := s.offset
  intro p
  obtain ⟨z,l,q,r⟩ := u (sub _ p)
  rcases g with ⟨il,jl⟩|h
  · rw [Nat.add_assoc] at q
    refine ⟨z,l,?_,fun _ b => r _ (sub _ b)⟩
    rw [Nat.add_assoc]; exact (e (k a c+z) (by unfold k; omega)).mpr ⟨q,by unfold k; omega⟩
  exact False.elim (h p)

#print axioms E.cutC
#print axioms E.free
end
end NearPass.Guarded

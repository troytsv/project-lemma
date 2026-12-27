import NearLineMiddleProtectedB
namespace NearPass.Guarded
open Interval NearRim Band Hall
noncomputable section
variable {a c i j t b l m r x y z : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

def Run (a c r : Nat) (P : Board) :=
  ∀ i, r≤i → i<c-2 → P (a+i) → (∀ j, r≤j → j<i → ¬P (a+j)) → i%2=1

structure W (a c r : Nat) (P : Board) : Prop extends Core a c r P where
  odd : r%2=1
  ec : T a P a%2=1
  eb : above a P%2=1
  el : U a P (c-2)%2=0
  last : P (2*a-1)
  prev : P (2*a-2)
  run : Run a c r P

def OddState (a c : Nat) (P : Board) := ∃ r, W a c r P

theorem W.cutC (s : Size a c) (u : W a c r P) (p : P (2*a+i)) (k : 0<i) :
    Answer a c (OddState a c) (cut a c P (2*a+i)) := by
  have := s.width; have := s.offset; have := u.bound _ p; have := u.odd
  obtain ⟨j,t,q,n,g,h,_,d,f⟩ := u.toCore.cPair s (by rw [u.ec,u.odd]) p (.inr k)
  obtain ⟨e,b,z,m⟩ := pairFacts s u.toCore p q n.symm
  unfold duo at e b z
  have := u.ec; have := u.eb; have := u.el
  refine .inr ⟨_,survives q (by omega) (by have := u.bound _ q; omega),t,
    f (by omega),by omega,by omega,by omega,by omega,(m _ (by omega)).mpr u.last,
    (m _ (by omega)).mpr u.prev,?_⟩
  intro y l j v mn; have := u.le
  by_cases k : t=r
  · subst t
    exact u.run y l j ((m _ (by omega)).mp v) (fun i l h p => mn _ l h ((m _ (by omega)).mpr p))
  have pr := (m (a+t) (by omega)).mpr (u.toCore.below s (by omega))
  have y' : y≤t := Nat.le_of_not_gt (fun a => mn t (by omega) a pr)
  omega

theorem W.low (s : Size a c) (ll : LowLaw a c) (u : W a c r P)
    (l : i<c-2) (p : P (a+i)) (e : i=0 ∨ T a P i%2=1) :
    goodAt a c off (cut a c P (a+i)) (c-2) := by
  have := s.width; have := s.offset; have := u.pos; have := u.le; have := u.odd
  have z := u.el
  have b : U a (cut a c P (a+i)) (c-2)+1=U a P (c-2) := dPop (by omega) (by omega) (by omega) p
  have h := u.toFrame.keep (x:=a+i) (by omega)
  have w := survives (a:=a) (c:=c) (x:=a+i) u.last (by omega) (by omega)
  have eq : T a (cut a c P (a+i)) (c-2)=T a P i := by
    rw [← cutB s u.toCore (by omega)]
    unfold T
    conv => rhs; rw [Gap.add _ (j:=2*a+(c-2)) (by omega) (by omega),
      pop0 (l:=2*a+(c-2)) (by intro y l _ p; have := u.bound _ p.1; omega),Nat.add_zero]
  rcases e with rfl|e
  · apply (ll _ h _ (by omega)).mpr
    rw [u.toCore.cPrefix (by omega)] at eq
    obtain ⟨x,i,j,q,m⟩ := popMin (show U a (cut a c P (a+0)) (c-2) ≠ 0 by omega)
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le i
    have pos : 0<v := by have g := q.2; unfold D at g; omega
    have odd : v%2=1 := by
      by_cases e : r≤v
      · exact u.run v e (by omega) q.1 (fun y l t p => m (a+y) (by omega) (by omega)
          (survives p (by omega) (by omega)))
      have v1 : v≤1 := by
        by_cases l : 1<v
        · exact False.elim (m (a+1) (by omega) (by omega)
            (survives (u.toCore.below s (by omega)) (by omega) (by omega)))
        omega
      omega
    exact ⟨by omega,by rw [lastH s w],.inl ⟨eq,v,by omega,
      ⟨q,fun y k => m (a+y) (by omega) (by omega)⟩,odd⟩⟩
  have p0 : 0<i := by
    by_cases k : i=0
    · subst i; rw [u.toCore.cPrefix (by omega)] at e; omega
    omega
  exact winP s ll h w (by omega) (by omega) (survives u.toCore.c0 (by omega) (by omega))

theorem W.repair (s : Size a c) (u : W a c r P) (l : i<c-2) (p : P (a+i))
    (pos : 0<i) (e : T a P i%2≠1) : Answer a c (OddState a c) (cut a c P (a+i)) := by
  have := s.width; have := s.offset; have := u.pos; have := u.le; have := u.odd
  have pick : ∃ j t, j<c-2 ∧ i≠j ∧ P (a+j) ∧ t%2=1 ∧ t≤r ∧ t≤i ∧ t≤j ∧
      (∀ z, 2*a+t≤z → P z → z≥2*a+i ∨ z≥2*a+j) ∧
      ((t=j ∧ i=t+1 ∧ i≤r) ∨ (t=r ∧ r<i ∧ r<j ∧ P (a+r))) := by
    by_cases k : i≤r
    · rw [u.toCore.cPrefix k] at e
      exact ⟨i-1,i-1,by omega,by omega,u.toCore.below s (by omega),by omega,by omega,by omega,
        by omega,fun _ _ _ => by omega,.inl ⟨rfl,by omega,by omega⟩⟩
    have ex : ∃ z, r<z ∧ z<i ∧ P (2*a+z) := by
      apply Classical.byContradiction; intro no
      have f := firstFull u.toCore; unfold T at f e
      rw [Gap.add _ (j:=2*a+r) (by omega) (by omega),
        pop0 (l:=2*a+r) (by
          intro y l j q
          obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2*a≤y)
          by_cases g : z=r
          · subst z; exact u.absent q
          exact no ⟨z,by omega,by omega,q⟩)] at e
      omega
    obtain ⟨z,m,n,q⟩ := ex
    refine ⟨r+1,r,by omega,by omega,u.toCore.force s q (by omega),by omega,by omega,by omega,
      by omega,?_,.inr ⟨rfl,by omega,by omega,u.toCore.force s q (by omega)⟩⟩
    intro y i q
    have ne : y≠2*a+r := fun eq => u.absent (eq ▸ q)
    omega
  obtain ⟨j,t,h,ne,q,g,m,k,b,short,mode⟩ := pick
  obtain ⟨_,_,nn,same,_⟩ := bPair s u.toCore p q (by omega) (by omega) ne
  obtain ⟨core,cc⟩ := bTrim s u.toCore p q (by omega) (by omega) ne (by omega) m k b short
  have nl : U a (duo a c P (a+i) (a+j)) (c-2)+2=U a P (c-2) :=
    duoCount p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have eb := u.eb; have el := u.el
  refine returnB s q (by omega) (by omega) ne ⟨t,core,g,by omega,by omega,by omega,?_,?_,?_⟩
  · exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.last
  · exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.prev
  intro y ty hy v mi
  have d := (same y (by omega)).mp v
  rcases mode with ⟨rfl,rfl,ir⟩|⟨rfl,ir,jr,p⟩
  · by_cases a' : t+2<r
    · have t' := (same (t+2) (by omega)).mpr ⟨u.toCore.below s a',by omega⟩
      have y' : y≤t+2 := Nat.le_of_not_gt fun e => mi (t+2) (by omega) e t'
      omega
    exact u.run y (by omega) hy d.1 (fun z l r p => mi z (by omega) r ((same z (by omega)).mpr ⟨p,by omega⟩))
  have t' := (same t (by omega)).mpr ⟨p,by omega⟩
  have y' : y≤t := Nat.le_of_not_gt fun e => mi t (by omega) e t'
  omega

#print axioms W.low
#print axioms W.repair
end
end NearPass.Guarded

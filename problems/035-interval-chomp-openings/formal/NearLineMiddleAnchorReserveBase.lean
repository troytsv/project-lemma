import NearLineMiddleAnchorReserveSpec
import NearLineMiddleAnchorGapThird
import NearLineMiddlePassBurst
namespace NearPass.Anchor.Reserve
open Interval NearRim Band Hall Switch
noncomputable section
variable {a c x y i j l r z p h b t w u v m e q d : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

structure Panel (a c r : Nat) (P : Board) extends Frame a c P where
  pos : 1≤r
  top : r≤c-3
  high : Spine.Stock a c P
  prefixB : ∀ j,j<r → P (a+j)
  gap : r<c-3 → ¬P (a+r)
  balance : ∀ j,j≤c-3 → (j=c-3 ∨ ¬P (a+j)) → U a P j%2=r%2
  row : ∀ z,2*a≤z → z<3*a → (P z ↔ z<2*a+r)
  roof : ∀ z,P z → z<3*a+r

def Next (a r : Nat) (P : Board) (w : Nat) :=
  r≤w ∧ P (a+w) ∧ ∀ j,r≤j → j<w → ¬P (a+j)

structure Stage (a c r u : Nat) (P : Board) extends Panel a c r P where
  mode : u=r ∨ (u+2≤r ∧ r≤u+3 ∧ P (3*a+u))
  endD : ∀ z,3*a+u<z → ¬P z
  run : Run P (3*a) (3*a+u)
  test : ∀ w,Next a r P w → (w%2=r%2 ↔ u=r)

def Family (a c : Nat) (P : Board) := ∃ r u, Stage a c r u P

theorem Panel.count (s : Size a c) (f : Panel a c r P) :
    U a P (c-2)%2=(r+1)%2 ∧ above a P%2=r%2 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have m := f.balance _ (Nat.le_refl _) (.inl rfl)
  have n := f.high.even s
  unfold U at *
  unfold above
  rw [Gap.add _ (r:=2*a) (j:=a+(c-3)) (by omega) (by omega),show a+(c-2)=a+(c-3)+1 by omega,pop,
    ite_eq_left (show a≤a+(c-3) by omega),bit1 (f.high.edge s)]
  omega

theorem Panel.cnt (s : Size a c) (f : Panel a c r P) : T a P (c-2)=r ∧ T a P a=r := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.top
  have w : ∀ i,r≤i → i≤a → T a P i=r := by
    intro i l u
    unfold T;rw [Gap.add _ (j:=2*a+r) (by omega) (by omega),
      popfull (r:=2*a+r) (fun z l v=>(f.row _ l (by omega)).mpr v),
      pop0 (l:=2*a+r) (fun z d v p=>by have := (f.row _ (by omega) (by omega)).mp p;omega)]
    omega
  exact ⟨w _ (by omega) (by omega),w _ (by omega) (by omega)⟩

theorem Panel.lowC (s : Size a c) (f : Panel a c r P) (i : Nat) (v : i<k a c) :
    P (2*a+i) ↔ i<r := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  rw [f.row _ (by omega) (by omega)];omega

theorem Panel.next (s : Size a c) (f : Panel a c r P) :
    ∃ w,Next a r P w ∧ w≤c-3 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.top
  obtain ⟨z,d,u,p,m⟩:=popMin (show pop P (a+r) (a+(c-2))≠0 from
    fun t=>popVoid t (by omega) (by omega) (f.high.edge s))
  obtain ⟨w,rfl⟩:=Nat.exists_eq_add_of_le (show a≤z by omega)
  exact ⟨w,⟨by omega,p,fun j l u=>m _ (by omega) (by omega)⟩,by omega⟩

theorem Panel.front (f : Panel a c r P) (l : i≤r) : U a P i=i := by
  unfold U;rw [popfull (fun z d u => by obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le d;exact f.prefixB _ (by omega))]
  omega
end
end NearPass.Anchor.Reserve

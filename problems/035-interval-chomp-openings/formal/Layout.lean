import GroundPlay
import Pairs
namespace Rim
open Interval
noncomputable section
variable {a c t x y l r j : Nat} {P : Board}

theorem popAdd (P : Board) (u : l≤j) (v : j≤r) :
    pop P l r = pop P l j + pop P j r := by
  induction v with
  | refl => rw [pop0 (l:=j) (r:=j) (by intro z h d; omega),Nat.add_zero]
  | @step k h ih =>
    rw [pop,pop,ite_eq_left (show j≤k from h),ite_eq_left (show l≤k from Nat.le_trans u h),ih,Nat.add_assoc]

theorem evenBlock (h : l%2=r%2) (k : Kept P (Adj l r)) :
    pop P l r%2=0 := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases u : r≤l
    · rw [pop0 (by intro z p q; omega)]
    have v : 2≤r := by omega
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le v
    rw [Nat.add_comm] at h u v k ⊢
    have q : bit P r=bit P (r+1) := by
      unfold bit
      rw [propext (k _ _ ⟨by omega,rfl,by omega,by omega⟩)]
    have w := ih r (by omega) (by omega) (fun x y ⟨i,e,j,b⟩ => k x y ⟨i,e,by omega,b⟩)
    rw [pop,pop,ite_eq_left (show l≤r by omega),ite_eq_left (show l≤r+1 by omega),q]
    omega

structure Start (a c t : Nat) : Prop extends Size a c where
  lt : 3≤t
  rt : t<c
  oddT : t%2=1

def top (a c t : Nat) : Board := cut a c (initial a c) t
def fixed (a c x : Nat) :=
  x<3 ∨ (c≤x ∧ x<a+4-2*c) ∨ (a-3≤x ∧ x<a+3) ∨ x=2*a

def pair (a c t x y : Nat) :=
  Adj 3 t x y ∨ Adj (t+1) c x y ∨ Adj (2*a+1+t-c) (2*a) x y ∨ Adj (2*a+1) (2*a+t) x y

def align (a c t x y : Nat) := pair a c t x y ∨ Adj (a+3) (a+t) x y

structure Path (a c t : Nat) (P : Board) : Prop extends Floor a c P where
  sub : ∀ x, P x → top a c t x
  hold : ∀ x, fixed a c x → P x
  kept : Kept P (align a c t)

theorem shape (s : Start a c t) (x : Nat) :
    top a c t x ↔
      (x<a+4-2*c ∧ x≠t) ∨
      (a-3≤x ∧ x<a+t) ∨
      (2*a+1+t-c≤x ∧ x<2*a+t) := by
  obtain ⟨⟨_,_,_,_⟩,_,_,_⟩ := s
  unfold top cut initial hole D
  omega

theorem fixedOK (s : Start a c t) (h : fixed a c x) : top a c t x := by
  rw [shape s]
  obtain ⟨⟨_,_,_,_⟩,_,_,_⟩ := s
  unfold fixed at h; omega

theorem alignOK (s : Start a c t) (h : align a c t x y) :
    top a c t x ∧ top a c t y := by
  rw [shape s,shape s]
  obtain ⟨⟨_,_,_,_⟩,_,_,_⟩ := s
  unfold align pair Adj at h
  omega

theorem firstPath (s : Start a c t) : Path a c t (top a c t) := by
  refine ⟨⟨fun _ h => fixedOK s ?_,?_⟩,fun _ h => h,fun _ h => fixedOK s h,?_⟩
  · unfold pin at h; unfold fixed; omega
  · intro x u p y l r
    rw [shape s] at p ⊢
    obtain ⟨⟨_,_,_,_⟩,_,_,_⟩ := s
    unfold zed at u; omega
  intro x y h
  exact iff_of_true (alignOK s h).1 (alignOK s h).2

theorem Path.zone (s : Start a c t) (u : Path a c t P) (p : P x) :
      (x<a+4-2*c ∧ x≠t) ∨
      (a-3≤x ∧ x<a+t) ∨
      (2*a+1+t-c≤x ∧ x<2*a+t) := (shape s x).mp (u.sub x p)

theorem Path.nOdd (s : Start a c t) (u : Path a c t P) : N c P%2=1 := by
  have k := s.lt; have j := s.rt; have m := s.oddT; have g := s.even
  have f := s.width; have e := s.offset
  have left := evenBlock (P:=P) (l:=3) (r:=t) (by omega) (fun _ _ p => u.kept _ _ (.inl (.inl p)))
  have right := evenBlock (P:=P) (l:=t+1) (r:=c) (by omega)
    (fun _ _ p => u.kept _ _ (.inl (.inr (.inl p))))
  have hole : ¬P t := fun p => by have := u.zone s p; omega
  have last := u.hold c (by unfold fixed; omega)
  unfold N
  rw [pop,ite_eq_left (show 3≤c by omega),bit1 last,popAdd P (show 3≤t+1 by omega)
    (show t+1≤c by omega),pop,bit0 hole]
  split <;> omega

theorem Path.zOdd (s : Start a c t) (u : Path a c t P) : Z a c P%2=1 := by
  have k := s.lt; have j := s.rt; have m := s.oddT; have f := s.width; have e := s.offset
  have left := evenBlock (P:=P) (l:=a+3) (r:=a+t) (by omega) (fun _ _ p => u.kept _ _ (.inr p))
  have right : pop P (a+t) (a+c+1)=0 := by
    apply pop0; intro x l r p; have := u.zone s p; omega
  have toe1 := u.hold (a+2) (by unfold fixed; omega)
  unfold Z
  rw [popAdd P (show a+2≤a+t by omega) (show a+t≤a+c+1 by omega),right,
    popAdd P (show a+2≤a+3 by omega) (show a+3≤a+t by omega),
    pop,ite_eq_left (Nat.le_refl _), bit1 toe1,
    pop0 (l:=a+2) (r:=a+2) (by intro z l r; omega)]
  omega

theorem Path.wEven (s : Start a c t) (u : Path a c t P) : W a c P%2=0 := by
  have k := s.lt; have j := s.rt; have m := s.oddT; have g := s.even
  have f := s.width; have e := s.offset
  have v := evenBlock (P:=P) (l:=2*a+1+t-c) (r:=2*a) (by omega)
    (fun _ _ p => u.kept _ _ (.inl (.inr (.inr (.inl p)))))
  have w : pop P (2*a+4-c) (2*a+1+t-c)=0 := by
    apply pop0; intro x l r p; have := u.zone s p; omega
  unfold W
  rw [popAdd P (show 2*a+4-c≤2*a+1+t-c by omega) (show 2*a+1+t-c≤2*a by omega),w,Nat.zero_add]
  exact v

theorem Path.oEven (s : Start a c t) (u : Path a c t P) :
    O a c P%2=0 ∧ O a c P≠0 := by
  obtain ⟨⟨_,_,_,_⟩,_,_,_⟩ := s
  unfold O
  rw [popfull (by intro x l r; apply u.hold; unfold fixed; omega)]
  omega
end
end Rim

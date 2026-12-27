import TinyEightLowVEval
namespace Interval.Eight.Rock.V
open Cube
noncomputable section
variable {a g t u n v i j k m x y z r e f b d p h l : Nat} {P Q : Board}
set_option maxHeartbeats 2000000
set_option maxRecDepth 120000


/-- A surviving V_r forces T[0,r], T[r+8,a) and U[0,r]. The seven
remaining T bits, the lower V bits and the disjoint U/N tails share
thirteen bits. Moves in [12,a−7) have a common terminal value. -/
theorem Sheet.loss (lo:31≤a) (odd:a%2=1) (hg:g=3 ∨ g=4)
    (s:Sheet a P t h u n v) (live:0<v) :
    Loss a 8 (Regular.mark a g) P ↔ accepted g t u n v := by
  induction k:count P (2*a+5) using Nat.strongRecOn generalizing P t h u n v with
  | ind k ih =>
    have play {x b c d e f w:Nat} (p:P x) (r:Sheet a (cut a 8 P x) b c d e f)
        (eq:(if 6≤x ∧ x<a-7 then 1-par t else par t)=w) :
        Loss a 8 (Regular.mark a g) (cut a 8 P x) ↔ result g b c d e f w :=
      r.eval lo odd hg (s.plenty lo live p) ((s.change lo live odd p).trans eq)
        (fun y=>ih _ (k ▸ dropSize a 8 p _ (by have :=s.cap x p;omega)) r y rfl)
    have center (x:Nat) (l:12≤x) (r:x<a-7) :=
      play (s.full lo live l (by omega)) (s.takeCenter lo live l r)
        (ite_eq_left (show 6≤x ∧ x<a-7 by omega))
    have start (j:Nat) (l:j<12) (p:P j) :=
      play p (s.takeT lo live l p) (show (if 6≤j ∧ j<a-7 then 1-par t else par t)=
        (if j<6 then par t else 1-par t) by split <;> split <;> omega)
    have high (j:Nat) (l:j<7) :=
      play (s.full lo live (by omega:12≤a-7+j) (by omega)) (s.takeH lo live l)
        (ite_eq_right (by omega:¬(6≤a-7+j ∧ a-7+j<a-7)))
    have near (j:Nat) (l:j<6) (p:P (a+j)) :=
      play p (s.takeU lo live l p) (ite_eq_right (by omega:¬(6≤a+j ∧ a+j<a-7)))
    have far (j:Nat) (l:j<7) (p:P (2*a-7+j)) :=
      play p (s.takeN lo live l p) (ite_eq_right (by omega:¬(6≤2*a-7+j ∧ 2*a-7+j<a-7)))
    have top (j:Nat) (l:j<5) (p:P (2*a+j)) :=
      play p (s.takeV lo live l p) (ite_eq_right (by omega:¬(6≤2*a+j ∧ 2*a+j<a-7)))
    rw [recursion,s.rule lo live hg]
    simp only [win,Bool.or_eq_true,existsBit,Bool.and_eq_true,s.marked lo live hg]
    constructor
    · rintro ⟨dim,none⟩ (m|c|⟨j,l,b,f⟩|⟨j,l,f⟩|⟨j,l,b,f⟩|⟨j,l,b,f⟩|⟨j,l,b,f⟩)
      · exact dim m
      · exact none ⟨12,s.full lo live (by decide) (by omega),(center 12 (by decide) (by omega)).mpr c⟩
      · have p:=(s.rt l).mp b
        exact none ⟨_,p,(start j l p).mpr f⟩
      · exact none ⟨_,s.full lo live (by omega:12≤a-7+j) (by omega),(high j l).mpr f⟩
      · have p:=(s.ru l).mp b
        exact none ⟨_,p,(near j l p).mpr f⟩
      · have p:=(s.rn l).mp b
        exact none ⟨_,p,(far j l p).mpr f⟩
      have p:=(s.rv l).mp b
      exact none ⟨_,p,(top j l p).mpr f⟩
    intro clear
    refine ⟨fun m=>clear (.inl m),?_⟩
    rintro ⟨x,p,w⟩
    apply clear
    right
    by_cases l:x<12
    · exact .inr (.inl ⟨x,l,(s.rt l).mpr p,(start x l p).mp w⟩)
    by_cases r:x<a-7
    · exact .inl ((center x (by omega) r).mp w)
    right;right
    by_cases b:x<a
    · have e:=Nat.add_sub_of_le (by omega:a-7≤x)
      exact .inl ⟨x-(a-7),by omega,(high _ (by omega)).mp (by rwa [e])⟩
    right
    rcases s.cap x p with z|⟨z,y⟩
    · have e:=Nat.add_sub_of_le (by omega:a≤x)
      have p':P (a+(x-a)):=by rwa [e]
      exact .inl ⟨x-a,by omega,(s.ru (by omega)).mpr p',(near _ (by omega) p').mp (by rwa [e])⟩
    right
    by_cases d:x<2*a
    · have e:=Nat.add_sub_of_le z
      have p':P (2*a-7+(x-(2*a-7))):=by rwa [e]
      exact .inl ⟨x-(2*a-7),by omega,(s.rn (by omega)).mpr p',(far _ (by omega) p').mp (by rwa [e])⟩
    have e:=Nat.add_sub_of_le (by omega:2*a≤x)
    have p':P (2*a+(x-2*a)):=by rwa [e]
    exact .inr ⟨x-2*a,by omega,(s.rv (by omega)).mpr p',(top _ (by omega) p').mp (by rwa [e])⟩

theorem loss (lo:31≤a) (o:a%2=1) (hg:g=3 ∨ g=4) (front:Front a 8 allPts 0 P)
    (cap:∀ z,P z → z<a+6 ∨ 2*a-7≤z ∧ z<2*a+5)
    (hole:∃i,i≤6 ∧ ¬P i) (live:0<Jet.digits P (2*a) 5) :
    Loss a 8 (Regular.mark a g) P ↔ accepted g (Jet.digits P 0 12) (Jet.digits P a 6)
      (Jet.digits P (2*a-7) 7) (Jet.digits P (2*a) 5) :=
  Sheet.loss lo o hg ⟨front,cap,hole,rfl,rfl,rfl,rfl,rfl⟩ live

#print axioms Sheet.loss
#print axioms loss

end
end Interval.Eight.Rock.V


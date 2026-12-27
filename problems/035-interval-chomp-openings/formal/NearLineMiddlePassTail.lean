import NearLineMiddlePassJump
namespace NearPass.Table
open Interval Band
noncomputable section
variable {a c x y i j t : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

open Name Token
variable {n m : Name}


def attack (a x : Nat) (w : EndBits) : EndBits :=
  ⟨if x<5*a-4 then !w.l else w.l, w.h && decide (x≠5*a-4),
    w.u && decide (x≠5*a-3), w.v && decide (x≠5*a-2)⟩

theorem bite (s : NearRim.Size a c) (l : 4*a≤x) (p : P x) :
    tail a (cut a c P x)=attack a x (tail a P) := by
  have := s.width;have := s.offset
  have eq : (pop (cut a c P x) (4*a) (5*a-4)%2=1) ↔
      (if x<5*a-4 then ¬pop P (4*a) (5*a-4)%2=1 else pop P (4*a) (5*a-4)%2=1) := by
    split
    · have := NearRim.dPop (a:=a) (c:=c) (by omega) l (by assumption : x<5*a-4) p
      omega
    rw [NearRim.cPop (by omega) (by omega)]
  simp only [tail,attack,EndBits.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩
  · apply Bool.eq_iff_iff.mpr
    split <;> simp only [boolNot,decide_eq_true_eq,eq] <;> split <;> first | rfl | omega
  all_goals
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    unfold cut D
    constructor <;> intro t <;> exact ⟨t.1,by omega⟩

def clearE (a c : Nat) (P : Board) := ∀ x, 4*a≤x → ¬goodAt a c off P x

theorem biteRule (s : NearRim.Size a c) (v : State a c n P) (u : Smaller a c P)
    (l : 4*a≤x) (p : P x) :
    goodAt a c off P x ↔ rule n (attack a x (tail a P)) := by
  have := s.width;have := s.offset
  have t := v.roof x p
  have g := u (dropSize a c p _ (by omega)) (v.e s l)
  rw [bite s l p] at g
  exact (and_iff_right p).trans g

theorem noTail (s : NearRim.Size a c) (v : State a c n P) (u : Smaller a c P) :
    clearE a c P ↔ more n (tail a P) (decide (pop P (4*a) (5*a-4)≠0)) := by
  have := s.width;have := s.offset
  have e : ∀ x, 4*a≤x → x<5*a-4 → attack a x (tail a P)={tail a P with l:=!(tail a P).l} := by
    intro x _ _
    simp [attack,ite_eq_left (show x<5*a-4 by omega),decide_eq_true (show x≠5*a-4 by omega),
      decide_eq_true (show x≠5*a-3 by omega),decide_eq_true (show x≠5*a-2 by omega)]
  have h : attack a (5*a-4) (tail a P)={tail a P with h:=false} := by
    simp [attack,decide_eq_true (show 5*a-4≠5*a-3 by omega),
      decide_eq_true (show 5*a-4≠5*a-2 by omega)]
  have j : attack a (5*a-3) (tail a P)={tail a P with u:=false} := by
    simp [attack,ite_eq_right (show ¬5*a-3<5*a-4 by omega),decide_eq_true (show 5*a-3≠5*a-4 by omega),
      decide_eq_true (show 5*a-3≠5*a-2 by omega)]
  have k : attack a (5*a-2) (tail a P)={tail a P with v:=false} := by
    simp [attack,ite_eq_right (show ¬5*a-2<5*a-4 by omega),decide_eq_true (show 5*a-2≠5*a-4 by omega),
      decide_eq_true (show 5*a-2≠5*a-3 by omega)]
  have g : (tail a P).h ↔ P (5*a-4) := by simp [tail]
  have g' : (tail a P).u ↔ P (5*a-3) := by simp [tail]
  have g'' : (tail a P).v ↔ P (5*a-2) := by simp [tail]
  unfold more
  rw [decide_eq_true_eq,g,g',g'']
  constructor
  · intro c'
    refine ⟨?_,?_,?_,?_⟩
    · intro ne
      obtain ⟨i,l,r,p⟩ := popPoint ne
      rw [←e i l r,←biteRule s v u l p]
      exact c' i l
    · intro p;rw [←h,←biteRule s v u (by omega) p];exact c' _ (by omega)
    · intro p;rw [←j,←biteRule s v u (by omega) p];exact c' _ (by omega)
    intro p;rw [←k,←biteRule s v u (by omega) p];exact c' _ (by omega)
  rintro ⟨b,d,f,w⟩ x l q
  have t := v.roof x q.1
  have a' := (biteRule s v u l q.1).mp q
  by_cases z : x<5*a-4
  · rw [e x l z] at a'
    exact b (fun n=>NearRim.popVoid n l z q.1) a'
  have y : x=5*a-4 ∨ x=5*a-3 ∨ x=5*a-2 := by omega
  rcases y with rfl|rfl|rfl
  · exact d q.1 (by rwa [h] at a')
  · exact f q.1 (by rwa [j] at a')
  exact w q.1 (by rwa [k] at a')

end
end NearPass.Table

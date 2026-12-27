import GeneratorWindow
import Clearing
namespace EvenBase
open Interval
noncomputable section
variable {a c k d i j r t x y z n : Nat} {P Q : Board}

structure Grid (a c k d : Nat) : Prop where
  four : 4≤c
  wide : 3*c≤a
  even : a%2=0
  par : c%2=0
  row : k+c=a
  left : d+c=k+1

theorem Grid.region (g : Grid a c k d) : Region a c := by
  rcases g with ⟨_,_,_,_,_,_⟩
  unfold Region; omega

abbrev openRow (a c : Nat) := Front a c (Physical.Board a c) (2*a)
def early (a c : Nat) (P : Board) := ∃ x, x<2*a ∧ goodAt a c off P x
def pre (a : Nat) (P : Board) (i : Nat) := pop P (2*a) (2*a+i)
def win (a c : Nat) (P : Board) (i : Nat) := pop P (3*a+i+1-c) (3*a+i)

structure Smooth (a k c : Nat) (P : Board) : Prop where
  left : ∀ j, j+1<c → P (2*a+j)
  right : ∀ j, k<j → j<a → P (2*a+j)

theorem late (g : Grid a c k d) (f : openRow a c P) (l : c≤i+1) (h : i≤k) :
    goodAt a c off P (a+i) ↔ pre a P i%2=0 ∧ win a c P i%2=0 := by
  have hi : i+c≤a := by have := g.row; omega
  obtain ⟨p,s,u⟩ := Gap.contact g.region f hi
  obtain ⟨m,v,w⟩ := Gap.counts (P:=P) g.region hi
  rw [pop0 (by intro z l h; omega)] at v
  rw [Nat.max_eq_right (by omega)] at w
  rw [goodAt,and_iff_right p,Gap.result s]
  unfold pre win Gap.test Gap.Even Gap.Odd
  have := g.even; have := g.par; have := g.four; have := g.wide
  omega

theorem zero (g : Grid a c k d) (f : openRow a c P) :
    goodAt a c off P a ↔ pop P (2*a+k+1) (3*a)%2=0 := by
  have := g.row; have := g.four; have := g.wide
  have hi : 0+c≤a := by omega
  obtain ⟨p,s,u⟩ := Gap.contact g.region f hi
  obtain ⟨m,v,w⟩ := Gap.counts (P:=P) g.region hi
  rw [pop0 (by intro z l h; omega)] at m
  rw [pop0 (by intro z l h; omega)] at w
  rw [show 3*a-c+0+1=2*a+k+1 by omega] at v
  change goodAt a c off P (a+0) ↔ _
  rw [goodAt,and_iff_right p,Gap.result s]
  unfold Gap.test Gap.Even Gap.Odd
  have := g.even; have := g.par
  omega

theorem earlyTest (g : Grid a c k d) (f : openRow a c P) (s : Smooth a k c P) :
    early a c P ↔ ∃ i, c≤i+1 ∧ i≤k ∧ pre a P i%2=0 ∧ win a c P i%2=0 := by
  have := g.row; have := g.four; have := g.par; have := g.even; have := g.wide
  constructor
  · rintro ⟨x,u,w⟩
    have e := f.1 x w.1
    obtain ⟨p,h⟩ := e
    rw [← Physical.monoid g.region.2.1,member g.region] at h
    obtain ⟨i,rfl,hk⟩ : ∃ i, x=a+i ∧ i≤k := ⟨x-a,by omega,by omega⟩
    by_cases l : c≤i+1
    · exact ⟨i,l,hk,(late g f l hk).mp w⟩
    have hi : i+c≤a := by omega
    obtain ⟨_,b,_⟩ := Gap.contact g.region f hi
    obtain ⟨m,v,_⟩ := Gap.counts (P:=P) g.region hi
    rw [popfull (by
      intro z d q; rw [show z=2*a+(z-2*a) by omega]; apply s.left; omega)] at m
    rw [popfull (by
      intro z d q; rw [show z=2*a+(z-2*a) by omega]; apply s.right <;> omega)] at v
    have t := (Gap.result b).mp w.2
    unfold Gap.test Gap.Even Gap.Odd at t
    omega
  rintro ⟨i,l,h,p⟩
  exact ⟨_,by show a+i<2*a; omega,(late g f l h).mpr p⟩

theorem exclude (w : early a c (cut a c P x)) : ¬goodAt a c off P x := by
  obtain ⟨y,_,h⟩ := w
  exact fun v => (recursion.mp v.2).2 ⟨y,h⟩

theorem answer (w : goodAt a c off P y) : ¬Loss a c off P :=
  fun v => (recursion.mp v).2 ⟨y,w⟩

theorem noOne {l u : Nat} (lo : l≤x) (hi : x<u)
    (s : ∀ z, l≤z → z<u → (P z ↔ z≠x)) : pop P l u + 1=u-l := by
  have q := popDrop (Q:=P) (P:=allPts) lo hi trivial
    (fun z d e => (s z d e).trans (and_iff_right trivial).symm)
  rwa [popfull (P:=allPts) (by intros; trivial)] at q

theorem truncate {l u v : Nat}
    (s : ∀ z, l≤z → z<u → (P z ↔ z<v)) : pop P l u = min u v - l := by
  by_cases h : l≤min u v
  · rw [Gap.add _ (j:=min u v) h (by omega),
      popfull (by intro z d e; exact (s _ d (by omega)).mpr (by omega)),
      pop0 (by intro z d e p; have := (s _ (by omega) e).mp p; omega),Nat.add_zero]
  rw [pop0 (by intro z d e p; have := (s _ d e).mp p; omega)]
  omega

theorem earlyLate (g : Grid a c k d) (f : openRow a c P)
    (l : c≤i+1) (h : i≤k) (p : pre a P i%2=0) (w : win a c P i%2=0) :
    early a c P :=
  ⟨a+i,by have := g.row; have := g.four; omega,(late g f l h).mpr ⟨p,w⟩⟩

end
end EvenBase

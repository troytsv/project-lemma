import StrandPlain
import Layout
namespace Interval.Strand
noncomputable section
variable {a c i j x y : Nat} {P Q : Board}

structure Bare (a c : Nat) (P : Board) : Prop where
  zone : ∀ z, P z → z≤c ∨ (a≤z ∧ z<a+c)
  zero : P 0
  first : P a
  both : P 1 ∧ P 2
  even : pop P 0 (c+1)%2=0
  high : pop P (a+1) (a+c)%2=0

theorem Bare.floor (s : Size a c) (g : Bare a c P) (h : P x) (l : 0<x) (r : x≤c) :
    Plain a c (duo a c P x 0) := by
  have := s.line;have := s.bound
  have v : ∀ j, duo a c P x 0 j ↔ P j ∧ 1≤j ∧ j≤c ∧ j≠x := by
    intro j;rw [duo_eq];apply and_congr_right;intro f
    have := g.zone j f;unfold Gone D;omega
  refine ⟨fun z d => by have := (v z).mp d;omega,
    iff_of_false (by rw [v];omega) (by rw [v];omega),fun d => by rw [v] at d;omega,
    .inr (fun z f d => by have := (v z).mp d;omega),?_,?_⟩
  · have k := dropTwo (a:=a) (c:=c) (Nat.zero_le x) (show x<c+1 by omega)
        (Nat.zero_le 0) (by omega) h g.zero (by omega) (by omega)
    rw [Rim.popAdd _ (show 0≤1 by omega) (by omega),
      pop0 (by intro z u w;rw [v];omega),Nat.zero_add] at k
    have := g.even;omega
  rw [pop0 (by intro z u w;rw [v];omega)]

theorem Bare.loss (s : Size a c) (u : Bare a c P) : Loss a c (mark a) P := by
  have := s.line;have := s.bound
  refine sustained P (Bare a c) _ (a+c) ?_ u
  intro Q g
  have nt : ¬Q (a-1) := by intro t;have :=g.zone _ t;omega
  have z := g.zero;have b := g.first
  refine ⟨fun j p => by have :=g.zone _ p;omega,?_,?_⟩
  · rintro (⟨f,_⟩|⟨_,⟨_,f⟩|⟨w,_,_,_⟩⟩)
    · exact f z
    · exact f b
    have e := iff_of_true g.both.1 g.both.2
    exact w e
  intro x p
  have rz:=g.zone _ p
  by_cases f : x=0
  · subst x
    obtain ⟨y,l,r,h,d⟩ := popOther (Nat.zero_le 0) (show 0<c+1 by omega) z g.even
    right;refine ⟨y,⟨h,by unfold D;omega⟩,.inr ?_⟩
    rw [swapped]; exact (g.floor s h (by omega) (by omega)).loss s
  by_cases low : x≤c
  · exact .inr ⟨0,⟨z,by unfold D;omega⟩,.inr ((g.floor s p (by omega) low).loss s)⟩
  by_cases e : x=a
  · subst x
    exact .inl (.inr ⟨⟨z,by unfold D;omega⟩,
      .inl ⟨fun t => nt t.1,fun t => t.2 (.inl rfl)⟩⟩)
  have l : a+1≤x := by omega
  have r : x<a+c := by omega
  obtain ⟨y,k,w,h,d⟩ := popOther l r p g.high
  refine .inr ⟨y,⟨h,by unfold D;omega⟩,.inl ⟨fun _ t => g.zone _ t.1.1,?_,?_,?_,?_,?_⟩⟩
  · exact ⟨⟨z,by unfold D;omega⟩,by unfold D;omega⟩
  · exact ⟨⟨b,by unfold D;omega⟩,by unfold D;omega⟩
  · exact ⟨⟨⟨g.both.1,by unfold D;omega⟩,by unfold D;omega⟩,⟨g.both.2,by unfold D;omega⟩,by unfold D;omega⟩
  · rw [popEq (Q:=Q) (by intro i m n;rw [duo_eq];exact and_iff_left (by unfold Gone D;omega))]
    exact g.even
  have := dropTwo (a:=a) (c:=c) l r k w p h (Ne.symm d) (by omega)
  have := g.high;omega
#print axioms Bare.loss
end
end Interval.Strand

import LoneEnd
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
def transverse (a r m : Nat) (P : Board) :=
  (∃ j, m-1≤j ∧ j≤m ∧ left a P j%2=0) ∨
  (∀ z, top a P z → z<m) ∧ 0<centers a m r P

theorem Base.farSide (σ : Pass a c) (s : Base a c r m P) (l : r<x) (u : x<a)
    (h : transverse a r m P) : failed a c σ.J P x := by
  have := s.length; have := s.away
  rcases h with ⟨j,g,b,k⟩|⟨g,b⟩
  · exact σ.late s l u (by omega) (by omega) k (.inl (by omega))
      (by unfold edge; omega)
  exact σ.center s l u b g

theorem Params.cross (s : Params a c r m) (h : intactTo a P m) :
    transverse a r m P := by
  exact .inl ⟨m,by omega,by omega,by rw [left,popfull (fun i _ l => h _ l),Nat.sub_zero,s.em]⟩

theorem transverse.keep (v : transverse a r m P) (s : Params a c r m) (j : Nat) :
    transverse a r m (cut a c P (2*a+j)) := by
  have := s.length; have := s.rd
  rcases v with ⟨i,k,b,h⟩|⟨h,k⟩
  · refine .inl ⟨i,k,b,?_⟩
    rw [left,popEq (Q:=T a P) (fun _ _ y => (keepAB _ _ _ P).2 _ (by omega))]
    exact h
  refine .inr ⟨fun i p => h i p.1,?_⟩
  rw [centers,popEq (Q:=T a P) (fun _ _ y => (keepAB _ _ _ P).2 _ (by omega))]
  exact k

theorem Base.none1 (s : Base a c r m P) (z : safe a r P) (p : T a P 1) (b : T a P 0) :
    safe a r (duo a c P (a+1) (a+0)) := by
  have := s.length; have := s.size; have := s.away
  intro x l g
  by_cases k : x≤2
  · have e : left a (duo a c P (a+1) (a+0)) x=0 := by
      apply pop0; intro i _ t h
      obtain ⟨_,_,_⟩ := (Tpair (by omega) (by omega) (by omega)).mp h
      omega
    have := g.1; omega
  apply z x l
  obtain ⟨u,h⟩ := g
  unfold pair left right at *
  rw [keepBoth (by omega) (by omega) (by omega) (by omega) (by omega)] at h
  have := loseBoth (u:=x) (l:=0) (c:=c) (by omega) p (by omega) (by omega) b
    (by omega) (by omega) (by omega)
  exact ⟨by omega,h⟩

structure FlatRoof (a c r m : Nat) (P : Board) : Prop extends Deck a c r m P where
  paid : 0<centers a m r P
  how : safe a r P
  back : transverse a r m P
  z : T a P 0
  one : T a P 1
  sizeB : 4<totalB a P
  sizeC : num a P%2=0

theorem FlatRoof.moveB (σ : Pass a c) (s : FlatRoof a c r m P) (u : i<a) (p : T a P i) :
    failed a c σ.J P (a+i) := by
  have := s.size; have := s.away; have := s.length
  by_cases z : i=0
  · subst i; exact σ.zero s.toDeck p
  by_cases d : 1=i
  · subst i
    have y := (topMove (c:=c) (P:=P) u s.posA).mpr ⟨s.z,by omega⟩
    have n := loseBoth (u:=a) (l:=0) (c:=c) (by omega) p (by omega) u s.z
      (by omega) s.posA (by omega)
    have := s.sizeB
    unfold totalB at *
    have f := s.pairB u s.posA p s.z (by omega)
    have l := (s.up (x:=a+1) (by omega)).no0
    exact reply y (σ.foot f l (room.after s.toParams s.paid u p s.z (by omega)) (f.blunt l
      (s.none1 s.how p s.z) (.inl (by unfold totalB; omega))))
  exact σ.oddReply s.toDeck s.paid u p (by omega) s.z (by omega) (by omega) rfl s.one d
    (by intro j q b; omega)
end
end Layers

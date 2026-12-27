import NearLineMiddlePassTowerWin
import NearLineMiddlePassA
namespace NearPass
open Interval NearRim
noncomputable section
variable {a c x : Nat} {P : Board}

def rowBC (a c : Nat) (P : Board) :=
  ∀ z, a≤z → z<2*a+(c-2) → P z

theorem cutCount {l r : Nat} (d : l≤x) (e : x<r)
    (f : ∀ z, l≤z → z<r → (P z ↔ z≠x)) : pop P l r + 1 = r-l := by
  rw [←popfull (P:=allPts) (l:=l) (r:=r) (fun _ _ _=>True.intro)]
  exact popDrop d e True.intro (by intro z j k;exact (f z j k).trans (and_iff_right True.intro).symm)

theorem initialOdd (s : Size a c) (g : closed a c P) (f : allA a c P)
    (h : rowBC a c P) (u : a<x) (w : x<a+(c-2)) (t : (x-a)%2=1) :
    goodAt a c off (cut a c P x) (c-2) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have p := h x (by omega) (by omega)
  have v : cut a c P x (c-2) := survives (f _ (by omega) (.inl (by omega))) (by omega) (by omega)
  let Q := duo a c P x (c-2)
  have b : Tower a c Q := by
    refine ⟨(g.cutAt (Nat.zero_le _)).cutAt (Nat.zero_le _),?_⟩
    intro z r
    have := r.2; unfold D at this;omega
  have n : ground a Q%2=1 := by
    have := ground_one (by omega : c-2<a) v c
    rw [ground_zero (x:=x) (by omega)] at this
    have := countA s g f
    unfold Q duo;omega
  have l : lowB a c Q%2=1 := by
    have k : pop Q a (a+(c-2))+1=a+(c-2)-a := by
      apply cutCount (x:=x) (by omega) w
      intro z i j
      exact ⟨fun r e=>r.1.2 (.inl e.symm),fun k=>⟨⟨h _ i (by omega),by unfold D;omega⟩,by unfold D;omega⟩⟩
    unfold lowB; omega
  have e : lowC a c Q%2=1 := by
    have r : pop Q (2*a) (2*a+(c-2))=x+a-2*a := by
      rw [Gap.add _ (j:=x+a) (by omega) (by omega),
        popfull (P:=Q) (l:=2*a) (r:=x+a) (fun z i j=>
          ⟨⟨h _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩),
        pop0 (P:=Q) (l:=x+a) (by intro z i j d;apply d.1.2;unfold D;omega),Nat.add_zero]
    unfold lowC;omega
  have m : Q (2*a) := ⟨⟨h _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  exact ⟨v,towerWin s b (.inr ⟨⟨⟨h _ (by omega) (by omega),by unfold D;omega⟩,
    by unfold D;omega⟩,b.field.2.2 _ m _ (.inr (by omega)) (by unfold D;omega),l,n.trans (bit1 m).symm,e.trans (bit1 m).symm⟩)⟩

theorem penultimate (s : Size a c) (g : closed a c P) (f : allA a c P)
    (h : rowBC a c P) : goodAt a c off (cut a c P (2*a-2)) (c-3) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have v : cut a c P (2*a-2) (c-3) := survives (f _ (by omega) (.inl (by omega))) (by omega) (by omega)
  let Q := duo a c P (2*a-2) (c-3)
  have b : Tower a c Q := by
    refine ⟨(g.cutAt (Nat.zero_le _)).cutAt (Nat.zero_le _),?_⟩
    intro z r
    have := r.2; have := r.1.2; unfold D at *;omega
  have n : ground a Q%2=1 := by
    have := ground_one (by omega : c-3<a) v c
    rw [ground_zero (x:=2*a-2) (by omega)] at this
    have := countA s g f
    unfold Q duo;omega
  have count (i : Nat) (t : i=a ∨ i=2*a) : pop Q i (i+(c-2))%2=1 := by
    rw [Gap.add _ (j:=i+(c-3)) (by omega) (by omega),
      popfull (P:=Q) (l:=i) (r:=i+(c-3)) (fun z j k=>
        ⟨⟨h _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩),
      pop0 (P:=Q) (l:=i+(c-3)) (by intro z j k d;apply d.2;unfold D;omega)]
    omega
  have m : Q (2*a) := ⟨⟨h _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  exact ⟨v,towerWin s b (.inr ⟨⟨⟨h _ (by omega) (by omega),by unfold D;omega⟩,
    by unfold D;omega⟩,b.field.2.2 _ m _ (.inr (by omega)) (by unfold D;omega),
    count _ (.inl rfl),n.trans (bit1 m).symm,(count _ (.inr rfl)).trans (bit1 m).symm⟩)⟩

#print axioms initialOdd
#print axioms penultimate
end
end NearPass

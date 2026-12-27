import CrestPassDawnLone
import ZeroPassOddLow
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Screen.Coast.Narrow
set_option maxRecDepth 5000
namespace Dawn


def Clear (a k m i : Nat) (P : Board) := First a m i P ∧
  ∀ j, 1≤j → j≤m → P (3*a+(k+j))

theorem dual (_s : Bounds a c k m) (p : P (3*a+i)) (l : 1≤i) (u : i<a) :
    hs a (cut a c P (3*a+i))=hs a P+1 := by
  have b:=popDrop (P:=CrestPass.hole a (cut a c P (3*a+i))) (Q:=CrestPass.hole a P) l
    (show i<a+1 by omega) (fun q=>q.2 (.inl rfl)) (by
      intro y l v;unfold CrestPass.hole cut
      by_cases e : y=i
      · subst y;simp [p,D]
      rw [and_iff_left (by unfold D;omega : ¬D a c (3*a+i) (3*a+y)),and_iff_left e])
  exact b.symm

theorem stand (s : Bounds a c k m) (h : Shelf a c k m P)
    (v : First a m i P) (cap : ∀ t, P t → t<4*a) : Loss a c off P :=
  dawn s h.f h.zero cap h.low
    (by rw [pop0 (by intro t l u p;exact p (h.mid t (by omega) (by omega)))];omega) v

theorem bridge (s : Bounds a c k m) (h : Shelf a c k m P)
    (v : First a m i P) (l : k<x) (u : x<a) (p : P (3*a+x)) :
    Answer a c P (3*a+x) (3*a+(m+1)) := by
  have :=s.w;have :=s.l;have :=s.sum;have :=s.offset
  let R:=duo a c P (3*a+x) (3*a+(m+1))
  have r : cut a c P (3*a+x) (3*a+(m+1)):=⟨h.mid _ (by omega) (by omega),by unfold D;omega⟩
  have f:=kept s.toSize h.f (x:=3*a+x) (y:=3*a+(m+1)) (by omega) (by omega)
  have q0 : R (3*a) := ⟨⟨h.zero,by unfold D;omega⟩,by unfold D;omega⟩
  have z : First a m i R := by
    obtain ⟨l',u',e,t,g⟩:=v
    exact ⟨l',u',e,⟨⟨t,by unfold D;omega⟩,by unfold D;omega⟩,fun j w y d=>g j w y d.1.1⟩
  have low : hs a R%2=0 := by
    unfold R duo;rw [dual s r (by omega) (by omega),dual s p (by omega) u];have :=h.low;omega
  have cap (t) (g : R t) : t<4*a := by
    apply Nat.lt_of_not_ge;intro b;have :=h.cap _ g.1.1 b;exact g.2 (by unfold D;omega)
  refine ⟨p,r,dawn s f q0 cap low ?_ z⟩
  rw [popSingle (x:=m+1) (by omega) (by omega) (fun p=>p.2 (.inl rfl)) (by
    intro j r u p;apply Classical.byContradiction;intro z
    exact p ⟨⟨h.mid j (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩)]
  omega

theorem clearLow (s : Bounds a c k m) (h : Shelf a c k m P)
    (v : Clear a k m i P) (l : 3≤x) (u : x≤m) (p : P (3*a+x))
    (top : ∃ y, 4*a≤y ∧ cut a c P (3*a+x) y) :
    ∃ j, Answer a c P (3*a+x) (3*a+j) := by
  have :=s.w;have :=s.l;have :=s.sum;have :=s.offset
  let T:=cut a c P (3*a+x)
  have nonzero : pop T (4*a) (5*a) ≠0 := by
    obtain ⟨y,r,g⟩:=top
    have :=h.cap _ g.1 r
    have :=monoPop (l:=4*a) T (by omega : y+1≤5*a)
    rw [grow _ r,bit1 (show T y from g)] at this;omega
  obtain ⟨y,r,t,q,d⟩:=popMin nonzero
  have :=h.cap _ q.1 r
  obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a+k≤y)
  have j : x<b := by have g:=q.2;unfold D at g;omega
  obtain ⟨z,n',g,e⟩ : ∃ z, b-1≤z ∧ z≤b ∧ z%2=0 := ⟨b-b%2,by omega⟩
  let R:=duo a c P (3*a+x) (3*a+(k+z))
  have a' : cut a c P (3*a+x) (3*a+(k+z)):=⟨v.2 _ (by omega) (by omega),by unfold D;omega⟩
  have cap (t) (g : R t) : t<4*a := by
    apply Nat.lt_of_not_ge;intro y
    have :=h.cap _ g.1.1 y
    have a₀ : 4*a+k+b≤t := Nat.le_of_not_gt fun w=>d t y w g.1
    exact g.2 (by unfold D;omega)
  have low : hs a R%2=0 := by
    unfold R duo;rw [dual s a' (by omega) (by omega),dual s p (by omega) (by omega)]
    have :=h.low;omega
  have q0 : R (3*a) := ⟨⟨h.zero,by unfold D;omega⟩,by unfold D;omega⟩
  have high (j) (l : z<j) (u : j<a) : R (3*a+j) ↔ j≠k+z := by
    have y : P (3*a+j) := by
      by_cases e : j≤k
      · obtain ⟨l,r⟩:=(Gap.physicalD s.region).mp
          (show D a c (3*a+j) (4*a+k+b) by unfold D;omega)
        exact h.f.ok.2 _ q.1 _ (fullAfter s.region (by omega : 2*a≤3*a) j) l r
      rw [show j=k+(j-k) by omega];exact v.2 _ (by omega) (by omega)
    unfold R;rw [duo_eq,and_iff_right y];unfold Gone D;omega
  exact ⟨_,p,a',lone s (kept s.toSize h.f (by omega) (by omega)) q0 cap low
    (by omega) (by omega) e high (fun j l u=>(high _ (by omega) (by omega)).mpr (by omega))⟩

#print axioms clearLow
#print axioms bridge
end Dawn

end
end Screen.DuoPass.FifthHigh

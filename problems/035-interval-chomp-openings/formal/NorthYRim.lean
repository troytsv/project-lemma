import NorthYLast
namespace Screen.DuoPass.Y
open Interval Current Current.Wide Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t n r u : Nat} {P Q : Board}
set_option maxHeartbeats 1600000
set_option maxRecDepth 4500

theorem fixed {g : Nat → Slot} (w : ∀ j, n<j → j≤n+(1+2*r) → g j=Profile.both)
    (b : x=12 ∨ x=9) : CrestRead.outside n g r x=if x=12 then 7 else 13 := by
  induction r with
  | zero =>
    rw [CrestRead.outside,w _ (by omega) (by omega)]
    rcases b with rfl|rfl <;> decide +kernel
  | succ r ih =>
    rw [CrestRead.outside,w _ (by omega) (by omega),w _ (by omega) (by omega),
      show shrink Profile.both Profile.both x=x by rcases b with rfl|rfl <;> decide +kernel]
    exact ih fun j l v=>w _ l (by omega)

theorem outCheck {g : Nat → Slot} (l : n+3≤k) (e : n+(1+2*r)=k)
    (w : ∀ j, n<j → j<k → g j=Profile.both) (b : g k=if t<n then dark else Profile.both) :
    CrestRead.outside n g r 3=if t<n then 13 else 7 := by
  cases r with
  | zero => omega
  | succ r =>
    rw [CrestRead.outside,show n+(1+2*r+2)=k by omega,b,w _ (by omega) (by omega)]
    by_cases u:t<n
    · rw [ite_eq_left u,ite_eq_left u,show shrink dark Profile.both 3=9 by decide +kernel,
        fixed (fun _ d v=>w _ d (by omega)) (.inr rfl)]
      decide
    rw [ite_eq_right u,ite_eq_right u,show shrink Profile.both Profile.both 3=12 by decide +kernel,
      fixed (fun _ d v=>w _ d (by omega)) (.inl rfl)]
    decide

def select (a k m i t v : Nat) :=
  if t<m then 2*a+k else if i=2 then 2*a+k+1 else 3*a+k+v

def regionY (a c k m i t v : Nat) (P : Board) :=
  duo a c P (2*a+k+t) (select a k m i t v)

theorem terrain (s : Size a c k m) (e : m%2=0) (w : 3*m≤k+1)
    (p : Core a c m i P) (l : i<t) (d : t≤m) (h : mate i x) :
    cut a c P (2*a+k+t) (select a k m i t x) ∧
    (∀ z, 4*a+k+i+1≤z → z<5*a → D a c (2*a+k+t) z ∨ D a c (select a k m i t x) z) ∧
    (∀ j, j<a → (regionY a c k m i t x P (2*a+j) ↔
       j≠k+t ∧ (if t<m then j≠k else i≠2 ∨ j≠k+1))) ∧
    (∀ j, j<a → (regionY a c k m i t x P (3*a+j) ↔
       j≠1 ∧ j≠i ∧ j<k+t ∧ (if t<m then j<k else if i=2 then j<k+1 else j≠k+x))) := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=p.low;unfold mate at h
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · unfold select;split
    · exact p.f.haveAt _ (by omega) (by omega)
    split
    · exact p.f.haveAt _ (by omega) (by omega)
    rw [Nat.add_assoc,p.q _ (by omega)];omega
  · unfold select D;repeat' first | split | omega
  · intro z b r;unfold select D;repeat' first | split | omega
  · intro j u;rw [regionY,duo_eq,and_iff_right (p.f.haveAt _ (by omega) (by omega))]
    unfold Gone D select;repeat' first | split | omega
  intro j u;rw [regionY,duo_eq,p.q _ u]
  unfold Gone D select;repeat' first | split | omega
#print axioms terrain
end
end Screen.DuoPass.Y

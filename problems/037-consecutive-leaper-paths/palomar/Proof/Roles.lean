module

public import Proof.Fabric

@[expose] public section

namespace Thin.Wide.Fabric
open Site

variable {r n a i x k : Nat} {l t : Int}
variable (F : Fabric r n a l t)

def Spot (F : Fabric r n a l t) (k i : Nat) (x : Int) :=
  k<r ∧ k≤i ∧ i≤k+1 ∧ Joint (F.R k) x ∧
    ∀ j, j<r → j≤i → i≤j+1 → k≠j → Passive (F.R j) x

theorem spots {u : Int} (hi : i ≤ r) (b : inside r l t u)
    (col : u%2=lineParity a l i) :
    (∃ k, F.Spot k i u) ∨
      (0<i ∧ i<r ∧ Port (F.R (i-1)) u ∧ Port (F.R i) u) := by
  have hr := F.large
  by_cases h0 : i=0
  · subst i
    exact .inl ⟨0,by omega,by omega,by omega,F.top.main u b col,fun j _ _ _ _ => by omega⟩
  by_cases he : i=r
  · subst i
    exact .inl ⟨r-1,by omega,by omega,by omega,F.bot.main u b col,fun j _ _ _ _ => by omega⟩
  have b0 : i=1 → u%2≠lineParity a l 0 := by unfold lineParity at *; omega
  have b1 : i=r-1 → u%2≠lineParity a l r := by unfold lineParity at *; omega
  by_cases c : core r u
  · right
    have mid (s : Nat) (lo : 1≤s) (up : s+1<r) : Port (F.R s) u := by
      by_cases e : s=1
      · subst s; exact F.join.port _ c
      exact (F.middle s (by omega) up).port _ c
    refine ⟨by omega,by omega,?_,?_⟩
    · by_cases h : i=1
      · rw [show i-1=0 by omega]; exact F.top.port _ c (b0 h)
      exact mid _ (by omega) (by omega)
    by_cases h : i=r-1
    · rw [h]; exact F.bot.port _ c (b1 h)
    exact mid _ (by omega) (by omega)
  left
  have other (h : 2≤i) : Passive (F.R i) u := by
    by_cases e : i=r-1
    · rw [e]; exact F.bot.absent _ c (b1 e)
    exact (F.middle _ h (by omega)).absent _ c (by unfold lineParity at *; omega)
  by_cases h : i=1
  · refine ⟨1,by omega,by omega,by omega,F.join.main _ b c,?_⟩
    intro j a' b' c' d'
    rw [show j=0 by omega]
    exact F.top.absent _ c (b0 h)
  refine ⟨i-1,by omega,by omega,by omega,?_,?_⟩
  · by_cases h' : i=2
    · rw [show i-1=1 by omega]; exact F.join.main _ b c
    exact (F.middle _ (by omega) (by omega)).main _ b c
      (by rw [show i-1+1=i by omega]; exact col)
  intro j a' b' c' d'
  rw [show j=i by omega]
  exact other (by omega)

theorem mark_pin (h : k<r) (b : k≤i) (c : i≤k+1) (d : (i+x)%2=a)
    {y : Int} (p : pin (F.R k) ((x:Int)-l) y) :
    F.edge (mark i x) (aux k (y+l).toNat) := by
  have hy := (p.label (F.sound h)).2.1
  unfold inside at hy
  exact ⟨h,b,c,d,by rwa [show (((y+l).toNat:Int)-l)=y by omega]⟩

theorem degree {u} (m : F.node u) :
    ∃ v w, v≠w ∧ ∀ z, F.edge u z ↔ z=v ∨ z=w := by
  cases u with
  | aux => exact F.auxiliary m
  | mark i x =>
    obtain ⟨hi,hx,par⟩ := m
    have length := F.length
    have b : inside r l t ((x:Int)-l) := by unfold inside; omega
    have c : ((x:Int)-l)%2=lineParity a l i := by unfold lineParity; omega
    rcases F.spots hi b c with ⟨k,h,g,z,⟨y,w,ne,N⟩,others⟩|⟨lo,up,⟨y,A⟩,⟨w,B⟩⟩
    · have py := (N y).mpr (.inl rfl)
      have pw := (N w).mpr (.inr rfl)
      refine ⟨aux k (y+l).toNat,aux k (w+l).toNat,?_,fun v => ⟨?_,?_⟩⟩
      · intro e
        have eq := (aux.inj e).2
        have cy := (py.label (F.sound h)).2.1
        have cw := (pw.label (F.sound h)).2.1
        unfold inside at cy cw
        omega
      · cases v with
        | mark => exact False.elim
        | aux j col =>
          rintro ⟨a',b',c',_,t'⟩
          have e : k=j := by
            exact Classical.byContradiction fun d => others j a' b' c' d _ t'
          have := (N _).mp (e.symm ▸ t')
          simp only [aux.injEq]
          omega
      rintro (rfl|rfl)
      · exact F.mark_pin h g z par py
      exact F.mark_pin h g z par pw
    refine ⟨aux (i-1) (y+l).toNat,aux i (w+l).toNat,?_,fun v => ⟨?_,?_⟩⟩
    · intro e; have := (aux.inj e).1; omega
    · cases v with
      | mark => exact False.elim
      | aux j col =>
        rintro ⟨_,e,f,_,s⟩
        simp only [aux.injEq]
        rcases (show j=i-1 ∨ j=i by omega) with h|h
        · have := (A _).mp (h ▸ s); omega
        have := (B _).mp (h ▸ s); omega
    rintro (rfl|rfl)
    · exact F.mark_pin (by omega) (by omega) (by omega) par ((A y).mpr rfl)
    exact F.mark_pin (by omega) (by omega) (by omega) par ((B w).mpr rfl)

end Thin.Wide.Fabric

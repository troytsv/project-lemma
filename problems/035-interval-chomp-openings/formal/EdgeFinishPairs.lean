import EdgePassDefs
namespace Rim.EdgeFinish
open Interval EdgePass
noncomputable section
variable {a c x y z i j : Nat} {P Q : Board}

set_option maxHeartbeats 1000000


def leftPair (a c x y : Nat) :=
  Adj 4 c x y ∨ Adj (c+1) (a+4-2*c) x y ∨ Adj (2*a+4-c) (2*a) x y

def leftFixed (a c x : Nat) := pin a x ∨ x=c ∨ x=a+2

structure Lone (a c : Nat) (P : Board) : Prop extends Floor a c P where
  keep : Kept P (leftPair a c)
  last : P c
  minus : P (a+2)
  zone : ∀ x, P x → (x<a+4-2*c ∧ x≠3) ∨ pin a x ∨ x=a+2 ∨ high a c x

theorem Lone.parity (s : Size a c) (u : Lone a c P) :
    N c P%2=1 ∧ O a c P%2=0 ∧ Z a c P=1 ∧ edge a P=0 := by
  have := s.even; have := s.odd; have := s.width; have := s.offset
  have v := evenBlock (P:=P) (l:=4) (r:=c) (by omega) (fun _ _ h => u.keep _ _ (.inl h))
  have f : ∀ z, a≤z → z<a+c+1 → P z → z=a+2 := by
    intro z l r p
    have h := u.zone _ p; unfold pin high at h; omega
  refine ⟨?_,evenBlock (by omega) (fun _ _ h => u.keep _ _ (.inr (.inl h))),
    popSingle (by omega) (by omega) u.minus (fun z l r => f z (by omega) r),?_⟩
  · have no : ¬P 3 := by intro p; have h := u.zone _ p; unfold pin high at h; omega
    have k := pop0 (P:=P) (l:=3) (r:=4) (by intro z l r; rwa [show z=3 by omega])
    unfold N
    rw [pop,ite_eq_left (show 3≤c by omega),bit1 u.last,popAdd _ (show 3≤4 by decide)
      (show 4≤c by omega),k]
    omega
  unfold edge
  rw [bit0 (show ¬P a by intro p; have := f a (by omega) (by omega) p; omega),
      bit0 (show ¬P (a+1) by intro p; have := f (a+1) (by omega) (by omega) p; omega)]

theorem leftStep (s : Size a c) (u : Lone a c P) (h : leftPair a c x y) :
    Lone a c (duo a c P x y) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd
  unfold leftPair Adj at h
  have e : y=x+1 := by omega
  have v : ¬pin a x ∧ ¬pin a y := by unfold pin; omega
  refine ⟨(u.toFloor.after s v.1).after s v.2,?_,(duo_eq ..).mpr ⟨u.last,?_⟩,
    (duo_eq ..).mpr ⟨u.minus,?_⟩,fun _ p => u.zone _ p.1.1⟩
  · intro i j k
    rw [duo_eq,duo_eq,u.keep _ _ k,neighboring s e,neighboring s e]
    apply and_congr_right; intro _
    unfold leftPair Adj at k
    rcases h with h|h|h <;> rcases k with k|k|k <;> omega
  all_goals rw [neighboring s e]; omega

theorem loneGood (s : Size a c) (u : Lone a c P) : Good a c P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd
  have b : bounded P := by
    exact ⟨2*a, fun z p => by have h := u.zone z p; unfold pin high at h; omega⟩
  apply strategy _ _ b u
  intro Q v
  obtain ⟨n,o,z,e⟩ := v.parity s
  refine ⟨by rintro (k|⟨_,_⟩); exact k (v.toFloor.quiet s); omega,?_⟩
  intro x p
  have r := v.zone _ p
  by_cases f : pin a x
  · left; left
    rcases f with f|⟨l,g⟩
    · by_cases w : x=0
      · subst x; exact pin0 s v.toFloor
      intro k
      rcases pinXY s v.toFloor (x:=x) (by omega) k with ⟨_,_,b⟩|⟨_,_,_⟩
      · unfold edge at e; omega
      omega
    exact pinQ s v.toFloor l g (.inr e)
  by_cases k : x=a+2
  · subst x
    left; right
    have same : N c (cut a c Q (a+2))=N c Q := cPop (by omega) (by omega)
    have d : Z a c (cut a c Q (a+2))+1=Z a c Q := dPop (by omega) (by omega) (by omega) p
    rw [sameFlag s (by omega),v.toFloor.sum]; omega
  by_cases j : x=c
  · subst x
    apply solved v.minus (by unfold D; omega)
    apply ground s
    have t := (v.toFloor.after s f).after s (x:=a+2) (by unfold pin; omega)
    refine ⟨⟨t,?_⟩,?_⟩
    · intro y hy
      have l := v.zone _ hy.1.1
      unfold pin high at l
      unfold duo cut D at hy; omega
    have nn := nStep s (by omega) (by omega) p
    have nn' : N c (duo a c Q c (a+2)) = N c (cut a c Q c) := cPop (by omega) (by omega)
    have oo : O a c (cut a c Q c)=O a c Q := cPop (by omega) (by omega)
    have oo' : O a c (duo a c Q c (a+2))=O a c (cut a c Q c) := cPop (by omega) (by omega)
    have ee : edge a (duo a c Q c (a+2))=0 := by
      unfold duo
      rw [sameEdge s (by omega) (by unfold rim; omega),sameEdge s (by omega) (by unfold rim; omega),e]
    have zz : Z a c (duo a c Q c (a+2))=0 := by
      apply pop0; intro i l m b
      have h := v.zone i b.1.1
      unfold pin high at h; unfold duo cut D at b; omega
    apply Line.one <;> first | exact goneToe s | omega
  have on : On (leftPair a c) x := by
    unfold high pin at r; unfold pin at f
    have w : (4≤x ∧ x<c) ∨ (c+1≤x ∧ x<a+4-2*c) ∨ high a c x := by unfold high; omega
    rcases w with w|w|w
    · exact extend (fun _ _ t => .inl t) (block w (by omega))
    · exact extend (fun _ _ t => .inr (.inl t)) (block w (by omega))
    exact extend (fun _ _ t => .inr (.inr t)) (block w (by omega))
  obtain ⟨i,j,h,rfl|rfl⟩ := on
  · apply reply ((v.keep _ _ h).mp p) _ (leftStep s v h)
    unfold leftPair Adj at h; unfold D; omega
  apply reply ((v.keep _ _ h).mpr p) (by unfold leftPair Adj at h; unfold D; omega)
  rw [swapped]; exact leftStep s v h

#print axioms loneGood

end
end Rim.EdgeFinish

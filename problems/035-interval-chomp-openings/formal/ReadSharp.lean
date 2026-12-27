import LastReefClose
import ReadLarge

namespace CheckSharp
open JournalSix Interval Onset EvenG.LastFront

theorem list {c:Nat} (lo:10≤c) (ev:c%2=0) (t:Nat) :
    (correctFrom c t ↔ 4*c≤t+3) ∧ (startsAt c t ↔ 4*c≤t+3) :=
  sharpAt (fun _ w=>CheckLarge.law lo w) (by omega) ev (Reef.low (by omega) ev) t

theorem slope {p q d e:Nat} (den:0<q) :
    eventual p q d e ↔ 4*q<p ∨ (4*q=p ∧ e<4*q+d) :=
  slopeAt (fun _ _ l _ _ w=>CheckLarge.law l w) (fun _ _ o=>Reef.low (by omega) o) den

theorem raw : (∀ a c : Nat, 8≤c → c%2=0 → a+4=4*c →
    Physical.Lost a c (fun x=>0<x ∧ ∃ L:List Nat, L.sum=x ∧ ∀ g∈L, a≤g ∧ g≤2*a-c)) ∧
    (∀ c t : Nat, 10≤c → c%2=0 →
      ((∀ a, c<a → t≤a → ∃ x, Physical.start a c x) ↔ 4*c≤t+3)) ∧
    (∀ p q d e : Nat, 0<q →
      ((∃ n, ∀ a c, n≤c → c<a → c%2=0 → a%2=0 → p*c+d≤q*a+e →
          ∃ x, Physical.start a c x) ↔ 4*q<p ∨ (4*q=p ∧ e<4*q+d))) := by
  have move {a c:Nat} (lt:c<a) :
      (∃ x, Physical.start a c x) ↔ Wins a c .A (S a c) := by
    constructor
    · rintro ⟨x,p⟩
      obtain ⟨h,u,v⟩:=(Physical.equiv lt).mpr p
      exact .choose x h u v
    intro h;cases h with
    | choose x p u v=>exact ⟨x,(Physical.equiv lt).mp ⟨p,u,v⟩⟩
  refine ⟨?_,?_,?_⟩
  · intro a c lo ev w
    have lt:c<a:=by omega
    have z:=(Physical.loses lt S.empty).mp (Reef.loses lo ev w).1
    rw [show Physical.positive (S a c)=Physical.Board a c by
      funext y;exact propext (and_congr_right fun _=>Physical.monoid lt)] at z
    exact z
  · intro c t lo ev
    rw [←(list lo ev t).1]
    exact ⟨fun h a lt v=>iff_of_true ((move lt).mp (h a lt v)) (by unfold winner;omega),
      fun h a lt v=>(move lt).mpr ((h a lt v).mpr (by unfold winner;omega))⟩
  intro p q d e den
  rw [←slope den]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n+10,fun a c l lt ec ea w=>iff_of_true
      ((move lt).mp (h a c (by omega) lt ec ea w)) (by unfold winner;omega)⟩
  rintro ⟨n,h⟩
  exact ⟨n+10,fun a c l lt ec ea w=>(move lt).mpr
    ((h a c (by omega) lt ec ea w).mpr (by unfold winner;omega))⟩

#print axioms list
#print axioms slope
#print axioms raw
end CheckSharp

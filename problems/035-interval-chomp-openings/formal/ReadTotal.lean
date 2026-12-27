import MenuSharp

namespace CheckTotal
open Physical JournalSix

def guards (a c : Nat) (B : Nat → Prop) :=
  ∀ x, Board a c x → ¬start a c x → ∃ y, B y ∧ take a c (Board a c) x y ∧
    Lost a c (take a c (take a c (Board a c) x) y)

theorem chart {a c : Nat} (h : c<a) (B : Nat → Prop) :
    Twins.Core a c B ↔ guards a c B := by
  have e : positive (S a c) = Board a c := by
    funext x;apply propext;unfold positive Board;rw [monoid h]
  have b (x y : Nat) (p : 0<x) : Twins.Answer a c x y ↔
      take a c (Board a c) x y ∧ Lost a c (take a c (take a c (Board a c) x) y) := by
    rw [←e,←move h,←move h]
    by_cases n : y=0
    · subst y;simp [Twins.Answer,positive]
    have z : remaining a c (remaining a c (S a c) x) y 0 :=
      ⟨⟨.empty,by rintro ⟨_,_,_⟩;omega⟩,by rintro ⟨_,_,_⟩;omega⟩
    rw [←loses h z];exact and_assoc.symm
  constructor
  · rintro u x ⟨p,t⟩ d
    obtain ⟨y,g,s⟩ := u x p ((monoid h).mpr t) (mt (equiv h).mp d)
    exact ⟨y,g,(b x y p).mp s⟩
  intro u x p t d
  obtain ⟨y,g,s⟩ := u x ⟨p,(monoid h).mp t⟩ (mt (equiv h).mpr d)
  exact ⟨y,g,(b x y p).mpr s⟩

theorem raw : ∀ a c : Nat, 0<c → c<a → a%2=1 → c%2=1 →
    (∀ x, start a c x ↔ a≤x ∧ x+c≤2*a ∧ x%2=1) ∧
    guards a c (fun y => y=a ∨ y=2*a-c ∨
      y=(if 2*c≤a+1 then 2*a else (1+a/(a-c))*a) ∨
      y=(if 2*c≤a+1 then 3*a else (1+a/(a-c)%2)*(a+(a-c))-1)) ∧
    (3≤c → 2*c<a → ∀ i j k, ¬guards a c (fun y => y=i ∨ y=j ∨ y=k)) ∧
    (2*c≤a+1 → ((∃ i j k, guards a c (fun y => y=i ∨ y=j ∨ y=k)) ↔ c=1 ∨ a+1=2*c)) := by
  intro a c p t oa oc
  refine ⟨fun x => ?_, (chart t _).mp (Twins.smallCore p t oa oc),?_,?_⟩
  · rw [←equiv t,Twins.entire p t oa oc]
  · intro b u i j k
    exact mt (chart t _).mpr (Twins.sharp ⟨oc,oa,b,u⟩ i j k)
  intro r
  simp only [←chart t]
  exact Twins.less ⟨p,t,r⟩ oa oc

#print axioms raw
#print axioms chart
#print axioms Twins.entire
#print axioms Twins.Room.fourReplies
end CheckTotal

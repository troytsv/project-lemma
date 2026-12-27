import MenuContact
namespace Twins
open JournalSix Fixed Interval
noncomputable section
variable {a c i k h q d n u t j v w : Nat} {P : Board}

open Gap
variable {x y z b e : Nat}

def Core (a c : Nat) (B : Nat → Prop) :=
  ∀ x, 0<x → S a c x → ¬opening a c x → ∃ y, B y ∧ Answer a c x y

theorem smallCore (hc : 0<c) (lt : c<a) (oa : a%2=1) (oc : c%2=1) :
    Core a c (fun y => y=a ∨ y=2*a-c ∨ y=hi a c ∨ y=lo a c) :=
  fun _ p q => menu hc lt oa oc ⟨p,q⟩

theorem Room.fourReplies (m : Room a c) {B : Nat → Prop} (h : Core a c B) :
    ∃ u v w z, B u ∧ B v ∧ B w ∧ B z ∧ u≠v ∧ u≠w ∧ u≠z ∧ v≠w ∧ v≠z ∧ w≠z := by
  have := m.big;have := m.three;have := m.oc;have := m.oa
  have get (x : Nat) (b : x=a+1 ∨ x=a+c ∨ x=2*a ∨ x=3*a-1) : ∃ y, B y ∧ Answer a c x y :=
    h x (by omega) ((member m.reg _).mpr (by omega))
      (by rw [entire m.reg.1 m.reg.2.1 m.oa m.oc];omega)
  obtain ⟨u,pu,ru⟩ := get (a+1) (by omega)
  obtain ⟨v,pv,rv⟩ := get (a+c) (by omega)
  obtain ⟨w,pw,rw⟩ := get (2*a) (by omega)
  obtain ⟨z,pz,rz⟩ := get (3*a-1) (by omega)
  have eu := m.left ru
  have ev := m.mid rv
  have ew := m.ends (.inl rfl) rw (m.firstWall rw)
  have vz : v≠z := by
    rintro rfl
    exact unshared m.reg (m.gen (j:=c) (by omega)) (by omega) (by unfold D;omega)
      rv (by unfold D;omega) rz
  have ez := m.ends (.inr rfl) rz
  have nz := m.noThree rz
  by_cases b : z<2*a
  · have := ez b
    exact ⟨u,v,w,z,pu,pv,pw,pz,by omega,by omega,by omega,by omega,vz,by omega⟩
  exact ⟨u,v,w,z,pu,pv,pw,pz,by omega,by omega,by omega,by omega,vz,by omega⟩

theorem sharp (m : Room a c) (i j k : Nat) :
    ¬Core a c (fun y => y=i ∨ y=j ∨ y=k) := by
  intro h
  obtain ⟨u,v,w,z,pu,pv,pw,pz,r⟩ := m.fourReplies h
  grind

theorem less (r : Region a c) (oa : a%2=1) (oc : c%2=1) :
    (∃ i j k, Core a c (fun y => y=i ∨ y=j ∨ y=k)) ↔ c=1 ∨ a+1=2*c := by
  obtain ⟨hc,lt,t⟩ := r
  constructor
  · rintro ⟨i,j,k,h⟩
    apply Classical.byContradiction
    intro n
    exact sharp ⟨oc,oa,by omega,by omega⟩ i j k h
  intro b
  refine ⟨a,2*a-c,if c=1 then 2*a else 3*a,?_⟩
  intro x p s w
  by_cases hi : 2*a≤x
  · rcases higher hc lt oa oc s hi with h|h
    · exact ⟨_,.inl rfl,h⟩
    exact ⟨_,.inr (.inl (by omega)),h⟩
  have := Fixed.small s
  rw [entire hc lt oa oc] at w
  let i := x-a
  have e : x=a+i := by unfold i;omega
  rw [e]
  have r : Region a c := ⟨hc,lt,t⟩
  refine ⟨_,.inr (.inr rfl),?_⟩
  unfold Answer
  rw [del r,del r]
  split
  · exact ⟨by omega,wide r oa oc (by omega) (by omega) (by omega)⟩
  exact ⟨by omega,narrow r oa oc (by omega) (by omega) (by omega)⟩

#print axioms less
#print axioms smallCore
#print axioms sharp


end
end Twins

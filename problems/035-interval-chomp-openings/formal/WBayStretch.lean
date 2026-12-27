import WBayInterface
namespace Current.Wide.Bay
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m e : Nat} {P Q : Pos} {l : List Ink}

def erase (a p n : Nat) (P : Pos) (x y : Nat) := (P y ∧ ¬small a p n x y) ∧ y<2*a

variable {w l r : List Tile} {d : Tile}

theorem stretch (z : Canvas a p n g (l++d::r)) (s : d.d.site=true)
    (b : row p n d.x) (h : d.x<2*a) :
    run (boil (feed P)) r (hop d.t false (run (wet (feed P)) l 3))=
    run (feed (erase a p n P d.x)) (l++d::r) 3 := by
  have bit (R : Pos) (j : Tile) (c : j.d.site=true) : feed R j=true ↔ R j.x := by
    simp [feed,c]
  have mr := (z.kind d (by simp) s).1.mpr b
  have k : d.d=tagR := of_decide_eq_true mr
  have o := z.order
  rw [List.pairwise_append,List.pairwise_cons] at o
  have v : ∀ j∈l, wet (feed P) j=feed (erase a p n P d.x) j := by
    intro j m
    have r : j∈l++d::r := by simp [m]
    by_cases c : j.d.site=true
    · have t := (o.2.2 j m d (by simp) c s).2
      rw [k] at t
      have no : ¬small a p n d.x j.x := by simp [t,Role.back,tagR]
      apply Bool.eq_iff_iff.mpr
      have q := (z.kind _ r c).2
      simp only [wet,Bool.and_eq_true,bit _ j c]
      simp [erase,no,show high j.d=false ↔ j.x<2*a by rw [Bool.eq_false_iff,ne_eq,q];omega]
    have u := (z.recoil j r (Bool.eq_false_iff.mpr c)).1
    simp [wet,feed,c,u]
  have u : ∀ j∈r, boil (feed P) j=feed (erase a p n P d.x) j := by
    intro j m
    have y : j∈l++d::r := by simp [m]
    by_cases c : j.d.site=true
    · have t := (o.2.1.1 j m s c).1
      rw [k] at t
      change small a p n d.x j.x ↔ j.d.ahead 4=true at t
      apply Bool.eq_iff_iff.mpr
      have q := (z.kind _ y c).2
      simp only [boil,Bool.and_eq_true,bit _ j c]
      have e : high j.d=false ↔ j.x<2*a := by rw [Bool.eq_false_iff,ne_eq,q];omega
      have u : j.d.ahead 4=false ↔ ¬small a p n d.x j.x := by rw [Bool.eq_false_iff,t]
      simp [erase,←u,e,and_assoc,and_left_comm,and_comm]
    obtain ⟨a₀,b₀⟩ := z.recoil j y (Bool.eq_false_iff.mpr c)
    simp [boil,feed,c,a₀,b₀]
  have self : small a p n d.x d.x := ⟨.inl rfl,by omega⟩
  have f : feed (erase a p n P d.x) d=false := by simp [feed,erase,s,self]
  rw [runAppend,run,f,runEq u,runEq v]

theorem Canvas.long (s : Size a p n g) (j : Canvas a p n g w) {e : Gate} (d : Bounds e w)
    (b : resident e ⟨3,3,false,false,false⟩) (v : accepts w 3 P)
    (u : arena a p n g x) (r : row p n x) (h : P x) :
    ¬accepts w 3 (erase a p n P x) := by
  obtain ⟨i,f,k,rfl⟩ := (j.full _).mpr u
  obtain ⟨l,t,rfl⟩ := List.append_of_mem f
  intro q
  have := s.left
  apply (d.guards b v).2
  exact ⟨l,i,t,rfl,(j.kind i (by simp) k).1.mpr r,by simp [feed,k,h],
    (stretch j k r (by unfold row at r;omega)).trans q⟩
#print axioms Canvas.long
end
end Current.Wide.Bay


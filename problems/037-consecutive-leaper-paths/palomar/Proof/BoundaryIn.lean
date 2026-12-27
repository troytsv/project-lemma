module

public import Proof.Account

@[expose] public section

namespace Thin.Loss
open ThinWrap Fold Crown
variable {r a j i : Int} {p q : Dot} {c : Corner} {B : Board r 2 a}

namespace Board
variable (B : Board r 2 a)

theorem north (c : Corner) (lo : 2≤j) (hi : j≤2*r-2) (odd : j%2=1) :
    B.grid (atC r c false 0 j) (atC r c false 1 (j-1)) ∧
    B.grid (atC r c false 0 j) (atC r c false 1 (j+1)) := by
  have e : H (markC r c 0 ((j+1)/2))=atC r c false 0 j := by
    rw [adjH,show 2*((j+1)/2)-1=j by omega];rfl
  have d := B.doubleM (p:=markC r c 0 ((j+1)/2)) (onY.mpr (by omega))
  rw [e] at d
  apply Crown.paired d
  intro x q
  obtain ⟨u,v,rfl⟩ := locate r c false x
  have h := at_box.mp (B.forest.step (B.forest.rev q)).1
  have k := at_diag.mp (B.forest.step q).2
  rw [at_eq,at_eq];omega

theorem rim (c : Corner) : B.grid (atC r c false 1 2) (atC r c false 0 3) :=
  B.forest.rev (B.north (j:=3) c (by decide) (by have := B.hr;omega) (by decide)).1

theorem front (v : 2≤j) (u : j≤r) (t : j%2=0)
    (e : B.grid (atC r c false 1 j) (atC r c false 2 i)) : j=2 := by
  by_cases b : j=2
  · exact b
  have := B.hr
  have f := (B.north (j:=j-1) c (by omega) (by omega) (by omega)).2
  have m := (B.north (j:=j+1) c (by omega) (by omega) (by omega)).1
  rw [show j-1+1=j by omega] at f
  rw [show j+1-1=j by omega] at m
  have z := B.forest.limit (B.forest.rev f) (B.forest.rev m) (by rw [ne_eq,at_eq];omega) e
  rw [at_eq,at_eq] at z
  omega

theorem second (c : Corner) :
    used r B.grid c true ↔ B.chosen (markC r c 1 1) (auxC r c 1 2) := by
  have := B.hr
  have e : used r B.grid c true ↔ B.grid (H (markC r c 1 1)) (Vsite (auxC r c 1 2)) := by
    rw [adjH,adjV];rfl
  exact e.trans ⟨B.actual,B.visit (onInk.mpr (by omega)) (onDia.mpr (by omega))⟩

end Board
namespace Account
variable (K : Account B)
include K

theorem back (v : 2≤j) (u : j≤r) (t : j%2=0)
    (x : 2≤i) (w : i=j-1 ∨ i=j+1)
    (e : B.grid (atC r c true 1 j) (atC r c true 2 i)) : j=2 := by
  have := B.hr
  let p := markC r c (j/2) 1
  let q := auxC r c ((i-1)/2) 2
  have p' : H p = atC r c true 1 j := by unfold p;rw [adjH,show 2*(j/2)=j by omega];rfl
  have q' : Vsite q = atC r c true 2 i := by unfold q;rw [adjV,show 2*((i-1)/2)+1=i by omega];rfl
  rw [← p',← q'] at e
  obtain ⟨d,source,_⟩ := K.origin (B.actual e) (onX.mpr (by omega)) (by rw [onY];omega)
  have alt : p.1=0 ∨ p.1=1 ∨ p.1=r ∨ p.1=r-1 := by
    rcases source with eq|eq <;> rw [eq] <;> simp only [markC,Crown.flip] <;> split <;> omega
  simp only [p,markC,Crown.flip] at alt;split at alt <;> omega

theorem bothSides (pin : deep r p) (out : ¬deep r q) (e : B.grid p q) :
    ∃ c s, used r B.grid c s ∧ p=atC r c s 2 3 ∧ q=atC r c s 1 2 := by
  obtain ⟨c,s,i,j,rfl,rfl,lo,hi,t,w,x⟩ :=
    spine B.hr (B.forest.step (B.forest.rev e)).1 pin (B.forest.step (B.forest.rev e)).2 out
  have b : j=2 := by
    cases s
    · exact B.front lo hi t (B.forest.rev e)
    exact K.back lo hi t x w (B.forest.rev e)
  subst j
  have z : i=3 := by omega
  subst i
  exact ⟨c,s,B.forest.rev e,rfl,rfl⟩

end Account
end Thin.Loss

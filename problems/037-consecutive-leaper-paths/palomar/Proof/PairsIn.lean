module

public import Proof.BoundaryIn

@[expose] public section

namespace Thin.Loss.Account
open ThinWrap Fold Crown
variable {r a : Int} {p q : Dot} {c : Corner} {B : Board r 2 a}
variable (K : Account B)

def spent (B : Board r 2 a) (c : Corner) := used r B.grid c true

theorem shadow (e : used r B.grid c false)
    (t : B.chosen p (auxC r c 0 2)) (m : p=markC r c 0 1 ∨ p=markC r c 1 1) : False := by
  have := B.hr
  have z : B.grid (Vsite (auxC r c 0 2)) (H p) :=
    B.forest.rev (B.visit (by rcases m with rfl|rfl <;> rw [onInk] <;> omega)
      (onDia.mpr (by omega)) t)
  rw [adjV] at z
  have w := B.forest.limit (B.rim c) e (by rw [ne_eq,at_eq];decide) z
  rcases m with rfl|rfl <;> rw [adjH,at_eq,at_eq] at w <;> omega

theorem first_through (e : used r B.grid c false) : spent B c := by
  have := B.hr
  have no : ¬B.chosen (markC r c 0 1) (auxC r c 0 2) := fun t => shadow e t (.inl rfl)
  exact (B.second c).mpr ((B.moved no).resolve_left (fun t => shadow e t (.inr rfl)))

include K

theorem blocked (e : spent B c) {i : Int} (hi : i=0 ∨ i=1) :
    ¬B.chosen (markC r c i 1) (auxC r c 0 2) := by
  intro w
  have u := (B.second c).mp e
  have eq := K.unique u (c:=c) ⟨.inr rfl,.inr rfl⟩ w
    ⟨by rcases hi with rfl|rfl;exact .inl rfl;exact .inr rfl,.inl rfl⟩
  have := key_eq.mp eq.2
  omega

theorem second_through (e : spent B c) : used r B.grid c false := by
  have := B.hr
  have d := K.full (q:=auxC r c 0 2) (onX.mpr (by omega))
  rw [adjV] at d
  apply (Crown.paired (x:=atC r c false 0 3) (y:=atC r c false 2 3) d ?_).2
  intro x t
  obtain ⟨u,v,rfl⟩ := locate r c false x
  have a := at_diag.mp (B.forest.step t).2
  have n : v≠1 := by
    intro b
    subst v
    have f := K.blocked e (i:=u/2) (by omega)
    apply f
    apply B.actual
    rw [adjH,adjV,show 2*(u/2)=u by omega]
    exact B.forest.rev t
  rw [at_eq,at_eq];omega

theorem allowed (e : spent B c) : live r a c :=
  (B.across (K.blocked e (.inl rfl))).1

theorem inner (u : deep r p) : Double B.grid p := by
  by_cases b : p.1%2=0
  · have z := toH (deep_box u) b
    have w : deep r (H (readH p)) := by rwa [z]
    exact z ▸ B.doubleM (deepH.mp w).1
  have z := toV (deep_box u) b
  have w : deep r (Vsite (readV p)) := by rwa [z]
  exact z ▸ K.full (deepV.mp w).1

theorem charged : r-2≤2*count (live r a) := by
  have := B.hr
  have layers : Layer (r-2) (spent B) (next r B.grid) := by
    apply B.forest.peel B.hr _ (fun _ u => K.inner u)
    · intro c s e
      cases s
      · exact K.second_through e
      exact e
    intro p q u v e
    obtain ⟨c,s,b,x,y⟩ := K.bothSides u v e
    refine ⟨c,s,?_,x,y⟩
    cases s
    · exact first_through b
    exact b
  have b := layers.cost (by omega)
  have t := (comparison (A:=live r a) (B:=spent B) (fun _ e => K.allowed e)).1
  omega

end Thin.Loss.Account

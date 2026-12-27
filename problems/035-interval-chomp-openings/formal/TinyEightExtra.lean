import TinyEightWall
namespace Interval.Eight.Regular
open Cube
set_option maxHeartbeats 700000
set_option maxRecDepth 120000
variable {a g j y z w : Nat} {P Q : Board}

abbrev bonus (g j:Nat) :=
  spot g j 13 14 55 ∧
  (j=9 ∨ j=10 →
    spot g j 2 4 3 ∧ spot g j 3 4 3 ∧ spot g j 13 14 41 ∧
    correct g j 13 43 false ∧ correct g j 4 11 true ∧
    ∀ z:Fin 14,6≤z.val→(z.val=13 ∨ z.val≠j) →
      (spot g j 13 z.val 34 ∧ (z.val≠11 → spot g j 13 z.val 43)))

instance (g j:Nat):Decidable (bonus g j):=by
  unfold bonus
  infer_instance

theorem complete : ∀ h:Fin 2,∀ j:Fin 14,valid (3+h.val) j.val → bonus (3+h.val) j.val := by
  decide +kernel

theorem Base.extra (lo:31≤a) (b:Base a g j P) : bonus g (tag a j) := by
  have h:=b.mode
  have s:=b.ok lo
  have q:=complete ⟨g-3,by omega⟩ ⟨tag a j,by unfold valid at s;omega⟩
  simp only [show 3+(g-3)=g by omega] at q
  exact q s

theorem narrowJ (lo:31≤a) (b:Base a g j P) (l:a-4≤j) : tag a j=9 ∨ tag a j=10 := by
  have:=bounds lo j;have t:=b.mode;have u:=b.stop;omega

theorem extra (lo:31≤a) (o:a%2=1) (b:Base a g j P) (y6:y≤6)
    (l:y<z) (u:z<a ∨ y=6 ∧ (z=a+1 ∨ z=a+3)) (p:P z)
    (data:∀ i,i<6→((i<y ∧ P (a+i) ∧ a+i≠z) ↔ w.testBit i))
    (cap:∀ x,P x → x<a+j ∨ 2*a+(j-7)≤x ∧ x<2*a+j)
    (h:j≤a-7+y ∨ (z≤6 ∧ j≤a-7+z))
    (s:spot g (tag a j) (tag a y) (tag a z) w) :
    Play a 8 (mark a g) true (cut a 8 P y) ∧ Play a 8 (mark a g) true (cut a 8 P z) := by
  have hg:=b.mode
  have jl:=b.start
  have ju:=b.stop
  have ne:z≠j:=fun e=>(b.row z (by omega)).mp p e
  have neq:¬D a 8 y z:=by unfold D;omega
  have loss:Loss a 8 (mark a g) (duo a 8 P y z):=by
    refine wall lo o b y6 l ne ?_ ?_ ?_ s
    · intro x i
      rw [duo,cut,cut,b.row x i]
      unfold D;omega
    · intro x q
      unfold duo cut D at q
      have := cap x q.1.1
      omega
    intro i t
    rw [←data _ t,duo,cut,cut]
    unfold D
    by_cases pi:P (a+i) <;> simp [pi] <;> omega
  have legal: P y:=(b.row _ (by omega)).mpr (by omega)
  refine ⟨.pick (x:=z) ⟨p,neq⟩ loss,.pick (x:=y) ⟨legal,by unfold D;omega⟩ ?_⟩
  have k:duo a 8 P y z=duo a 8 P z y:=by
    funext w;apply propext;unfold duo cut
    exact ⟨fun ⟨⟨p,q⟩,r⟩=>⟨⟨p,r⟩,q⟩,fun ⟨⟨p,q⟩,r⟩=>⟨⟨p,r⟩,q⟩⟩
  rw [k] at loss
  exact loss
end Interval.Eight.Regular

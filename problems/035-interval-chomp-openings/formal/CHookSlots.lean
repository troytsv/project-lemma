import CHookWord
namespace Current.Hook
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}
open Watch Bell

inductive Spot (a p : Nat) : Nat → Tile → Prop
| Q {t} : Spot a p 0 ⟨t,tagQ,2*p+4⟩
| S {t} : Spot a p 1 ⟨t,tagS,2*p+5⟩
| O {t} : Spot a p 2 ⟨t,tagO,p⟩
| D {t} : Spot a p 3 ⟨t,tagD,p+1⟩
| H {t} : Spot a p 4 ⟨t,tagH,a+p⟩
| K {t} : Spot a p 5 ⟨t,tagK,a+p+1⟩
| W0 {i t} : i<3 → Spot a p (6+i) ⟨t,tagW,a-3+i⟩
| E0 {t} : Spot a p 9 ⟨t,tagE,2*a-1⟩
| R0 {t} : Spot a p 10 ⟨t,tagR,p+3⟩
| X {i t} : i<p → Spot a p (11+4*i) ⟨t,tagX,i⟩
| W {i t} : i<p → Spot a p (12+4*i) ⟨t,tagW,a+i⟩
| E {i t} : i+1<p → Spot a p (13+4*i) ⟨t,tagE,2*a+i⟩
| R {i t} : i<p → Spot a p (14+4*i) ⟨t,tagR,p+4+i⟩
| I {t} : Spot a p (11+4*p) ⟨t,tagI,2*a+p⟩
| J {t} : Spot a p (12+4*p) ⟨t,tagJ,2*a+p+1⟩

set_option maxHeartbeats 8000000 in
theorem sorted {s t} (lo : 4≤p) (wide : 4*p+14≤a)
    (u : Spot a p i s) (v : Spot a p j t) (r : i<j) : connected (Interval.D a (p+4)) s t := by
  cases u <;> cases v <;>
    simp [connected,Interval.D,Role.ahead,Role.back,tagX,tagW,tagE,tagR,tagS,tagO,
        tagQ,tagD,tagH,tagK,tagI,tagJ,Nat.testBit] <;> omega
#print axioms sorted

end
end Current.Hook

import CFanWord
namespace Current.Fan
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}

/-- A rank in the physical order of the fan scan. Negative columns
    have unused ranks. The branch instructions have no ranks. -/
inductive Spot (a p : Nat) : Nat → Tile → Prop
| X {i t} : i<p → Spot a p (15+5*i) ⟨t,tagX,i⟩
| W {i t} : i<p+3 → Spot a p (1+5*i) ⟨t,tagW,a-3+i⟩
| E {i t} : i<p+3 → Spot a p (2+5*i) ⟨t,tagE,2*a-3+i⟩
| R {i t} : i<p+3 → Spot a p (3+5*i) ⟨t,tagR,p+1+i⟩
| F {i t} : i<p → Spot a p (19+5*i) ⟨t,tagF,2*a-(p+3)+i⟩
| O {t} : Spot a p (15+5*p) ⟨t,tagO,p⟩

set_option maxHeartbeats 3000000 in
theorem sorted {s t} (lo : 4≤p) (wide : 4*p+14≤a)
    (u : Spot a p i s) (v : Spot a p j t) (r : i<j) : connected (D a (p+4)) s t := by
  cases u <;> cases v <;>
    simp [connected,D,Role.ahead,Role.back,tagX,tagW,tagE,tagR,tagF,tagO,
      Nat.testBit] <;> omega
#print axioms sorted

end
end Current.Fan

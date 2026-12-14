module

public import Insert

@[expose] public section

namespace Strip
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
def tail20 : List P := [(4,2),(1,4),(4,6),(1,8),(4,10),(1,12),(4,14),(1,16),(4,18),(2,15),(0,18),(3,16),(1,19),(4,17),(1,15),(4,13),(1,11),(4,9),(1,7),(4,5),(1,3),(4,1),(2,4),(0,1),(3,3),(5,0),(2,2),(0,5),(3,7),(0,9),(2,12),(0,15),(2,18),(5,16),(3,19),(0,17),(2,14),(0,11),(3,13),(5,10),(2,8),(5,6),(3,9),(0,7),(3,5),(5,2),(2,0),(0,3),(3,1),(5,4),(2,6),(5,8),(3,11),(5,14),(3,17),(0,19),(2,16),(0,13),(2,10),(5,12),(3,15),(1,18),(4,16),(1,14),(4,12),(1,10),(4,8),(1,6),(4,4),(1,2),(4,0),(2,3),(0,0),(3,2),(5,5),(3,8),(0,6),(2,9),(5,11),(2,13),(0,10),(3,12),(0,14),(2,17),(5,15),(3,18),(0,16),(2,19),(5,17),(3,14),(0,12),(3,10),(5,13),(2,11),(0,8),(3,6),(5,9),(2,7),(0,4),(2,1),(5,3),(3,0),(0,2),(2,5),(5,7),(3,4),(1,1),(4,3),(1,5),(4,7),(1,9),(4,11),(1,13),(4,15),(1,17),(4,19)]
theorem seed : Fits 20 (1,0) tail20 := by decide +kernel

theorem lower (q : Nat) : ∃ b ys, Fits (20 + 12*q) b ys ∧ (b :: ys).length = 117 + 72*q := by
  obtain ⟨b,ys,f,len⟩ := repeat_insert seed q
  have l : tail20.length = 116 := by decide
  exact ⟨b,ys,f,by rw [List.length_cons]; omega⟩

theorem missing : legal (4,10) (tail20.drop 5) = true ∧
    ((4,10) :: tail20.drop 5).Nodup ∧
    (trace (4,10) (tail20.drop 5)).length = 8 ∧
    ¬ Fits 20 (4,10) (tail20.drop 5) := by decide +kernel
theorem shift_error : legal (0,9) (word ((0,9),(2,12)) ++ [(2,24)]) = true ∧
    legal (0,9) (word ((0,9),(2,12)) ++ [(2,23)]) = false := by decide +kernel

theorem reversed : Fits 20 (4,19) (((1,0) :: tail20).reverse.tail) := by decide +kernel
#print axioms lower
#print axioms missing
#print axioms shift_error
#print axioms reversed
end Strip

import Book
open SmallSeven.Machine
namespace CheckSeven
-- Each negative is an actual judgment in the kernel, independent of search.
example : check 0 0 [] = false := by decide +kernel
example : check 0 0 [(15,0,30720)] = false := by decide +kernel
example : check 0 0 [(15,290203589162661031772131205696,30720)] = true := by decide +kernel

def w₀ := 685085077520012732992035880460175075833413779601
def p₀ : List Nat := [2528,2784,2976,4746,6848,7040,8560,9285,9477,10656,12880,13072,16970,24650,24842]
def v₀ : Price := (1,[1,1,1,1,-5,1,1,-5,1,1,-5,1,1,1,-5])
example : finish 10 w₀ p₀ [] v₀ = true := by decide +kernel
example : finish 10 w₀ p₀.tail [] v₀ = false := by decide +kernel
example : finish 10 w₀ p₀ [] (1,[1,1,1,1,1,1,1,-5,1,1,-5,1,1,1,-5]) = false := by decide +kernel

def w₃ := 685085077520011404510454594144354078095265895441
def p₃ : List Nat := [2416,2437,3114,3296,3488,3520,3744,3968,4426,4576,5056,6560,6592,7040,8816,8837,9040,9738,9888,10112,10800,11024,11424,11648,11904,12736,12810,12992,13184,14720,14976,16485,17760,18016,19552,19744,20000,20832,21088,21312,22624,22848,25093,25696,26144,26176,27680,28160,28768,28992,29216,29248,29440]
def v₃ : Price := (1,[1,1,1,1,-5,1,1,1,1,1,-5,1,-5,1,-5])
def u₃ : Price := (1,[1,1,1,1,1,1,1,-5,1,-5,1,1,1,1,-5])
def z₃ : Price := (1,[13,1,1,1,1,1,1,-5,-5,1,1,-5,1,1,-17])
example : finish 10 w₃ p₃ [] v₃ = false := by decide +kernel
example : finish 10 w₃ p₃ [(8837,u₃)] v₃ = false := by decide +kernel
example : finish 10 w₃ p₃ [(8837,u₃),(2437,z₃)] v₃ = true := by decide +kernel
end CheckSeven

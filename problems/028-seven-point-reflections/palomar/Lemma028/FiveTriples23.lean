module

public import Lemma028.FiveIndex

@[expose] public section

namespace Reflection019.FiveLinear
-- Check blocks of second indices separately to bound the kernel's working space.
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem tripleRow23 : normalChecksFrom 23 = true := by decide +kernel

private theorem tripleRow24 : normalChecksFrom 24 = true := by decide +kernel

private theorem tripleRow25 : normalChecksFrom 25 = true := by decide +kernel

private theorem tripleRow26 : normalChecksFrom 26 = true := by decide +kernel

private theorem tripleRow27 : normalChecksFrom 27 = true := by decide +kernel

private theorem tripleRow28 : normalChecksFrom 28 = true := by decide +kernel

private theorem tripleRow29 : normalChecksFrom 29 = true := by decide +kernel

private theorem tripleRow30 : normalChecksFrom 30 = true := by decide +kernel

private theorem tripleRow31 : normalChecksFrom 31 = true := by decide +kernel

private theorem tripleRow32 : normalChecksFrom 32 = true := by decide +kernel

private theorem tripleRow33 : normalChecksFrom 33 = true := by decide +kernel

private theorem tripleRow34 : normalChecksFrom 34 = true := by decide +kernel

private theorem tripleRow35 : normalChecksFrom 35 = true := by decide +kernel

private theorem tripleRow36 : normalChecksFrom 36 = true := by decide +kernel

private theorem tripleRow37 : normalChecksFrom 37 = true := by decide +kernel

private theorem tripleRow38 : normalChecksFrom 38 = true := by decide +kernel

private theorem tripleRow39 : normalChecksFrom 39 = true := by decide +kernel

private theorem tripleRow40 : normalChecksFrom 40 = true := by decide +kernel

private theorem tripleRow41 : normalChecksFrom 41 = true := by decide +kernel

private theorem tripleRow42 : normalChecksFrom 42 = true := by decide +kernel

private theorem tripleRow43 : normalChecksFrom 43 = true := by decide +kernel

private theorem tripleRow44 : normalChecksFrom 44 = true := by decide +kernel

theorem triples23 (i : Fin 22) : normalChecksFrom (23 + i.val) = true := by
  fin_cases i
  · exact tripleRow23
  · exact tripleRow24
  · exact tripleRow25
  · exact tripleRow26
  · exact tripleRow27
  · exact tripleRow28
  · exact tripleRow29
  · exact tripleRow30
  · exact tripleRow31
  · exact tripleRow32
  · exact tripleRow33
  · exact tripleRow34
  · exact tripleRow35
  · exact tripleRow36
  · exact tripleRow37
  · exact tripleRow38
  · exact tripleRow39
  · exact tripleRow40
  · exact tripleRow41
  · exact tripleRow42
  · exact tripleRow43
  · exact tripleRow44

end Reflection019.FiveLinear

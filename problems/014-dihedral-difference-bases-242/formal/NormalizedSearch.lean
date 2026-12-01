import Bridge014
import Grid014Part00
import Grid014Part01
import Grid014Part02
import Grid014Part03
import Grid014Part04
import Grid014Part05
import Grid014Part06
import Grid014Part07
import Grid014Part08
import Grid014Part09
import Grid014Part10
import Grid014Part11
import Grid014Part12
import Grid014Part13
import Grid014Part14
namespace Normalized014
theorem normalized_missing (d : Fin 9 → Fin 11) : Missing d := by
  have all : Between 0 14641 := (join (join (join grid00 (join grid01 grid02)) (join (join grid03 grid04) (join grid05 grid06))) (join (join (join grid07 grid08) (join grid09 grid10)) (join (join grid11 grid12) (join grid13 grid14))))
  exact missing_from_audit (fun h hh => all h (Nat.zero_le _) hh) d
#print axioms normalized_missing
end Normalized014

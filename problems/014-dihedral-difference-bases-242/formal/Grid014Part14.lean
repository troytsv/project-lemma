import GridInterval014
namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece14336 : Between 14336 14464 :=
  between_checked 14336 128 (by decide +kernel)
private theorem piece14464 : Between 14464 14592 :=
  between_checked 14464 128 (by decide +kernel)
private theorem piece14592 : Between 14592 14641 :=
  between_checked 14592 49 (by decide +kernel)
theorem grid14 : Between 14336 14641 := (join piece14336 (join piece14464 piece14592))
end Normalized014

import GridInterval014
namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece4096 : Between 4096 4224 :=
  between_checked 4096 128 (by decide +kernel)
private theorem piece4224 : Between 4224 4352 :=
  between_checked 4224 128 (by decide +kernel)
private theorem piece4352 : Between 4352 4480 :=
  between_checked 4352 128 (by decide +kernel)
private theorem piece4480 : Between 4480 4608 :=
  between_checked 4480 128 (by decide +kernel)
private theorem piece4608 : Between 4608 4736 :=
  between_checked 4608 128 (by decide +kernel)
private theorem piece4736 : Between 4736 4864 :=
  between_checked 4736 128 (by decide +kernel)
private theorem piece4864 : Between 4864 4992 :=
  between_checked 4864 128 (by decide +kernel)
private theorem piece4992 : Between 4992 5120 :=
  between_checked 4992 128 (by decide +kernel)
theorem grid04 : Between 4096 5120 := (join (join (join piece4096 piece4224) (join piece4352 piece4480)) (join (join piece4608 piece4736) (join piece4864 piece4992)))
end Normalized014

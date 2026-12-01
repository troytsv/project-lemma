import GridInterval014
namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece3072 : Between 3072 3200 :=
  between_checked 3072 128 (by decide +kernel)
private theorem piece3200 : Between 3200 3328 :=
  between_checked 3200 128 (by decide +kernel)
private theorem piece3328 : Between 3328 3456 :=
  between_checked 3328 128 (by decide +kernel)
private theorem piece3456 : Between 3456 3584 :=
  between_checked 3456 128 (by decide +kernel)
private theorem piece3584 : Between 3584 3712 :=
  between_checked 3584 128 (by decide +kernel)
private theorem piece3712 : Between 3712 3840 :=
  between_checked 3712 128 (by decide +kernel)
private theorem piece3840 : Between 3840 3968 :=
  between_checked 3840 128 (by decide +kernel)
private theorem piece3968 : Between 3968 4096 :=
  between_checked 3968 128 (by decide +kernel)
theorem grid03 : Between 3072 4096 := (join (join (join piece3072 piece3200) (join piece3328 piece3456)) (join (join piece3584 piece3712) (join piece3840 piece3968)))
end Normalized014

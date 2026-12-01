import GridInterval014
namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece13312 : Between 13312 13440 :=
  between_checked 13312 128 (by decide +kernel)
private theorem piece13440 : Between 13440 13568 :=
  between_checked 13440 128 (by decide +kernel)
private theorem piece13568 : Between 13568 13696 :=
  between_checked 13568 128 (by decide +kernel)
private theorem piece13696 : Between 13696 13824 :=
  between_checked 13696 128 (by decide +kernel)
private theorem piece13824 : Between 13824 13952 :=
  between_checked 13824 128 (by decide +kernel)
private theorem piece13952 : Between 13952 14080 :=
  between_checked 13952 128 (by decide +kernel)
private theorem piece14080 : Between 14080 14208 :=
  between_checked 14080 128 (by decide +kernel)
private theorem piece14208 : Between 14208 14336 :=
  between_checked 14208 128 (by decide +kernel)
theorem grid13 : Between 13312 14336 := (join (join (join piece13312 piece13440) (join piece13568 piece13696)) (join (join piece13824 piece13952) (join piece14080 piece14208)))
end Normalized014

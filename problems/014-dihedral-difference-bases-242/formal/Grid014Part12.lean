import GridInterval014
namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece12288 : Between 12288 12416 :=
  between_checked 12288 128 (by decide +kernel)
private theorem piece12416 : Between 12416 12544 :=
  between_checked 12416 128 (by decide +kernel)
private theorem piece12544 : Between 12544 12672 :=
  between_checked 12544 128 (by decide +kernel)
private theorem piece12672 : Between 12672 12800 :=
  between_checked 12672 128 (by decide +kernel)
private theorem piece12800 : Between 12800 12928 :=
  between_checked 12800 128 (by decide +kernel)
private theorem piece12928 : Between 12928 13056 :=
  between_checked 12928 128 (by decide +kernel)
private theorem piece13056 : Between 13056 13184 :=
  between_checked 13056 128 (by decide +kernel)
private theorem piece13184 : Between 13184 13312 :=
  between_checked 13184 128 (by decide +kernel)
theorem grid12 : Between 12288 13312 := (join (join (join piece12288 piece12416) (join piece12544 piece12672)) (join (join piece12800 piece12928) (join piece13056 piece13184)))
end Normalized014

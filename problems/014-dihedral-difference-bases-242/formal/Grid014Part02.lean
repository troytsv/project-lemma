import GridInterval014
namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece2048 : Between 2048 2176 :=
  between_checked 2048 128 (by decide +kernel)
private theorem piece2176 : Between 2176 2304 :=
  between_checked 2176 128 (by decide +kernel)
private theorem piece2304 : Between 2304 2432 :=
  between_checked 2304 128 (by decide +kernel)
private theorem piece2432 : Between 2432 2560 :=
  between_checked 2432 128 (by decide +kernel)
private theorem piece2560 : Between 2560 2688 :=
  between_checked 2560 128 (by decide +kernel)
private theorem piece2688 : Between 2688 2816 :=
  between_checked 2688 128 (by decide +kernel)
private theorem piece2816 : Between 2816 2944 :=
  between_checked 2816 128 (by decide +kernel)
private theorem piece2944 : Between 2944 3072 :=
  between_checked 2944 128 (by decide +kernel)
theorem grid02 : Between 2048 3072 := (join (join (join piece2048 piece2176) (join piece2304 piece2432)) (join (join piece2560 piece2688) (join piece2816 piece2944)))
end Normalized014

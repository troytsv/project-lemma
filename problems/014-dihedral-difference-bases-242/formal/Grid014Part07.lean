import GridInterval014
namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece7168 : Between 7168 7296 :=
  between_checked 7168 128 (by decide +kernel)
private theorem piece7296 : Between 7296 7424 :=
  between_checked 7296 128 (by decide +kernel)
private theorem piece7424 : Between 7424 7552 :=
  between_checked 7424 128 (by decide +kernel)
private theorem piece7552 : Between 7552 7680 :=
  between_checked 7552 128 (by decide +kernel)
private theorem piece7680 : Between 7680 7808 :=
  between_checked 7680 128 (by decide +kernel)
private theorem piece7808 : Between 7808 7936 :=
  between_checked 7808 128 (by decide +kernel)
private theorem piece7936 : Between 7936 8064 :=
  between_checked 7936 128 (by decide +kernel)
private theorem piece8064 : Between 8064 8192 :=
  between_checked 8064 128 (by decide +kernel)
theorem grid07 : Between 7168 8192 := (join (join (join piece7168 piece7296) (join piece7424 piece7552)) (join (join piece7680 piece7808) (join piece7936 piece8064)))
end Normalized014

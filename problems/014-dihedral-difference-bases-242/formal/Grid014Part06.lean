import GridInterval014
namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece6144 : Between 6144 6272 :=
  between_checked 6144 128 (by decide +kernel)
private theorem piece6272 : Between 6272 6400 :=
  between_checked 6272 128 (by decide +kernel)
private theorem piece6400 : Between 6400 6528 :=
  between_checked 6400 128 (by decide +kernel)
private theorem piece6528 : Between 6528 6656 :=
  between_checked 6528 128 (by decide +kernel)
private theorem piece6656 : Between 6656 6784 :=
  between_checked 6656 128 (by decide +kernel)
private theorem piece6784 : Between 6784 6912 :=
  between_checked 6784 128 (by decide +kernel)
private theorem piece6912 : Between 6912 7040 :=
  between_checked 6912 128 (by decide +kernel)
private theorem piece7040 : Between 7040 7168 :=
  between_checked 7040 128 (by decide +kernel)
theorem grid06 : Between 6144 7168 := (join (join (join piece6144 piece6272) (join piece6400 piece6528)) (join (join piece6656 piece6784) (join piece6912 piece7040)))
end Normalized014

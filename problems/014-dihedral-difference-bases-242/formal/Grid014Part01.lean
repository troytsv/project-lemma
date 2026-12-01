import GridInterval014
namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece1024 : Between 1024 1152 :=
  between_checked 1024 128 (by decide +kernel)
private theorem piece1152 : Between 1152 1280 :=
  between_checked 1152 128 (by decide +kernel)
private theorem piece1280 : Between 1280 1408 :=
  between_checked 1280 128 (by decide +kernel)
private theorem piece1408 : Between 1408 1536 :=
  between_checked 1408 128 (by decide +kernel)
private theorem piece1536 : Between 1536 1664 :=
  between_checked 1536 128 (by decide +kernel)
private theorem piece1664 : Between 1664 1792 :=
  between_checked 1664 128 (by decide +kernel)
private theorem piece1792 : Between 1792 1920 :=
  between_checked 1792 128 (by decide +kernel)
private theorem piece1920 : Between 1920 2048 :=
  between_checked 1920 128 (by decide +kernel)
theorem grid01 : Between 1024 2048 := (join (join (join piece1024 piece1152) (join piece1280 piece1408)) (join (join piece1536 piece1664) (join piece1792 piece1920)))
end Normalized014

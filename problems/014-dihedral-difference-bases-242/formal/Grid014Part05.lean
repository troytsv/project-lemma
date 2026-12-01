import GridInterval014
namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece5120 : Between 5120 5248 :=
  between_checked 5120 128 (by decide +kernel)
private theorem piece5248 : Between 5248 5376 :=
  between_checked 5248 128 (by decide +kernel)
private theorem piece5376 : Between 5376 5504 :=
  between_checked 5376 128 (by decide +kernel)
private theorem piece5504 : Between 5504 5632 :=
  between_checked 5504 128 (by decide +kernel)
private theorem piece5632 : Between 5632 5760 :=
  between_checked 5632 128 (by decide +kernel)
private theorem piece5760 : Between 5760 5888 :=
  between_checked 5760 128 (by decide +kernel)
private theorem piece5888 : Between 5888 6016 :=
  between_checked 5888 128 (by decide +kernel)
private theorem piece6016 : Between 6016 6144 :=
  between_checked 6016 128 (by decide +kernel)
theorem grid05 : Between 5120 6144 := (join (join (join piece5120 piece5248) (join piece5376 piece5504)) (join (join piece5632 piece5760) (join piece5888 piece6016)))
end Normalized014

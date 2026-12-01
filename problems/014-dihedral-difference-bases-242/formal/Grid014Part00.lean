import GridInterval014
namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece0 : Between 0 128 :=
  between_checked 0 128 (by decide +kernel)
private theorem piece128 : Between 128 256 :=
  between_checked 128 128 (by decide +kernel)
private theorem piece256 : Between 256 384 :=
  between_checked 256 128 (by decide +kernel)
private theorem piece384 : Between 384 512 :=
  between_checked 384 128 (by decide +kernel)
private theorem piece512 : Between 512 640 :=
  between_checked 512 128 (by decide +kernel)
private theorem piece640 : Between 640 768 :=
  between_checked 640 128 (by decide +kernel)
private theorem piece768 : Between 768 896 :=
  between_checked 768 128 (by decide +kernel)
private theorem piece896 : Between 896 1024 :=
  between_checked 896 128 (by decide +kernel)
theorem grid00 : Between 0 1024 := (join (join (join piece0 piece128) (join piece256 piece384)) (join (join piece512 piece640) (join piece768 piece896)))
end Normalized014

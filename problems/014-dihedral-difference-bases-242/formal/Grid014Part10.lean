import GridInterval014
namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece10240 : Between 10240 10368 :=
  between_checked 10240 128 (by decide +kernel)
private theorem piece10368 : Between 10368 10496 :=
  between_checked 10368 128 (by decide +kernel)
private theorem piece10496 : Between 10496 10624 :=
  between_checked 10496 128 (by decide +kernel)
private theorem piece10624 : Between 10624 10752 :=
  between_checked 10624 128 (by decide +kernel)
private theorem piece10752 : Between 10752 10880 :=
  between_checked 10752 128 (by decide +kernel)
private theorem piece10880 : Between 10880 11008 :=
  between_checked 10880 128 (by decide +kernel)
private theorem piece11008 : Between 11008 11136 :=
  between_checked 11008 128 (by decide +kernel)
private theorem piece11136 : Between 11136 11264 :=
  between_checked 11136 128 (by decide +kernel)
theorem grid10 : Between 10240 11264 := (join (join (join piece10240 piece10368) (join piece10496 piece10624)) (join (join piece10752 piece10880) (join piece11008 piece11136)))
end Normalized014

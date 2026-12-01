import GridInterval014
namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece8192 : Between 8192 8320 :=
  between_checked 8192 128 (by decide +kernel)
private theorem piece8320 : Between 8320 8448 :=
  between_checked 8320 128 (by decide +kernel)
private theorem piece8448 : Between 8448 8576 :=
  between_checked 8448 128 (by decide +kernel)
private theorem piece8576 : Between 8576 8704 :=
  between_checked 8576 128 (by decide +kernel)
private theorem piece8704 : Between 8704 8832 :=
  between_checked 8704 128 (by decide +kernel)
private theorem piece8832 : Between 8832 8960 :=
  between_checked 8832 128 (by decide +kernel)
private theorem piece8960 : Between 8960 9088 :=
  between_checked 8960 128 (by decide +kernel)
private theorem piece9088 : Between 9088 9216 :=
  between_checked 9088 128 (by decide +kernel)
theorem grid08 : Between 8192 9216 := (join (join (join piece8192 piece8320) (join piece8448 piece8576)) (join (join piece8704 piece8832) (join piece8960 piece9088)))
end Normalized014

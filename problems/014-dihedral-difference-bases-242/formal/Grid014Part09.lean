import GridInterval014
namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece9216 : Between 9216 9344 :=
  between_checked 9216 128 (by decide +kernel)
private theorem piece9344 : Between 9344 9472 :=
  between_checked 9344 128 (by decide +kernel)
private theorem piece9472 : Between 9472 9600 :=
  between_checked 9472 128 (by decide +kernel)
private theorem piece9600 : Between 9600 9728 :=
  between_checked 9600 128 (by decide +kernel)
private theorem piece9728 : Between 9728 9856 :=
  between_checked 9728 128 (by decide +kernel)
private theorem piece9856 : Between 9856 9984 :=
  between_checked 9856 128 (by decide +kernel)
private theorem piece9984 : Between 9984 10112 :=
  between_checked 9984 128 (by decide +kernel)
private theorem piece10112 : Between 10112 10240 :=
  between_checked 10112 128 (by decide +kernel)
theorem grid09 : Between 9216 10240 := (join (join (join piece9216 piece9344) (join piece9472 piece9600)) (join (join piece9728 piece9856) (join piece9984 piece10112)))
end Normalized014

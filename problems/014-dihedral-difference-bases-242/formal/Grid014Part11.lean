import GridInterval014
namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece11264 : Between 11264 11392 :=
  between_checked 11264 128 (by decide +kernel)
private theorem piece11392 : Between 11392 11520 :=
  between_checked 11392 128 (by decide +kernel)
private theorem piece11520 : Between 11520 11648 :=
  between_checked 11520 128 (by decide +kernel)
private theorem piece11648 : Between 11648 11776 :=
  between_checked 11648 128 (by decide +kernel)
private theorem piece11776 : Between 11776 11904 :=
  between_checked 11776 128 (by decide +kernel)
private theorem piece11904 : Between 11904 12032 :=
  between_checked 11904 128 (by decide +kernel)
private theorem piece12032 : Between 12032 12160 :=
  between_checked 12032 128 (by decide +kernel)
private theorem piece12160 : Between 12160 12288 :=
  between_checked 12160 128 (by decide +kernel)
theorem grid11 : Between 11264 12288 := (join (join (join piece11264 piece11392) (join piece11520 piece11648)) (join (join piece11776 piece11904) (join piece12032 piece12160)))
end Normalized014

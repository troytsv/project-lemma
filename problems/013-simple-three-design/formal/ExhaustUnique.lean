import ExhaustRows
import ExhaustBits0
import ExhaustBits12
import ExhaustBits24
import ExhaustBits36
import ExhaustBits48
import ExhaustBits60
import ExhaustBits72
import ExhaustBits84
import ExhaustBits96
import ExhaustBits108
import ExhaustBits120
import ExhaustBits132

namespace Design16.Halving
private theorem bitmapChecked : insertMasks seen0 (rows.flatMap OrbitRow.moved) = some seen12 := by
  simpa only [rows,List.flatMap_append] using (insertMasks_append bitCheck0 (insertMasks_append bitCheck12 (insertMasks_append bitCheck24 (insertMasks_append bitCheck36 (insertMasks_append bitCheck48 (insertMasks_append bitCheck60 (insertMasks_append bitCheck72 (insertMasks_append bitCheck84 (insertMasks_append bitCheck96 (insertMasks_append bitCheck108 (insertMasks_append bitCheck120 bitCheck132)))))))))))
theorem noDuplicates : (rows.flatMap OrbitRow.moved).Nodup := (insertMasks_sound bitmapChecked).1
end Design16.Halving

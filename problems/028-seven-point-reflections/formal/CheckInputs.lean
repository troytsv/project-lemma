import SevenTouch
import SevenFirst

/-! The small checker must reject incomplete coverage and invalid transfers. -/
namespace Route7.Book
set_option maxRecDepth 64000
set_option maxHeartbeats 0

def zeroScale (m : Link) : Link := {m with den := 0}
theorem no_zero_scale : verify middleList R00 (dataR00.1.map zeroScale,dataR00.2) = false := by
  decide +kernel

theorem lost_contact : verify touchList R04 (dataR04.1,dataR04.2.tail) = false := by
  decide +kernel

theorem lost_target : verify [] R04 dataR04 = false := by decide +kernel

theorem wrongly_identified : verify touchList R04 (dataR04.1, dataR04.2.map (fun _ => 0)) =
    false := by decide +kernel

theorem underestimate_height : ZoneSeven.planeCheck ([(0,0),(0,1),(0,3),(0,4),(0,10),(1,0),(1,10)],1,9) =
    false := by decide +kernel

end Route7.Book

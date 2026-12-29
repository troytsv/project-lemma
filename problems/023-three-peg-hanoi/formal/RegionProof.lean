import Region
namespace EC5.Cert
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
theorem segment0 : table.span 0 40 = true := by decide +kernel
theorem segment40 : table.span 40 80 = true := by decide +kernel
theorem segment80 : table.span 80 120 = true := by decide +kernel
theorem segment120 : table.span 120 160 = true := by decide +kernel
theorem segment160 : table.span 160 200 = true := by decide +kernel
theorem segment200 : table.span 200 240 = true := by decide +kernel
theorem segment240 : table.span 240 280 = true := by decide +kernel
theorem segment280 : table.span 280 320 = true := by decide +kernel
theorem segment320 : table.span 320 360 = true := by decide +kernel
theorem segment360 : table.span 360 400 = true := by decide +kernel
theorem segment400 : table.span 400 440 = true := by decide +kernel

theorem closed : Closed table.region := by
  apply Table.closed
  intro i h
  change i < 440 at h
  by_cases t0 : i < 40
  · exact Table.from_span segment0 i (by omega) t0
  by_cases t40 : i < 80
  · exact Table.from_span segment40 i (by omega) t40
  by_cases t80 : i < 120
  · exact Table.from_span segment80 i (by omega) t80
  by_cases t120 : i < 160
  · exact Table.from_span segment120 i (by omega) t120
  by_cases t160 : i < 200
  · exact Table.from_span segment160 i (by omega) t160
  by_cases t200 : i < 240
  · exact Table.from_span segment200 i (by omega) t200
  by_cases t240 : i < 280
  · exact Table.from_span segment240 i (by omega) t240
  by_cases t280 : i < 320
  · exact Table.from_span segment280 i (by omega) t280
  by_cases t320 : i < 360
  · exact Table.from_span segment320 i (by omega) t320
  by_cases t360 : i < 400
  · exact Table.from_span segment360 i (by omega) t360
  exact Table.from_span segment400 i (by omega) h

def roots : List Nat := [0, 1, 7, 8, 12, 13, 219, 220, 224, 225, 433, 434, 438, 439]

theorem atStart (b : Bool) : table.region b (view (opening 5)) := by
  have h : ∀ k : Bool, roots.any (table.has k (view (opening 5))) = true := by decide +kernel
  obtain ⟨i,_,p⟩ := List.any_eq_true.mp (h b)
  exact ⟨i,p⟩

theorem atReturn (x y z : Peg) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (b : Bool) : table.region b (arrival x y z) := by
  have h : ∀ a c d : Peg, a ≠ c → a ≠ d → c ≠ d →
      ∀ k : Bool, roots.any (table.has k (arrival a c d)) = true := by decide +kernel
  obtain ⟨i,_,p⟩ := List.any_eq_true.mp (h x y z xy xz yz b)
  exact ⟨i,p⟩

theorem five : Draw true (opening 5) :=
  ⟨guard_lift .initial table.region (atStart true) closed.1 closed.2,
   guard_lift .initial table.region (atStart false) closed.1 closed.2⟩

end EC5.Cert

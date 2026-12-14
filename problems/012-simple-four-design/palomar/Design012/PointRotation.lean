module

public import Design012.Physical

@[expose] public section

namespace Design13

def predecessor (i : Nat) : Nat := if i < 5 then (i+4)%5 else i

def rotationAt (q : PointSet) : Bool := (List.range 13).all fun i =>
  (fiveCycle q).val.testBit i == q.val.testBit (predecessor i)

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem rotation_chunk_0 : ∀ i : Fin 512, rotationAt (pointSet (0 + i.val)) = true := by decide +kernel
private theorem rotation_chunk_1 : ∀ i : Fin 512, rotationAt (pointSet (512 + i.val)) = true := by decide +kernel
private theorem rotation_chunk_2 : ∀ i : Fin 512, rotationAt (pointSet (1024 + i.val)) = true := by decide +kernel
private theorem rotation_chunk_3 : ∀ i : Fin 512, rotationAt (pointSet (1536 + i.val)) = true := by decide +kernel
private theorem rotation_chunk_4 : ∀ i : Fin 512, rotationAt (pointSet (2048 + i.val)) = true := by decide +kernel
private theorem rotation_chunk_5 : ∀ i : Fin 512, rotationAt (pointSet (2560 + i.val)) = true := by decide +kernel
private theorem rotation_chunk_6 : ∀ i : Fin 512, rotationAt (pointSet (3072 + i.val)) = true := by decide +kernel
private theorem rotation_chunk_7 : ∀ i : Fin 512, rotationAt (pointSet (3584 + i.val)) = true := by decide +kernel
private theorem rotation_chunk_8 : ∀ i : Fin 512, rotationAt (pointSet (4096 + i.val)) = true := by decide +kernel
private theorem rotation_chunk_9 : ∀ i : Fin 512, rotationAt (pointSet (4608 + i.val)) = true := by decide +kernel
private theorem rotation_chunk_10 : ∀ i : Fin 512, rotationAt (pointSet (5120 + i.val)) = true := by decide +kernel
private theorem rotation_chunk_11 : ∀ i : Fin 512, rotationAt (pointSet (5632 + i.val)) = true := by decide +kernel
private theorem rotation_chunk_12 : ∀ i : Fin 512, rotationAt (pointSet (6144 + i.val)) = true := by decide +kernel
private theorem rotation_chunk_13 : ∀ i : Fin 512, rotationAt (pointSet (6656 + i.val)) = true := by decide +kernel
private theorem rotation_chunk_14 : ∀ i : Fin 512, rotationAt (pointSet (7168 + i.val)) = true := by decide +kernel
private theorem rotation_chunk_15 : ∀ i : Fin 512, rotationAt (pointSet (7680 + i.val)) = true := by decide +kernel

theorem rotation_table : ∀ q : PointSet, rotationAt q = true := by
  intro q
  have upper : q.val < 8192 := q.isLt
  by_cases h0 : q.val < 512
  · let i : Fin 512 := ⟨q.val - 0, by omega⟩
    have eq : pointSet (0 + i.val) = q := by
      apply Fin.ext
      change (0 + (q.val - 0)) % 8192 = q.val
      omega
    exact eq ▸ rotation_chunk_0 i
  by_cases h1 : q.val < 1024
  · let i : Fin 512 := ⟨q.val - 512, by omega⟩
    have eq : pointSet (512 + i.val) = q := by
      apply Fin.ext
      change (512 + (q.val - 512)) % 8192 = q.val
      omega
    exact eq ▸ rotation_chunk_1 i
  by_cases h2 : q.val < 1536
  · let i : Fin 512 := ⟨q.val - 1024, by omega⟩
    have eq : pointSet (1024 + i.val) = q := by
      apply Fin.ext
      change (1024 + (q.val - 1024)) % 8192 = q.val
      omega
    exact eq ▸ rotation_chunk_2 i
  by_cases h3 : q.val < 2048
  · let i : Fin 512 := ⟨q.val - 1536, by omega⟩
    have eq : pointSet (1536 + i.val) = q := by
      apply Fin.ext
      change (1536 + (q.val - 1536)) % 8192 = q.val
      omega
    exact eq ▸ rotation_chunk_3 i
  by_cases h4 : q.val < 2560
  · let i : Fin 512 := ⟨q.val - 2048, by omega⟩
    have eq : pointSet (2048 + i.val) = q := by
      apply Fin.ext
      change (2048 + (q.val - 2048)) % 8192 = q.val
      omega
    exact eq ▸ rotation_chunk_4 i
  by_cases h5 : q.val < 3072
  · let i : Fin 512 := ⟨q.val - 2560, by omega⟩
    have eq : pointSet (2560 + i.val) = q := by
      apply Fin.ext
      change (2560 + (q.val - 2560)) % 8192 = q.val
      omega
    exact eq ▸ rotation_chunk_5 i
  by_cases h6 : q.val < 3584
  · let i : Fin 512 := ⟨q.val - 3072, by omega⟩
    have eq : pointSet (3072 + i.val) = q := by
      apply Fin.ext
      change (3072 + (q.val - 3072)) % 8192 = q.val
      omega
    exact eq ▸ rotation_chunk_6 i
  by_cases h7 : q.val < 4096
  · let i : Fin 512 := ⟨q.val - 3584, by omega⟩
    have eq : pointSet (3584 + i.val) = q := by
      apply Fin.ext
      change (3584 + (q.val - 3584)) % 8192 = q.val
      omega
    exact eq ▸ rotation_chunk_7 i
  by_cases h8 : q.val < 4608
  · let i : Fin 512 := ⟨q.val - 4096, by omega⟩
    have eq : pointSet (4096 + i.val) = q := by
      apply Fin.ext
      change (4096 + (q.val - 4096)) % 8192 = q.val
      omega
    exact eq ▸ rotation_chunk_8 i
  by_cases h9 : q.val < 5120
  · let i : Fin 512 := ⟨q.val - 4608, by omega⟩
    have eq : pointSet (4608 + i.val) = q := by
      apply Fin.ext
      change (4608 + (q.val - 4608)) % 8192 = q.val
      omega
    exact eq ▸ rotation_chunk_9 i
  by_cases h10 : q.val < 5632
  · let i : Fin 512 := ⟨q.val - 5120, by omega⟩
    have eq : pointSet (5120 + i.val) = q := by
      apply Fin.ext
      change (5120 + (q.val - 5120)) % 8192 = q.val
      omega
    exact eq ▸ rotation_chunk_10 i
  by_cases h11 : q.val < 6144
  · let i : Fin 512 := ⟨q.val - 5632, by omega⟩
    have eq : pointSet (5632 + i.val) = q := by
      apply Fin.ext
      change (5632 + (q.val - 5632)) % 8192 = q.val
      omega
    exact eq ▸ rotation_chunk_11 i
  by_cases h12 : q.val < 6656
  · let i : Fin 512 := ⟨q.val - 6144, by omega⟩
    have eq : pointSet (6144 + i.val) = q := by
      apply Fin.ext
      change (6144 + (q.val - 6144)) % 8192 = q.val
      omega
    exact eq ▸ rotation_chunk_12 i
  by_cases h13 : q.val < 7168
  · let i : Fin 512 := ⟨q.val - 6656, by omega⟩
    have eq : pointSet (6656 + i.val) = q := by
      apply Fin.ext
      change (6656 + (q.val - 6656)) % 8192 = q.val
      omega
    exact eq ▸ rotation_chunk_13 i
  by_cases h14 : q.val < 7680
  · let i : Fin 512 := ⟨q.val - 7168, by omega⟩
    have eq : pointSet (7168 + i.val) = q := by
      apply Fin.ext
      change (7168 + (q.val - 7168)) % 8192 = q.val
      omega
    exact eq ▸ rotation_chunk_14 i
  by_cases h15 : q.val < 8192
  · let i : Fin 512 := ⟨q.val - 7680, by omega⟩
    have eq : pointSet (7680 + i.val) = q := by
      apply Fin.ext
      change (7680 + (q.val - 7680)) % 8192 = q.val
      omega
    exact eq ▸ rotation_chunk_15 i
  omega

theorem rotation_at (q : PointSet) (i : Fin 13) :
    (fiveCycle q).val.testBit i.val = q.val.testBit (predecessor i.val) := by
  exact beq_iff_eq.mp (List.all_eq_true.mp (rotation_table q) _ (List.mem_range.mpr i.isLt))

end Design13

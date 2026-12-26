import LoomMap

namespace Chomp.Loom.Twill

variable {Z : Chain.Net}

private def bit (x : Bool) : Nat := if x then 1 else 0

private theorem bit_lt (x : Bool) : bit x < 2 := by
  cases x <;> decide

private theorem bit_inj {x y : Bool} (h : bit x = bit y) : x = y := by
  cases x <;> cases y <;> simp_all [bit]

private def rowIndex : Row → Nat
  | .act i | .port i _ => i
  | .pad => 0
  | .strip u _ _ => u.i

private def rowKind : Row → Nat
  | .act _ | .pad => 1
  | .port _ _ => 2
  | .strip .. => 3

private def rowData : Row → Nat
  | .act _ => 0
  | .pad => 1
  | .port _ s => bit s
  | .strip u s _ => 4*u.d + 2*bit u.b + bit s

private def index : Key → Nat
  | .mid t => t
  | .base r => rowIndex r
  | .fresh u => u.i

private def kind : Key → Nat
  | .mid _ => 0
  | .base r => rowKind r
  | .fresh _ => 4

private def payload : Key → Nat
  | .mid _ => 0
  | .base r => rowData r
  | .fresh u => 2*u.d + bit u.b

-- A useful key has one of five kinds and payload at most 19. Each strip
-- block has adjacent payloads for its two sides within the same index.
def code (a : Key) : Nat := 100*index a + (5*payload a + kind a)

private theorem kind_lt (a : Key) : kind a < 5 := by
  cases a with
  | mid =>
    change 0 < 5
    decide
  | base r => cases r <;> simp [kind, rowKind]
  | fresh =>
    change 4 < 5
    decide

private theorem payload_lt (D : Grid Z) {a : Key} (ha : D.useful a) : payload a < 20 := by
  cases a with
  | mid =>
    change 0 < 20
    decide
  | base r =>
    cases r with
    | act =>
      change 0 < 20
      decide
    | pad => decide
    | port i s => exact Nat.lt_trans (bit_lt s) (by decide)
    | strip u s l =>
      have hd : u.d < 5 := ha.1.1
      change 4*u.d + 2*bit u.b + bit s < 20
      have := bit_lt u.b
      have := bit_lt s
      omega
  | fresh u =>
    have hd : u.d < 5 := ha.1
    change 2*u.d + bit u.b < 20
    have := bit_lt u.b
    omega

private theorem index_lt (D : Grid Z) {a : Key} (ha : D.useful a) :
    index a < D.copies + D.length + Z.n + 1 := by
  cases a with
  | mid t =>
    have ht : t < D.length := ha
    change t < _
    omega
  | base r =>
    cases r with
    | act i =>
      have hi : i ≤ Z.n := ha.1
      change i < _
      omega
    | pad =>
      change 0 < _
      omega
    | port i _ =>
      have hi : i < 19 := ha.1
      change i < _
      unfold Grid.copies Grid.length
      omega
    | strip u _ _ =>
      have hi : u.i < D.copies := ha.1.2
      change u.i < _
      omega
  | fresh u =>
    have hi : u.i < D.copies := ha.2
    change u.i < _
    omega

theorem cap (D : Grid Z) {a : Key} (ha : D.useful a) : code a < D.slots := by
  have := index_lt D ha
  have := payload_lt D ha
  have := kind_lt a
  unfold code Grid.slots
  omega

private theorem strip_parts {u v : Block} {s t : Bool}
    (hi : u.i = v.i) (hd : 4*u.d + 2*bit u.b + bit s = 4*v.d + 2*bit v.b + bit t) :
    u = v ∧ s = t := by
  have := bit_lt u.b
  have := bit_lt v.b
  have := bit_lt s
  have := bit_lt t
  have eqD : u.d = v.d := by omega
  have eqB : u.b = v.b := bit_inj (by omega)
  have eqS : s = t := bit_inj (by omega)
  cases u
  cases v
  simp_all

private theorem row_unique {a b : Row} (ha : bare a = a) (hb : bare b = b)
    (hi : rowIndex a = rowIndex b) (hk : rowKind a = rowKind b)
    (hd : rowData a = rowData b) : a = b := by
  cases a <;> cases b <;> simp [rowIndex, rowKind, rowData, bare] at *
  · exact hi
  · exact ⟨hi, bit_inj hd⟩
  · obtain ⟨hu, hs⟩ := strip_parts hi hd
    exact ⟨hu, hs, ha.trans hb.symm⟩

private theorem parts {a b : Key} (hp : payload a < 20) (hq : payload b < 20)
    (h : code a = code b) :
    index a = index b ∧ kind a = kind b ∧ payload a = payload b := by
  have := kind_lt a
  have := kind_lt b
  unfold code at h
  have hi : index a = index b := by omega
  have hd : payload a = payload b := by omega
  exact ⟨hi, by omega, hd⟩

theorem unique (D : Grid Z) {a b : Key} (ha : D.useful a) (hb : D.useful b)
    (h : code a = code b) : a = b := by
  obtain ⟨hi, hk, hd⟩ := parts (payload_lt D ha) (payload_lt D hb) h
  cases a with
  | mid t =>
    cases b with
    | mid => simpa [index] using hi
    | base r => cases r <;> simp [kind, rowKind] at hk
    | fresh => simp [kind] at hk
  | base r =>
    cases b with
    | mid => cases r <;> simp [kind, rowKind] at hk
    | base s => exact congrArg Key.base (row_unique ha.2 hb.2 hi hk hd)
    | fresh => cases r <;> simp [kind, rowKind] at hk
  | fresh u =>
    cases b with
    | mid => simp [kind] at hk
    | base r => cases r <;> simp [kind, rowKind] at hk
    | fresh v =>
      have := bit_lt u.b
      have := bit_lt v.b
      change u.i = v.i at hi
      change 2*u.d + bit u.b = 2*v.d + bit v.b at hd
      have eqD : u.d = v.d := by omega
      have eqB : u.b = v.b := bit_inj (by omega)
      cases u
      cases v
      simp_all

theorem pq (b : Bool) (d i : Nat) : code (pkey b d i false) < code (pkey b d i true) := by
  simp [code, index, kind, payload, pkey, rowIndex, rowKind, rowData, bit]

theorem order (b : Bool) (d i j : Nat) (hij : i < j) :
    code (pkey b d i true) < code (pkey b d j false) := by
  simp [code, index, kind, payload, pkey, rowIndex, rowKind, rowData, bit]
  omega

def numbering (D : Grid Z) : Numbering D where
  code := code
  cap := fun _ => cap D
  unique := fun _ _ => unique D
  pq := fun b d i _ _ => pq b d i
  order := fun b d i j _ hij _ => order b d i j hij

end Chomp.Loom.Twill

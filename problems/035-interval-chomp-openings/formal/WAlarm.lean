import CPins
namespace Current.Wide
noncomputable section
open Watch Pins

/-- A board with its last W-site already struck has the usual parity rule.
    The extra operation makes the unused branch an immediate rejection. -/
def tick (op : Nat) (b : Bool) (s : Nat) :=
  if op=4 then if b then 8 else Bell.pulse 3 false s else Bell.pulse op b s

def bell : Monitor := ⟨tick,fun s=>s==8⟩

theorem idle (b : Bool) (s : Nat) : tick 0 b s=s := Bell.idle b s
def listen (key : Key) (P : Pos) : List Ink → Nat → Nat
 | [],s => s
 | t::l,s => listen key P l (tick (key t.d) (Fan.present P t.x) s)


variable {w : List Tile} {m l : List Ink} {x y t j : Nat} {i : Ink}
         {P : Pos} {D : Order} {key : Key}

theorem listenApp : listen key P (m++l) j=listen key P l (listen key P m j) := by
  induction m generalizing j with
  | nil => rfl
  | cons i m ih => rw [List.cons_append,listen,listen,ih]

theorem scanned (h : Printed w m) (k : key branch=0) :
    scan bell (code key) (feed P) w j=listen key P m j := by
  induction h generalizing j with
  | nil => rfl
  | skip v ih =>
    rw [scan,ih]
    simp only [bell,code,k,idle]
  | bit d v ih =>
    rw [scan,ih,listen]
    simp only [code,bell,feed,d,↓reduceIte,Fan.present]


end
end Current.Wide


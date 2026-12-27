import WJoin
namespace Current.Wide
def tile16 (t k : Nat) := (t >>> (16384*k)) &&& (2^16384-1)

theorem tile_read (t i : Nat) :
    read16 (tile16 t (i/1024)) (i%1024) = read16 t i := by
  unfold read16 tile16
  rw [show (65535 : Nat)=2^16-1 by decide]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]
  by_cases h : j<16
  · rw [show 16384*(i/1024)+(16*(i%1024)+j)=16*i+j by omega,
         decide_eq_true (by omega : 16*(i%1024)+j<16384),Bool.and_true]
  simp [h]

structure Book where
  n : Nat
  page : Nat → Nat

def Book.test (r : Book) (t : Nat) :=
  each (fun i=> r.page i == tile16 t i) r.n

def Book.at16 (r : Book) (t i : Nat) :=
  if i/1024<r.n then read16 (r.page (i / 1024)) (i%1024) else read16 t i

theorem Book.equal {r : Book} {t : Nat} (h : r.test t=true) (i) :
    r.at16 t i=read16 t i := by
  unfold at16
  split
  · next w =>
    have p : r.page (i/1024)=tile16 t (i/1024) := beq_iff_eq.mp (fromEach (p:=fun j=>r.page j == tile16 t j) h w)
    rw [p,tile_read]
  rfl

def load3 (g : Book) (t : Nat) (l : Blocks) (v j : Nat) (b : Bool) :=
  sumRel l j (g.at16 t (2*read16 v 0+b.toNat))
    (g.at16 t (2*read16 v 1+b.toNat)) (g.at16 t (2*read16 v 2+b.toNat))

def tiled (g : Book) (t : Nat) (s l r : Blocks) (j p n : Nat) :=
  each (fun k =>
    let v := s.line (p+k)
    let w := (j >>> (48*k)) &&& 281474976710655
    load3 g t l v (w &&& 16777215) false && load3 g t r v (w >>> 24) true) n

theorem chunk {g : Book} {t j p q : Nat} {s l r : Blocks}
    (a : g.test t=true) (b : tiled g t s l r j p (q-p)=true) :
    Segment t s l r p q := by
  apply part (j:=j)
  unfold tiled load3 at b
  simp only [Book.equal a] at b
  exact b

#print axioms chunk
end Current.Wide

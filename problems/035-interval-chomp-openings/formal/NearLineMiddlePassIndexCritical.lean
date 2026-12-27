import NearLineFansSpec
import NearLineMiddlePassIndexGate
import NearLineMiddleProtectedHolesEnter
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

open Anchor

structure Short (a c : Nat) : Prop where
  zy : ∀ i, k a c+1≤i → i≤a-6 → i%2=1 → Law a c i 3
  zx : ∀ i, k a c+1≤i → i≤a-6 → i%2=1 → Law a c i 5
  yx : ∀ i, k a c-1≤i → i≤a-6 → i%2=1 → Law a c i 6
  xo : ∀ i, k a c-1≤i → i≤a-6 → i%2=1 → Law a c i 12
  all : ∀ i, k a c+3≤i → i≤a-6 → i%2=1 → Law a c i 15
  reply : ∀ {i P}, k a c+3≤i → i≤a-6 → Face a c i 23 P → Quiet a c P (2*a+1)

theorem restore {b : Bool} (s : Size a c) (pr : Pen.Law a c) (short : Short a c)
    (f : After a c b P) (g : oddRange a c b x) (j : low a c b≤y)
    (w : y<x+2*a) : Loss a c off (duo a c P x y) := by
  have := s.width;have := s.offset;have := s.odd;have := s.even
  unfold oddRange lastOdd at g
  have ke : k a c=a+1-c := rfl
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a≤x by split at g <;> omega)
  have low' : low a c b=(if b then 4*a+k a c-2 else 4*a+k a c) := by
    cases b <;> simp [low,move] <;> omega
  have r : Wide a c i := by unfold Wide;split at g <;> omega
  have gate := ZoneGate (afterZone s f)
  have t := gate.wide s r
  have m := Live.play s t (x:=y) (.inr (.inr (by rw [low'] at j; split at j <;> omega)))
  have h := (afterStamp s f).wide s r
  have law : Law a c i (if b then 29 else 23) := by
    cases b
    · simp only [Bool.false_eq_true,↓reduceIte] at g ⊢
      exact noO s pr (by omega) (by omega) (short.yx _ (by omega) (by omega) (by omega))
        (short.reply (by omega) (by omega))
    simp only [↓reduceIte] at g ⊢
    exact noY s (by omega) (by omega) (short.zx _ (by omega) (by omega) (by omega))
      (short.xo _ (by omega) (by omega) (by omega))
  have l : 4*a≤low a c b := by rw [low'];split <;> omega
  have u : 4*a+(i-(c-1))≤low a c b := by
    rw [low'];have := r.2.1;split <;>omega
  have v : 4*a+i≤5*a-6 := by have := g.2.1;omega
  have q : cut a c P (2*a+i) y := ⟨f.full _ j (by omega),by unfold D;omega⟩
  have cnt : E a (duo a c P (2*a+i) y)+1=E a (cut a c P (2*a+i)) :=
    dPop (by omega) (by omega) (by omega) q
  rw [Gate.total s r,Gap.add _ (j:=low a c b) (by omega) (by omega),
    pop0 (r:=low a c b) (by
      intro z d t p
      have := f.clip z p
      unfold low at t;unfold D move at *
      cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at * <;> omega),
    popfull (l:=low a c b) (fun _ j v=>f.full _ j (by omega))] at cnt
  exact law ⟨m.1,m.2,h.cutE s (by omega),by rw [low'] at cnt; split at cnt <;> omega⟩

theorem Gate.back (s : Size a c) (v : Early.CloseCut a c) (f : Gate a c P)
    (st : Stamp a c P n) (b : Flag) (u : b=.z ∨ b=.x) (live : on n b)
    (d : cleared n m b) (l : m=16 ∨ m=19 ∨ m=22 ∨ m=28) :
    pair a c P (atPoint a c b) (2*a+(k a c-3)) := by
  have := s.offset;have := s.width
  have eq : k a c=a+1-c := rfl
  have w : atPoint a c b=3*a-3 ∨ atPoint a c b=3*a-1 := by rcases u with rfl|rfl <;> simp [atPoint]
  have g : Early.Gate a c (cut a c P (atPoint a c b)) :=
    ⟨f.toFrame.keep (by omega),
      fun _ i j=>survives (f.row _ i j) (by omega) (by omega),
      fun _ i j r=>survives (f.next _ i j r) (by omega) (by omega)⟩
  exact both (st.has b live) (f.row _ (by omega) (by omega)) (by omega) (by omega) (by omega)
    (v.short g (st.after s b d) l (by intro z p h;have := p.2;unfold D at this;omega)).2

theorem edgeZ (s : Size a c) (v : Early.CloseCut a c) {b : Bool} (h : After a c b P) :
    pair a c P (3*a-3) (2*a+(k a c-3)) := by
  have g := ZoneGate (afterZone s h)
  cases b
  · exact g.back s v (afterStamp s h) .z (.inl rfl) rfl (m:=22) rfl (by decide)
  exact g.back s v (afterStamp s h) .z (.inl rfl) rfl (m:=28) rfl (by decide)

theorem tips (s : Size a c) (v : Early.CloseCut a c) : Table.Tips a c where
  pen _ _ h := refute (edgeZ s v h).1
  last _ h := refute ((ZoneGate (afterZone s h)).back s v (afterStamp s h) .x
    (.inr rfl) rfl (m:=19) rfl (by decide)).1

theorem critical (s : Size a c) (v : Early.CloseCut a c) (pr : Pen.Law a c) (short : Short a c)
    (peak : Peak a c) : Critical a c where
  near _ g := by
    have d := ZoneGate (initialZone s g)
    exact v.full ⟨d.toFrame,d.row,d.next⟩ (fullStamp s g)
  rebound _ g := refute (edgeZ s v g).2
  bridge P g u i h := by
    have := s.width;have := s.offset;have := s.odd;have := s.even
    have ke : k a c=a+1-c := rfl
    have f := ZoneGate (initialZone s g)
    have r : Wide a c i := by unfold Wide;omega
    apply f.link s r (fullStamp s g) .z (m:=30) rfl
      (bridge s (by omega) (short.yx i (by omega) (by omega) (by omega))
        (short.xo i (by omega) (by omega) (by omega)))
    unfold duo
    change E a (cut a c _ (3*a-3))%2=0
    rw [(f.wide s r).1.count s (Nat.le_refl _) (by omega)]
    rw [popfull (by
      intro z j v
      exact ⟨u _ (by omega) (by omega),by unfold D;omega⟩)]
    omega
  isolated P g i l u e := by
    have f := ZoneGate (initialZone s g)
    exact f.free s ⟨by omega,by omega,e⟩ (fullStamp s g) .p rfl rfl (short.all i l u e)
  last := exitLast s (Table.ex2 s)
  holes := holes s (lowLaw s) (Table.highRule s)
  point b P g := by
    have := s.width;have := s.offset
    have f := ZoneGate (afterZone s g)
    rw [show apex a=2*a+(a-4) by unfold apex;omega]
    cases b
    · exact f.free s (high s) (afterStamp s g) .p rfl rfl peak.zyx
    exact f.free s (high s) (afterStamp s g) .p rfl rfl peak.zxo
  cap P g := by
    have := s.width;have := s.offset
    have f := ZoneGate (initialZone s g)
    rw [show apex a=2*a+(a-4) by unfold apex;omega, f.pass s (high s) (fullStamp s g) (peak31 s peak),
      show 4*a+(a-4-(c-1))=5*a-3-c by omega,show 4*a+(a-4)=5*a-4 by omega]
  corner _ _ g _ t _ j w := restore s pr short g t j w
#print axioms critical

end
end NearPass.Index

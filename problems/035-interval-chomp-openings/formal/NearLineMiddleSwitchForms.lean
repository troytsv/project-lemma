import NearLineMiddleSwitchWide
import NearLineMiddlePassTableLast
import NearLineMiddlePassTableB
namespace NearPass.Switch
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing
open Anchor.Spine

theorem Third.answer (s : Size a c) (ll : LowLaw a c) (tl : TwoRowsLaw a c)
    (hh : HallLaw a c) (pl : ProtectedLaw a c) (ol : OriginLaw a c)
    (wl : WideLaw a c) (ox : OddExit a c) (f : Third a c h y r P)
    (l : a≤z) (p : P z) : Hall.Answer a c (Forms a c) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.odd;have := f.span;have := f.even;have := f.top
  have := f.pos;have := f.before;have := f.parity
  have e:= f.harness s
  by_cases b : z<a+(c-2)
  · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l
    exact f.lowB s ll p (by omega)
  by_cases d : z≤2*a-3
  · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l
    exact f.highMove s tl pl wl (by omega) (by omega) p
  by_cases u : z=2*a-2
  · subst z; exact .inl (e.pen s ll)
  by_cases v : z=2*a-1
  · subst z; exact .inl (e.last s ol)
  by_cases w : z=2*a
  · subst z; exact .inl (e.cZero s hh)
  by_cases g : z<2*a+k a c
  · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤z by omega)
    have := (f.lowC _ (by omega)).mp p
    by_cases j : i%2=0
    · exact .inl (f.evenCMove s pl (by omega) (by omega) j)
    exact .inl (fun b=>ox f (x:=i) (by omega) (by omega) (by omega) ⟨p,b⟩)
  exact f.outer s (by omega) p

theorem solveForms (s : Size a c) (wl : WideLaw a c) (ox : OddExit a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (tl : TwoRowsLaw a c) (hh : HallLaw a c) (sl : ShortLaw a c) (pl : ProtectedLaw a c)
    (ol : OriginLaw a c) (g : Forms a c P) : Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  apply solve (Forms a c) _ g
  rintro Q (⟨h,f⟩|⟨y,r,f⟩|⟨h,y,r,f⟩)
  · have := f.top
    exact ⟨fun z p => by have := f.roof z p; omega,
      Stock.noAttack s ll hl f.toFrame (f.toWing s).zero f.stock (.inl ((f.toWing s).low s)),
      fun _ j r => f.answer s ll hl hh sl pl ol j r⟩
  · have := f.top; have := f.le; have := f.low; have := f.evenR; have := f.even
    have n : T a Q (c-2)%2=0 := by
      unfold T; rw [f.toPacket.count s (by omega) (by omega)]; omega
    exact ⟨fun z p => by have := f.roof z p; omega,
      Stock.noAttack s ll hl f.toFrame (f.prefixB 0 (by omega)) f.stock (.inr n),
      fun _ j r => f.answer s ll hl hh ol j r⟩
  have f1 :=f.harness s
  have :=f.before;have :=f.top;have :=f.span
  exact ⟨fun z p => by have := f.roof z p; omega,
    Stock.noAttack s ll hl f.toFrame f1.zero f.high (.inl (f1.low s)),
    fun _ j r => f.answer s ll tl hh pl ol wl ox j r⟩

theorem solved (s : Size a c) (wl : WideLaw a c) (ox : OddExit a c) (g : Forms a c P) :
    Loss a c off P :=
  solveForms s wl ox (lowLaw s) (Table.highRule s) (Table.double s) (common s).hall
    (Table.shortRule s) (Table.prot s) (Table.origin s) g

theorem Third.loss (s : Size a c) (wl : WideLaw a c) (ox : OddExit a c)
    (f : Third a c h y r P) : Loss a c off P :=
  solved s wl ox (.inr (.inr ⟨_,_,_,f⟩))

#print axioms Third.loss
end
end NearPass.Switch

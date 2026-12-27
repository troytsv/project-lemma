import TinyEightRoofCentral
namespace Interval.Eight.Roof
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 120000
variable {a g m n i j k l z x y t b r e h s : Nat} {P Q:Board}

def lowHit (g m i:Nat) : Bool :=
  if v m=0 then
    if i<7 then
      let w:=base m
      if w<2^(13+i) then (Tower.term g i).testBit (Tower.viewKey i w)
      else (Rock.answer g i).testBit (Rock.addr i (Tower.viewKey i w) (Tower.hiKey i w))
    else center g m i
  else
    if i<7 then Little.first g i (v m) (u m) (nHi m)
    else if i<Little.width (v m) then Little.second g i (v m) (u m)
      else Little.center g (u m) (Rear.tally (u m) 6 (i-6))

def scan (g m i:Nat) :=
  if i<12 then lowHit g m i else if i<14 then center g m i
    else finish g (m%2^31) (i-13)

theorem Row.thin (lo:31≤a) (b:Row a P m) (l:x<12) :
    cut a 8 P x=cut a 8 (shrink a P) x := by
  funext y
  apply propext
  constructor
  · rintro ⟨p,no⟩
    exact ⟨⟨p,by have:=b.1.cap _ p;unfold D at no;omega⟩,no⟩
  exact fun h=>⟨h.1.1,h.2⟩

theorem smallHit (lo:31≤a) (o:a%2=1) (hg:g=3∨g=4) (c:Basic a g)
    (b:Row a P m) (l:x<12) :
    Loss a 8 (Regular.mark a g) (cut a 8 P x) ↔ lowHit g m x := by
  have s:=b.1.shrink lo
  have ev:v (m%2^31)=v m:=by unfold v;omega
  have eu:u (m%2^31)=u m:=by unfold u;omega
  have en:nHi (m%2^31)=nHi m:=by unfold nHi;omega
  unfold lowHit
  split
  · rename_i e
    split
    · rename_i t
      have p:=s.tower lo (Nat.mod_lt _ (by decide)) (ev.trans e)
      rw [show base (m%2^31)=base m by unfold base;rw [en];omega] at p
      rw [b.thin lo l,←p.start lo o hg (by omega),Tower.early,Nat.testBit_or,Bool.or_eq_true,
        Nat.testBit_and,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true,Tower.inv_ok p.small,
        Tower.below_ok,Tower.see_ok (by omega) p.small,Tower.seek_ok (by omega) p.small]
      dsimp only
      split <;>rename_i h <;>simp [h]
    exact b.center lo o hg (by omega) (by omega) (.inr e)
  rename_i e
  rw [b.thin lo l,c.attack s.front (s.all lo (by rwa [ev])) (s.highCap lo (Nat.mod_lt _ (by decide))) x l,
    s.vWord lo,s.lowWord lo,s.highWord,ev,eu,en]
  exact Iff.rfl

theorem midHit (lo:31≤a) (o:a%2=1) (hg:g=3∨g=4) (c:Basic a g)
    (b:Row a P m) (l:a+12≤x) (t:x<2*a-7) :
    Loss a 8 (Regular.mark a g) (cut a 8 P x) ↔
    finish g (m%2^31) (if x=a+12 then 1 else 2) :=
  close lo o hg c (b.1.late lo l t) (b.late lo l t) (Nat.mod_lt _ (by decide))

def point (a i:Nat) := if i<14 then i else a+i-2

theorem scanHit (lo:31≤a) (o:a%2=1) (hg:g=3∨g=4) (c:Basic a g)
    (b:Row a P m) (l:i<16) :
    P (point a i) ∧ (Loss a 8 (Regular.mark a g) (cut a 8 P (point a i)) ↔ scan g m i) := by
  by_cases z:i<14
  · rw [point,ite_eq_left z,scan]
    refine ⟨b.1.full _ (by omega),?_⟩
    split
    · exact smallHit lo o hg c b (by omega)
    exact b.center lo o hg (by omega) (by omega) (.inl (by omega))
  rw [point,ite_eq_right z,scan,ite_eq_right (by omega),ite_eq_right z]
  refine ⟨b.2 _ (by omega) (by omega),?_⟩
  rw [midHit lo o hg c b (by omega) (by omega),show (if a+i-2=a+12 then 1 else 2)=i-13 by split <;>omega]

theorem classify (lo:31≤a) (o:a%2=1) (hg:g=3∨g=4) (c:Basic a g)
    (b:Row a P m) (p:P x) :
    (∃ i,i<42 ∧ x=slot a i) ∨
    ∃ j,j<16 ∧ (Loss a 8 (Regular.mark a g) (cut a 8 P x) ↔ scan g m j) := by
  by_cases y:x<a-7
  · right
    by_cases l:x<12
    · exact ⟨x,by omega,by rw [scan,ite_eq_left l];exact smallHit lo o hg c b l⟩
    refine ⟨12+x%2,by omega,?_⟩
    rw [scan,ite_eq_right (by omega),ite_eq_left (by omega),b.center lo o hg (by omega) y (.inl (by omega))]
    unfold center
    rw [Nat.min_eq_right (by omega:12≤x),Nat.min_eq_right (by omega:12≤12+x%2),
      show (ct m 6 12+(x-12))%2=(ct m 6 12+(12+x%2-12))%2 by omega]
  by_cases t:x<a+12
  · exact .inl ⟨x-(a-7),by omega,by unfold slot;repeat' first | omega | split⟩
  by_cases h:x<2*a-7
  · right
    rw [midHit lo o hg c b (by omega) h]
    split
    · exact ⟨14,by decide,Iff.rfl⟩
    exact ⟨15,by decide,Iff.rfl⟩
  left
  rcases b.1.cap _ p with q|q
  · exact ⟨19+(x-(2*a-7)),by omega,by unfold slot;repeat' first|omega|split⟩
  exact ⟨31+(x-(3*a-6)),by omega,by unfold slot;repeat' first|omega|split⟩

end
end Interval.Eight.Roof

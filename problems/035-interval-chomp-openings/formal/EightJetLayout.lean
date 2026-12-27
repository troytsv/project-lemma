import EightJetDigits
namespace Interval.Eight.Jet
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 2100000
variable {a j t x y z i n b r d : Nat} {P Q : Board}


def seat (a i : Nat) := if i<11 then i else a-3+(i-11)
def core (a : Nat) (P : Board) := pop P 11 (a-12)
def read (a : Nat) (P : Board) : Seed :=
  ⟨digits P 0 11,digits P (a-3) 8,digits P (a+5) 6,core a P%2⟩

theorem present (ha : 31≤a) (h : i<25) :
    (read a P).atI i ↔ P (seat a i) := by
  simp only [read,Seed.atI,seat]
  split
  · next e => simpa only [Nat.zero_add] using (digBit P 0 e)
  split
  · exact digBit P (a-3) (by omega)
  rw [digBit (i:=i-19) (n:=6) P (a+5) (by omega),show a+5+(i-19)=a-3+(i-11) by omega]

theorem basic (ha : 31≤a) (u : i<25) (p : P (seat a i)) :
    read a (cut a 8 P (seat a i)) = (read a P).remove i := by
  have same : core a (cut a 8 P (seat a i)) = core a P := by
    apply popEq;intro j l r
    unfold cut;apply and_iff_left;unfold seat D;split <;> omega
  unfold read;rw [same];unfold Seed.remove
  unfold seat at *
  by_cases z : i<11
  · simp only [ite_eq_left z] at p ⊢
    simp only [Seed.mk.injEq]
    refine ⟨digDrop z (by simpa using p) ?_,digMask ?_,digMask ?_,True.intro⟩
    all_goals intro j b;unfold cut;first | (apply and_congr_right;intro;unfold D;omega) | (apply and_iff_left;unfold D;omega)
  · simp only [ite_eq_right z] at p ⊢
    split
    · simp only [Seed.mk.injEq]
      refine ⟨digEq ?_,digDrop (by omega) p ?_,digEq ?_,True.intro⟩
      all_goals intro j b;unfold cut;first | (apply and_congr_right;intro;unfold D;omega) | (apply and_iff_left;unfold D;omega)
    rw [show a-3+(i-11)=a+5+(i-19) by omega] at p ⊢
    simp only [Seed.mk.injEq]
    refine ⟨digEq ?_,digEq ?_,digDrop (by omega) p ?_,True.intro⟩
    all_goals intro j b;unfold cut;first | (apply and_congr_right;intro;unfold D;omega) | (apply and_iff_left;unfold D;omega)

theorem central (l : 11≤x) (r : x<a-12) (p : P x) :
    read a (cut a 8 P x) = {(read a P) with p := 1-core a P%2} := by
  have dec : core a (cut a 8 P x)+1=core a P := by
    apply popDrop l r p
    intro j b c;unfold cut;first | (apply and_congr_right;intro;unfold D;omega) | (apply and_iff_left;unfold D;omega)
  simp only [read,Seed.mk.injEq]
  refine ⟨digEq ?_,digEq ?_,digEq ?_,by omega⟩
  all_goals intro j b;unfold cut;apply and_iff_left;unfold D;omega

def Spots (a : Nat) (P : Board) : Prop :=
  ∀ x,P x → x<a+11 ∧ (x<a-12 ∨ a-3≤x)

theorem point {s : Seed} (ha : 31≤a) (h : i<26) (p : s.atI i)
    (e : read a P=s) : ∃ x,P x ∧ read a (cut a 8 P x)=s.remove i := by
  subst s
  by_cases l : i<25
  · have v := (present ha l).mp p
    exact ⟨_,v,basic ha l v⟩
  have eq : i=25 := by omega
  subst i
  have one : core a P%2=1 := by simpa [Seed.atI,read] using p
  obtain ⟨x,l,r,p⟩ := popPoint (l:=11) (r:=a-12) (P:=P) (by unfold core at one;omega)
  exact ⟨x,p,by rw [central l r p,one];rfl⟩

theorem locate (ha : 31≤a) (b : x<a+11) (r : x<11 ∨ a-3≤x) :
    ∃ i,i<25 ∧ x=seat a i := by
  by_cases e : x<11
  · exact ⟨x,by omega,by rw [seat,ite_eq_left e]⟩
  exact ⟨11+(x-(a-3)),by omega,by rw [seat,ite_eq_right (by omega)];omega⟩

theorem terminal {K n} (ha : 31≤a) (tab : Table K n)
    (cap : Spots a P) (known : Known K n (read a P)) : Loss a 8 (trigger a) P := by
  induction z : count P (a+11) using Nat.strongRecOn generalizing P with
  | ind _ ih =>
    refine recursion.mpr ⟨?_,?_⟩
    · change ¬(read a P).hit=true;rw [tab.quiet _ known];decide
    rintro ⟨x,p,t⟩
    have next {y} (q : cut a 8 P x y) (h : Known K n (read a (duo a 8 P x y))) : False := by
      have dec:=size_down (Q:=duo a 8 P x y) (fun _ q=>q.1.1) p
        (fun q=>q.1.2 (.inl rfl)) (a+11) (cap _ p).1
      exact (recursion.mp t).2 ⟨y,q,ih _ (z ▸ dec) (fun _ q=>cap _ q.1.1) h rfl⟩
    have jump {i} (h : i<26) (live : (read a P).atI i)
        (eq : read a (cut a 8 P x)=(read a P).remove i) : False := by
      rcases tab.turn _ known i h live with w|⟨j,d,m,v⟩
      · apply (recursion.mp t).1;change (read a (cut a 8 P x)).hit=true;rwa [eq]
      obtain ⟨y,q,e⟩:=point ha d m eq
      exact next q (by unfold duo;rwa [e])
    obtain ⟨b,v⟩:=cap x p
    by_cases w : x<11 ∨ a-3≤x
    · obtain ⟨i,l,rfl⟩:=locate ha b w
      exact jump (by omega) ((present ha l).mpr p) (basic ha l p)
    have eq:=central (by omega : 11≤x) (by omega : x<a-12) p
    by_cases o : core a P%2=1
    · exact jump (i:=25) (by decide) (by simp [Seed.atI,read,o]) (by rw [eq,o];rfl)
    have ev : core a P%2=0 :=by omega
    obtain ⟨y,l,r,q,d⟩:=popOther (by omega : 11≤x) (by omega) p ev
    have c : cut a 8 P x y :=⟨q,by unfold D;omega⟩
    refine next c ?_
    unfold duo;rw [central l r c]
    have e : core a (cut a 8 P x)%2=1 := by
      have t:=congrArg Seed.p eq
      change core a (cut a 8 P x)%2=1-core a P%2 at t
      rw [t,ev]
    rw [e,eq];simpa [read,ev] using known
#print axioms terminal

end
end Interval.Eight.Jet


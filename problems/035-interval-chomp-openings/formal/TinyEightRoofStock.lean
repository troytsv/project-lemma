import TinyEightRoofRead
namespace Interval.Eight.Roof
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 120000
variable {a g m n i j k l z x y t b r e h s : Nat} {P Q:Board}

def ct (m k:Nat) : Nat→Nat
  | 0=>0
  | j+1=>ct m k j + (if k≤j ∧ (u m).testBit j then 1 else 0)

def seek (m d:Nat) : Nat→Nat→Nat
  | _,0 =>d
  | k,n+1 => if (u m).testBit k then k else seek m d (k+1) n

def beginAt (m e:Nat) := seek m (if e=1 then 13 else 12) 6 6
def classOf (m e:Nat) := 4+2*((ct m 6 12 + (if e=0 then 0 else 1))%2)+beginAt m e%2

theorem View.ct (lo:31≤a) (b:View a P m) (k:Nat) (l:r≤12) :
    pop P (a+k) (a+r) = Roof.ct m k r := by
  induction r with
  | zero=>exact pop0 (fun x u v=>by omega)
  | succ r ih=>
    rw [Roof.ct,Nat.add_succ,pop,ih (by omega)]
    simp only [Nat.add_le_add_iff_left]
    rcases digit P (a+r) with ⟨p,q⟩|⟨p,q⟩
    · simp [p,(b.lowBits lo (by omega)).mpr q]
    have t:¬(u m).testBit r:=fun h=>q ((b.lowBits lo (by omega)).mp h)
    simp [p,t]

theorem View.seek (lo:31≤a) (b:View a P m) (u:k+n≤12) (d:Nat) :
    (k≤Roof.seek m d k n ∧ Roof.seek m d k n<k+n ∧ P (a+Roof.seek m d k n) ∧
      ∀ x,a+k≤x→x<a+Roof.seek m d k n→¬P x)
    ∨ (Roof.seek m d k n=d ∧ ∀ x,a+k≤x→x<a+(k+n)→¬P x) := by
  induction n generalizing k with
  | zero=>exact Or.inr ⟨rfl,fun _ l h=>by omega⟩
  | succ n ih=>
    rw [Roof.seek]
    split
    · rename_i p
      exact Or.inl ⟨by omega,by omega,(b.lowBits lo (by omega)).mp p,fun _ l h=>by omega⟩
    rename_i no
    have t:¬P (a+k):=fun p=>no ((b.lowBits lo (by omega)).mpr p)
    rcases ih (k:=k+1) (by omega) with ⟨l,h,p,e⟩|⟨f,e⟩
    · refine Or.inl ⟨by omega,by omega,p,?_⟩
      intro x l h
      by_cases y:x=a+k
      · rwa [y]
      exact e _ (by omega) h
    refine Or.inr ⟨f,?_⟩
    intro x l h
    by_cases y:x=a+k
    · rwa [y]
    exact e _ (by omega) (by omega)

theorem Hole.first (lo:31≤a) (h:Hole a P e) :
    let z:=if e=1 then 13 else 12
    P (a+z) ∧ ∀ x,a+12≤x→x<a+z→¬P x := by
  rcases h with ⟨rfl,f⟩|⟨y,l,r,rfl,p⟩
  · exact ⟨f _ (by dsimp;omega) (by dsimp;omega),fun _ l h=>by dsimp at h;omega⟩
  simp only
  split
  · rename_i hy;subst y;rw [ite_eq_left rfl]
    exact ⟨(p _ (by omega) (by omega)).mpr (by omega),fun x l h q=>(p _ l (by omega)).mp q (by omega)⟩
  rw [ite_eq_right (by decide:¬2=1)]
  exact ⟨(p _ (by omega) (by omega)).mpr (by omega),fun _ l h=>by omega⟩

theorem View.first (lo:31≤a) (b:View a P m) (h:Hole a P e) :
    Chain.First a P (a+beginAt m e) := by
  right
  unfold beginAt
  rcases b.seek lo (by decide:6+6≤12) (if e=1 then 13 else 12) with ⟨l,r,p,n⟩|⟨f,n⟩
  · exact ⟨by omega,by omega,p,n⟩
  rw [f]
  have q:=h.first lo
  refine ⟨by split <;>omega,by split <;>omega,q.1,?_⟩
  intro x l r
  by_cases z:x<a+12
  · exact n _ l z
  exact q.2 _ (by omega) r

theorem Hole.count (lo:31≤a) (h:Hole a P e) :
    pop P (a+12) (2*a-7)=a-19-(if e=0 then 0 else 1) := by
  rcases h with ⟨rfl,f⟩|⟨y,l,r,rfl,p⟩
  · rw [popfull f];simp;omega
  have q:=popDrop (P:=allPts) (Q:=P) l r trivial (fun x l h=>by simpa [allPts] using p x l h)
  rw [popfull (P:=allPts) (fun _ _ _=>trivial)] at q
  repeat' first | omega | split

theorem View.shape (lo:31≤a) (o:a%2=1) (b:View a P m) (h:Hole a P e) :
    Tower.Shape a P (classOf m e) := by
  refine ⟨_,b.first lo h,?_⟩
  rw [Tower.kind,Chain.stock,Rim.popAdd _ (show a+6≤a+12 by omega) (show a+12≤2*a-7 by omega),
    h.count lo,b.ct lo _ (by decide),Nat.add_sub_cancel_left]
  unfold classOf
  repeat' first | omega | split

end
end Interval.Eight.Roof

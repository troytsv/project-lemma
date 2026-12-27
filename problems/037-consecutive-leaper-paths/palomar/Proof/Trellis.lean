module

public import Proof.Bindings
public import Proof.Weave
public import Proof.Represent

@[expose] public section

namespace Thin.Fold

def tailCell (r m a : Int) := region 0 (r+1) (2*r+1-m) ((a+1-(2*r+1-m))%2)
def weight (r m : Int) := tips (2*r+1-m)

def raiseCol (m : Int) (x : Dot) : Dot := (x.1,x.2+m)
def aim (r m : Int) (x y : Dot) : Dot := (min x.1 y.1,min x.2 y.2+m-2*r)
def mesh (r m : Int) (E : Wire) : Wire :=
  fun p q => ∃ x y, E x y ∧ p=raiseCol m x ∧ q=aim r m x y

structure Net (r m a : Int) (e f : Int → Int) (E : Wire) : Prop where
  rev : ∀ ⦃x y⦄, E x y → E y x
  near : ∀ ⦃x y⦄, E x y → tailCell r m a x ∧ tailCell r m a y ∧ ThinWrap.diag x y
  loads : ∀ x, tailCell r m a x → Tally (E x) (2-weight r m e f x)
  reach : ∀ P : Dot → Prop, (∀ ⦃x y⦄, E x y → (P x ↔ P y)) →
    (∀ x, tailCell r m a x → 0<weight r m e f x → P x) → ∀ x, tailCell r m a x → P x

variable {r m a : Int} {e f : Int → Int} {E : Wire} {x y u v : Dot}

theorem netOf (h : Patch (tailCell r m a) (weight r m e f)) : ∃ E, Net r m a e f E := by
  obtain ⟨E,s,q,l,c⟩ := h
  exact ⟨E,s,q,l,c⟩

theorem aim_symm (r m : Int) (x y : Dot) : aim r m x y = aim r m y x := by
  simp only [aim,Prod.mk.injEq];omega

theorem shift_inj {x y : Dot} (h : raiseCol m x = raiseCol m y) : x=y := by
  apply Prod.ext <;> simp only [raiseCol,Prod.mk.injEq] at h <;> omega

theorem tail_mark (b : Room r m a) (x : Dot) :
    tailCell r m a x ↔ Gnd r m a (raiseCol m x) ∧ m≤(raiseCol m x).2 := by
  obtain ⟨_,_,_,_,_⟩ := b
  simp only [Gnd,raiseCol,tailCell,region];omega

namespace Net
variable (N : Net r m a e f E)
include N

theorem unique (i : E x y) (j : E u v) (eq : aim r m x y=aim r m u v) :
    (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  obtain ⟨hx,_,w⟩ := N.near i
  obtain ⟨hu,_,p⟩ := N.near j
  simp only [tailCell,region,ThinWrap.diag,aim,Prod.mk.injEq] at hx hu w p eq
  have colmatch (a b c d : Int) (l : a+1=b ∨ b+1=a)
      (h : c+1=d ∨ d+1=c) (t : min a b=min c d) :
      (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by omega
  have first := colmatch _ _ _ _ w.1 p.1 eq.1
  have last := colmatch _ _ _ _ w.2 p.2 (by omega)
  have d : (x.1+x.2)%2=(u.1+u.2)%2 := hx.2.2.2.2.trans hu.2.2.2.2.symm
  clear hx hu eq
  rcases first with h|h <;> rcases last with j|j
  · exact .inl ⟨Prod.ext h.1 j.1,Prod.ext h.2 j.2⟩
  · omega
  · omega
  exact .inr ⟨Prod.ext h.1 j.1,Prod.ext h.2 j.2⟩

theorem span (b : Room r m a) (size : r≤m) : Span r m a (mesh r m E) := by
  constructor
  · rintro p q ⟨x,y,h,rfl,rfl⟩
    obtain ⟨l,t,g⟩ := N.near h
    have k := (tail_mark b x).mp l
    refine ⟨k.1,?_⟩
    obtain ⟨_,_,_,_,_⟩ := b
    simp only [tailCell,region,ThinWrap.diag,Gnd,raiseCol] at k l t g
    have parity : (x.1+(x.2+m))%2=a := by omega
    have addr : col r a (raiseCol m x)=x.2+m := ite_eq_left parity
    simp only [Key,Leg,addr]
    simp only [raiseCol,aim]
    omega
  rintro p q ⟨x,y,h,rfl,rfl⟩
  have ne : raiseCol m x≠raiseCol m y := by
    intro u
    have g := (N.near h).2.2.1
    have := congrArg Prod.fst (shift_inj u)
    omega
  apply Tally.double ne
  intro p
  constructor
  · rintro ⟨z,w,d,rfl,s⟩
    rcases N.unique h d s with e|e
    · exact .inl (congrArg _ e.1.symm)
    exact .inr (congrArg _ e.2.symm)
  rintro (rfl|rfl)
  · exact ⟨x,y,h,rfl,rfl⟩
  exact ⟨y,x,N.rev h,rfl,aim_symm _ _ _ _⟩

theorem range {p q} (h : mesh r m E p q) : m≤p.2 ∧ m-2*r≤q.2 ∧ q.2<0 := by
  obtain ⟨x,y,h,rfl,rfl⟩ := h
  have := N.near h
  simp only [tailCell,region,ThinWrap.diag] at this
  simp only [raiseCol,aim];omega

theorem rate (x : Dot) (hx : tailCell r m a x) :
    Tally (mesh r m E (raiseCol m x)) (2-weight r m e f x) := by
  apply (N.loads x hx).map (aim r m x)
  · exact fun y g => ⟨x,y,g,rfl,rfl⟩
  · intro y z i j h
    rcases N.unique i j h with e|e
    · exact e.2
    exact e.2.trans e.1
  rintro q ⟨u,v,g,p,rfl⟩
  obtain rfl := shift_inj p
  exact ⟨v,g,rfl⟩

theorem inside (P : Dot → Prop) (s : Holds (mesh r m E) P)
    (ends : ∀ z, tailCell r m a z → 0<weight r m e f z → P (raiseCol m z)) :
    ∀ z, tailCell r m a z → P (raiseCol m z) :=
  N.reach _ (fun x y h => s ⟨x,y,h,rfl,rfl⟩ ⟨y,x,N.rev h,rfl,aim_symm _ _ _ _⟩) ends

end Net
end Thin.Fold

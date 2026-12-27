module

public import Proof.DiamondLine
public import Proof.Spine
public import Proof.Ribbon

@[expose] public section
namespace Thin.Cord.One
open Fold ThinWrap Peel Loss

def middle (r : Int) := box 0 r 1 (r-1)
def inner (r : Int) := box 0 (r-1) 1 r
def flank (r : Int) (p : Dot) :=
  0≤p.1 ∧ p.1≤r ∧ (p.2=0 ∨ p.2=r ∨ (r+1≤p.2 ∧ p.2≤2*r ∧ (p.1+p.2)%2=0))
def outer (r : Int) (p : Dot) :=
  0≤p.1 ∧ p.1<r ∧ (-r≤p.2 ∧ p.2≤0 ∨ r+1≤p.2 ∧ p.2≤2*r+1)

def Wings (r i j : Int) :=
  ∃ M E N K,
    Strand r 0 M E (.inl (0,1)) (.inr (0,i)) ∧
    Strand r 0 N K (.inr (r-1,1)) (.inr (0,j)) ∧
    Split M N ∧ Split E K ∧ (∀ p, cup M N p ↔ middle r p) ∧
      ∀ p, cup E K p → inner r p

def Weft (r i j c : Int) :=
  ∃ M E N K,
    Chain r 0 M E (0,i) (r,0) ∧
    Chain r 0 N K (0,j) (0,c) ∧
    Split M N ∧ Split E K ∧ (∀ p, cup M N p ↔ flank r p) ∧
      ∀ p, cup E K p → outer r p

variable {r i j c b d : Int}

/-- The two pieces of diamond alternate with the two complementary pieces.
    The entries 1 and r both connect to the corresponding rail. -/
theorem close (hr : 3≤r) (u : i=b ∨ i=b+1) (v : j=d ∨ j=d+1)
    (D : Wings r i j) (W : Weft r b d c) :
    Chain r 0 (Gnd r (r+1) 0) (Key r (r+1)) (0,1) (0,c) := by
  obtain ⟨A,E,C,G,x,z,ac,eg,m,k⟩ := D
  obtain ⟨B,F,D,J,y,w,bd,fj,n,l⟩ := W
  have marks : Split (cup A C) (cup B D) := by
    intro p f g
    have t := (m _).1 f
    have s := (n _).1 g
    simp only [middle,box,flank] at t s; omega
  have keys : Split (cup E G) (cup F J) := by
    intro p f g
    have t := k _ f
    have s := l _ g
    simp only [inner,box,outer] at t s; omega
  have xy := x.glue y (by change Leg r 0 (0,b) (0,i); simp only [Leg,col];split <;> omega)
    (fun p f g => marks p (.inl f) (.inl g)) (fun p f g => keys p (.inl f) (.inl g))
  have xyz := xy.glue z (by change Leg r 0 (r,0) (r-1,1);simp only [Leg,col];split <;> omega)
    (fun p f g => f.elim (fun h => ac p h g) (fun h => marks p (.inr g) (.inl h)))
    (fun p f g => f.elim (fun h => eg p h g) (fun h => keys p (.inr g) (.inl h)))
  have all' := xyz.glue w (by change Leg r 0 (0,d) (0,j);simp only [Leg,col];split <;> omega)
    (by
      rintro p ((f|f)|f) g
      · exact marks p (.inl f) (.inr g)
      · exact bd p f g
      exact marks p (.inr f) (.inr g))
    (by
      rintro p ((f|f)|f) g
      · exact keys p (.inl f) (.inr g)
      · exact fj p f g
      exact keys p (.inr f) (.inr g))
  refine all'.change ?_ ?_ rfl rfl
  · intro p
    have sh : cup (cup (cup A B) C) D p ↔ cup A C p ∨ cup B D p := by
      simp only [cup]; exact ⟨fun h => by
        rcases h with ((a|a)|a)|a
        · exact .inl (.inl a)
        · exact .inr (.inl a)
        · exact .inl (.inr a)
        exact .inr (.inr a),fun h => by
        rcases h with (a|a)|(a|a)
        · exact .inl (.inl (.inl a))
        · exact .inl (.inr a)
        · exact .inl (.inl (.inr a))
        exact .inr a⟩
    rw [sh,m,n]
    simp only [middle,box,flank,Gnd];omega
  intro p f
  have key : inner r p ∨ outer r p := by
    rcases f with ((a|a)|a)|a
    · exact .inl (k _ (.inl a))
    · exact .inr (l _ (.inl a))
    · exact .inl (k _ (.inr a))
    exact .inr (l _ (.inr a))
  simp only [inner,box,outer] at key
  unfold Key;omega

private theorem printH (p : Dot) (x : Dot) (e : x=H p) : ink x=.inl p := e ▸ inkH p
private theorem printV (p : Dot) (x : Dot) (e : x=Vsite p) : ink x=.inr p := e ▸ inkV p

theorem straight (hr : 3≤r) : Wings r 1 r := by
  have a := (Strand.mark (r:=r) (a:=0) (0,1)).extend (q:=(0,1))
    (by simp only [Leg,col]; split <;> omega) (fun h => h)
  have b := (diamondLine r 0 (oTrim r (by omega)) (by
    intro p f; simp only [cell] at f;omega)).clear.reverse
  rw [printV (r-1,1) _ (by simp only [Vsite,Prod.mk.injEq]; omega),
      printV (0,r) (1,2*r-2) rfl] at b
  refine ⟨_,_,_,_,a,b,?_,?_,?_,?_⟩
  · rintro ⟨x,y⟩;simp only [spot,cell,H,Ne,Prod.mk.injEq];omega
  · rintro ⟨x,y⟩;simp only [cup,noneAt,spot,cell,Vsite,Ne,Prod.mk.injEq,false_or];omega
  · rintro ⟨x,y⟩;simp only [cup,spot,cell,H,Ne,Prod.mk.injEq,middle,box];omega
  rintro ⟨x,y⟩;simp only [cup,noneAt,spot,cell,Vsite,Ne,Prod.mk.injEq,inner,box,false_or];omega

theorem crossed (hr : 3≤r) : Wings r r 1 := by
  have top : Rope (flat 0 1 (2*r-2)) (0,1) (1,2*r-2) := by
    apply flatRun <;> simp only [flat] <;> omega
  have rest := (point (1,0)).join (sAt 2 0 (r-1) (by omega) (by omega))
    (by intro p f h; rw [f] at h; simp only [sBox] at h;omega)
    ⟨.inl rfl,.inl rfl⟩
  have a := (diamondLine r 0 top (fun _ h => h.2.2.2.2)).clear
  have b := (diamondLine r 0 rest (by
    intro p f; rcases f with g|g
    · rw [g]; rfl
    exact g.2.2.2.2)).clear.reverse
  rw [printH (0,1) (0,1) rfl,printV (0,r) (1,2*r-2) rfl] at a
  rw [printV (r-1,1) (2+2*(r-1)-1,0) (by simp only [Vsite,Prod.mk.injEq];omega),
    printV (0,1) (1,0) rfl] at b
  refine ⟨_,_,_,_,a,b,?_,?_,?_,?_⟩
  · rintro ⟨x,y⟩;simp only [flat,H,sBox,Prod.mk.injEq];omega
  · rintro ⟨x,y⟩;simp only [flat,Vsite,sBox,Prod.mk.injEq];omega
  · rintro ⟨x,y⟩;simp only [cup,flat,H,sBox,Prod.mk.injEq,middle,box];omega
  rintro ⟨x,y⟩;simp only [cup,flat,Vsite,sBox,Prod.mk.injEq,inner,box];omega

end Thin.Cord.One

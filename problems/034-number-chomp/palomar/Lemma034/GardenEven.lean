module

public import Lemma034.GardenRows

@[expose] public section

namespace Chomp.Garden
open Numbers Series Fan Exchange Box Spikes Actual Fence
variable {S U V A B C D E F G H W L P Q : Pool} {m N x y p q i j k z t h a b : Nat}
def Green (S U : Pool) (N : Nat) :=
  ∃ A B, Split S U A B N ∧ num N (low S U)%2=0 ∧ num N A%2=0 ∧ num N B%2=0

def Soon (S U : Pool) (N : Nat) :=
  ∃ p, safe U p ∧ Green S (remove S U p) N

theorem no_value (a : A i) (h : i<N) (e : num N A=0) : False := by
  have q := piece h fun i => Box.one (A i)
  rw [hit a] at q
  unfold num at e
  omega

theorem any_support (s : Shared S A) (w : num N A≠0) :
    ∃ p, support S A p ∧ num N (remove S A p)=0 := by
  obtain ⟨p,r,h⟩ := s
  obtain ⟨i,_,a⟩ := Fan.nonempty w
  exact ⟨p,⟨r,i,a,h _ a⟩,zcount _ fun j v => v.2 (h _ v.1)⟩

namespace Split
variable (v : Split S U A B N)
include v

theorem removeL (g : Numerical S m) (a : num N A≠0) (b : num N B%2=0)
    (l : num N (low S U)%2=1) : Soon S U N := by
  obtain ⟨x,h,u⟩ := any_support v.left a
  have r := visible v.d v.lo h
  have := v.d.lost g r
  exact ⟨x,⟨r.2,h.1.1.2⟩,_,_,v.cutL g h,by omega,by omega,b⟩

theorem erase (g : Numerical S m) (a : num N A%2=1) (b : num N B%2=0) :
    Soon S U N := by
  by_cases l : num N (low S U)%2=1
  · exact v.removeL g (by omega) b l
  obtain ⟨x,_,u⟩ := Fan.nonempty (U:=A) (N:=N) (by omega)
  have h := v.lo x u
  have := target_move g v.d v.row v.lo u
  exact ⟨x,h.1,_,_,v.topL g u,by rw [lower_unchanged g v.d h];omega,by omega,b⟩

theorem off (g : Numerical S m) (a : num N A%2=0) (b : num N B%2=0)
    (l : num N (low S U)%2=1) : Soon S U N := by
  by_cases c : num N A≠0
  · exact v.removeL g c b l
  by_cases e : num N B≠0
  · exact v.flip.removeL g e a l
  obtain ⟨x,_,w⟩ := Fan.nonempty (U:=low S U) (N:=N) (by omega)
  have p := v.cut g x
  have q : ¬underTop S A x := by
    rintro ⟨j,t,_⟩
    exact c fun z => no_value t (v.d.bd (v.lo j t).1.1) z
  have r : ¬underTop S B x := by
    rintro ⟨j,t,_⟩
    exact e fun z => no_value t (v.d.bd (v.ro j t).1.1) z
  rw [nocut q,nocut r] at p
  have := v.d.lost g w
  exact ⟨x,⟨w.2,w.1.1.2⟩,A,B,p,by omega,a,b⟩

theorem lowL (g : Numerical S m) (r : low S U x) (h : remove S B x=B)
    (b : num N B%2=0) (l : num N (low S U)%2=0) :
    Soon S (remove S U x) N := by
  have w := v.cut g x
  rw [h] at w
  have := v.d.lost g r
  by_cases u : num N (remove S A x)%2=0
  · exact w.off g u b (by omega)
  exact w.erase g (by omega) b

theorem highL (g : Numerical S m) (r : A x) (a : num N A%2=0) (b : num N B%2=0) :
    Soon S (remove S U x) N := by
  have := target_move g v.d v.row v.lo r
  exact (v.topL g r).erase g (by omega) b

end Split

theorem green_win (g : Numerical S m) (v : Green S U N) : Losing S U := by
  generalize eq : num N U=k
  induction k using Nat.strongRecOn generalizing U with
  | ind k ih =>
    obtain ⟨A,B,s,l,a,b⟩ := v
    apply Losing.make
    intro x w
    have response : Soon S (remove S U x) N := by
      by_cases h : Atom S x
      · by_cases p : underTop S B x
        · exact s.flip.lowL g ⟨h,w.1⟩ (alt s.bare.symm ⟨h,p⟩) a l
        exact s.lowL g ⟨h,w.1⟩ (nocut p) b l
      rcases (s.both x).mp ⟨w,h⟩ with r|r
      · exact s.highL g r a b
      exact s.flip.highL g r b a
    obtain ⟨y,t,h⟩ := response
    exact ⟨y,t,ih _ (Nat.lt_of_lt_of_eq
      (Nat.lt_trans ((s.d.cut g _).size g t) (s.d.size g w)) eq) h rfl⟩

theorem Soon.fails (g : Numerical S m) (f : Soon S U N) : ¬Losing S U := by
  obtain ⟨p,t,w⟩ := f
  exact fun u => losing_excludes u p t (green_win g w)

end Chomp.Garden

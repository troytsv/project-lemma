import NearLineMiddleProtectedTail
namespace NearPass.Guarded
open Interval NearRim Band Hall
noncomputable section
variable {a c i j t b l m r x y z : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem E.noTail (s : Size a c) (u : E a c r P) (l : r≤i) (m : i<a) (p : P (a+i))
    (ex : ¬∃ y, r<y ∧ P (2*a+y)) (k : i<c-2 ∨ ¬P (2*a-1)) :
    Answer a c (EvenState a c) (cut a c P (a+i)) := by
  have := s.width; have := s.offset; have := u.le
  have clear : ∀ z, 2*a≤z → P z → z<2*a+r := by
    intro z j q; obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le j
    have ne : v≠r := fun g => u.absent (g ▸ q)
    have l : v≤r := Nat.le_of_not_gt fun j => ex ⟨v,j,q⟩
    omega
  obtain ⟨f,v⟩ := linkOf u.mate
  by_cases red : Red a c r P i
  · obtain ⟨h,g,_,q⟩ := v.path i red
    exact extendB s u p q m (by omega) (by omega) l h (.inl ⟨red.2.1,by have := red.2.1; omega⟩)
      (.inl fun z t p => by have := clear z t p; omega) (fun _ b => (v.remove s red b).mate)
  by_cases hit : ∃ j, Red a c r P j ∧ f j=i
  · obtain ⟨j,r',g⟩ := hit
    obtain ⟨_,a1,_,_⟩ := v.path j r'
    have := r'.2.1; have := r'.1
    refine extendB s u p r'.2.2.1 m (by omega) (by omega) l r'.1 (.inl ⟨by omega,by omega⟩)
      (.inl fun z t p => by have := clear z t p; omega) ?_
    intro Q same
    exact (v.remove s r' (Q:=Q) (fun z m => by rw [same _ m,g]; exact and_congr_right (fun _ => and_comm))).mate
  have free : FreeB a c r P f i := ⟨red,fun j r e => hit ⟨j,r,e⟩⟩
  have paired : pop P (a+r) (2*a)%2=0 := by
    have b := u.eb; have t := u.toCore.lower s; have := u.even
    unfold above at b; unfold U at t; rw [Gap.add _ (j:=a+r) (by omega) (by omega)] at b; omega
  have pick : ∃ j, r≤j ∧ j<a ∧ j≠i ∧ P (a+j) ∧ FreeB a c r P f j ∧
      (j=a-1 ∨ ¬P (2*a-1)) := by
    by_cases w : P (2*a-1)
    · have g : i<c-2 := k.resolve_right (fun j => j w)
      exact ⟨a-1,by omega,by omega,by omega,by rwa [show a+(a-1)=2*a-1 by omega],
        v.free (by omega),.inl rfl⟩
    obtain ⟨j,y,z,e,b,d⟩ := v.other s p l m free paired
    exact ⟨j,y,z,e,b,d,.inr w⟩
  obtain ⟨j,b,j',n,q,h,e⟩ := pick
  exact extendB s u p q m j' n.symm l b (.inr (.inr e))
    (.inl fun z t p => by have := clear z t p; omega)
    (fun _ same => (v.shrink s same (fun x y _ _ => ⟨free.2 x y,h.2 x y⟩)).mate)

theorem evenGood (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (u : E a c r P) : Loss a c off P := by
  have := s.width; have := s.offset
  refine step s (I:=EvenState a c) ?_ ⟨r,u⟩
  rintro Q ⟨r,v⟩
  refine ⟨r,v.toCore,v.free s ll hl,?_⟩
  intro x l p
  by_cases k : x<2*a
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
    by_cases b : i<r
    · exact v.front s ll hl hh b p
    by_cases j : c-2≤i ∧ Q (2*a-1)
    · exact v.high s j.1 (by omega) p j.2
    have side : i<c-2 ∨ ¬Q (2*a-1) := by
      by_cases n : i<c-2
      · exact .inl n
      exact .inr (fun q => j ⟨by omega,q⟩)
    by_cases tail : ∃ y, r<y ∧ Q (2*a+y)
    · exact v.tail s (by omega) (by omega) p tail side
    exact v.noTail s (by omega) (by omega) p tail side
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2*a≤x)
  exact v.cutC s hh p

end
end NearPass.Guarded

namespace NearPass
open Interval NearRim Guarded
noncomputable section
variable {a c : Nat}

theorem extendedE (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c) :
    ExtendedELaw a c :=
  fun f d l r e b t ec eb g m => evenGood s ll hl hh ⟨⟨f,d,l,r,b,t⟩,e,ec,eb,g,m⟩

theorem protectedLaw (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c) :
    ProtectedLaw a c := by
  have := s.width; have := s.offset
  constructor
  · intro r P f d l v e b t ec eb g m
    refine extendedE s ll hl hh f d l v e b t ec eb ?_ m
    intro p
    refine ⟨c-3,by omega,?_,fun i q => by have := d _ q; omega⟩
    rw [show a+k a c+(c-3)=2*a-2 by unfold k; omega]; exact g p
  intro r P f d l v e b t ec eb el x y z
  exact oddGood s ll hl hh ⟨⟨f,d,l,v,b,t⟩,e,ec,eb,el,x,y,z⟩

#print axioms extendedE
#print axioms protectedLaw
end
end NearPass

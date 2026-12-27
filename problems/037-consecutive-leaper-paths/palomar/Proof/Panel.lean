module

public import Proof.Face
public import Proof.Strand
public import Proof.Represent
public import Proof.ThreadIn

@[expose] public section
namespace Thin.Cord
open Fold

def paint (r a : Int) (u : Place) : Point := draw r.toNat a.toNat (name r a u)

theorem show_panel {r m a : Int} {x y : Dot} (h : Room r m a)
    (d : Chain r a (Gnd r m a) (Key r m) x y) :
    Panel r.toNat (2*r+1+m).toNat a.toNat (paint r a (.inl x)) (paint r a (.inl y)) := by
  obtain ⟨T,H,_⟩ := d
  have hr := h.pos
  have ha := h.shade
  have f : ∀ ⦃u⦄, T.Has u → Fits a.toNat 0 (2*r+1+m).toNat r.toNat (name r a u) ∧
      Fold.read r (name r a u)=u := by
    rintro (p|q) b
    · exact h.print ((H.marks _).1 b)
    exact Room.key (H.keys b)
  have inj : ∀ ⦃u v⦄, T.Has u → T.Has v → paint r a u=paint r a v → u=v := by
    intro u v k t e
    have b := (draw_label (f k).1).symm.trans
      ((congrArg (label r.toNat) e).trans (draw_label (f t).1))
    exact (f k).2.symm.trans ((congrArg (Fold.read r) b).trans (f t).2)
  have mark {p : Dot} (b : T.Has (.inl p)) : Band r.toNat (paint r a (.inl p)) := by
    have e := (H.marks _).1 b
    simp only [Gnd] at e
    simp only [Band,paint,name,draw]
    omega
  refine ⟨T.map (paint r a) inj,⟨congrArg (paint r a) H.src,congrArg (paint r a) H.dst,
    mark (H.src ▸ T.begin_mem),mark (H.dst ▸ T.end_mem),?_,?_,?_,?_⟩⟩
  · intro z t
    obtain ⟨u,b,rfl⟩ := Trace.map_has.1 t
    exact draw_inside (f b).1
  · intro z t
    obtain ⟨u,b,rfl⟩ := Trace.map_has.1 t
    exact draw_family (by omega) (f b).1
  · intro z c j g
    unfold Band at j
    rw [family,ite_eq_left j] at g
    obtain ⟨p,b,e⟩ := h.lifts (z.1-r.toNat) z.2 (by omega) c.2 (by omega)
    apply Trace.map_has.2
    exact ⟨.inl p,(H.marks p).2 b,by simp only [paint,e,draw,Nat.add_sub_of_le j.1]⟩
  rintro _ _ ⟨i,j,hi,hj,b,rfl,rfl⟩
  have s : T.Step (T.f i) (T.f j) := ⟨i,j,hi,hj,b,rfl,rfl⟩
  apply draw_jump (f s.edge.left).1 (f s.edge.right).1
  have l := s.edge.left
  have k := s.edge.right
  have z := H.valid s
  generalize T.f i=u at l z ⊢
  generalize T.f j=v at k z ⊢
  cases u <;> cases v
  · exact False.elim z
  · exact Room.nearKey ((H.marks _).1 l) (H.keys k) z
  · exact near_symm (Room.nearKey ((H.marks _).1 k) (H.keys l) z)
  exact False.elim z

namespace Panel
variable {r n a b : Nat} {x y : Point}

theorem reverse (D : Panel r n a x y) : Panel r n a y x := by
  obtain ⟨T,H⟩ := D
  obtain ⟨Q,t,u,h,j⟩ := T.backwards
  exact ⟨Q,⟨t.trans H.dst,u.trans H.src,H.last,H.first,
    fun _ p => H.inside ((h _).1 p),fun _ p => H.side ((h _).1 p),
    fun z l k b => (h _).2 (H.marks z l k b),fun _ _ p => H.jumps ((j _ _).1 p)⟩⟩

def turn (r n : Nat) (rot : Bool) (p : Point) : Point :=
  (3*r-p.1,if rot then n-1-p.2 else p.2)

theorem reflect (D : Panel r n a x y) (rot : Bool)
    (family_bit : (3*r+(if rot then n-1 else 0)+a)%2=b) :
    Panel r n b (turn r n rot x) (turn r n rot y) := by
  obtain ⟨T,H⟩ := D
  let f := turn r n rot
  have inside {p} (h : OnBoard r n p) : OnBoard r n (f p) := by
    unfold OnBoard at h
    simp only [OnBoard,f,turn]; split <;> omega
  have flip {p} (h : OnBoard r n p) : f (f p)=p := by
    unfold OnBoard at h
    cases rot <;> simp [f,turn,Prod.ext_iff] <;> omega
  have band {p} (h : Band r p) : Band r (f p) := by
    unfold Band at h
    simp only [Band,f,turn]; omega
  have inj : ∀ ⦃u v⦄, T.Has u → T.Has v → f u=f v → u=v :=
    fun _ _ p q e => (flip (H.inside p)).symm.trans ((congrArg f e).trans (flip (H.inside q)))
  have colour {p} (h : OnBoard r n p) : family r (f p)=b ↔ family r p=a := by
    have u : a<2 := (H.side T.begin_mem) ▸ family_lt r T.first
    unfold OnBoard at h
    cases rot <;> simp only [family,f,turn,Bool.false_eq_true,↓reduceIte] at family_bit ⊢ <;>
      split <;> split <;> omega
  refine ⟨T.map f inj,⟨congrArg f H.src,congrArg f H.dst,band H.first,band H.last,?_,?_,?_,?_⟩⟩
  · intro z t
    obtain ⟨u,b,rfl⟩ := Trace.map_has.1 t
    exact inside (H.inside b)
  · intro z t
    obtain ⟨u,c,rfl⟩ := Trace.map_has.1 t
    exact (colour (H.inside c)).2 (H.side c)
  · intro z l k m
    have u := (colour (inside l)).1 ((congrArg (family r) (flip l)).trans m)
    exact Trace.map_has.2 ⟨_,H.marks _ (inside l) (band k) u,flip l⟩
  rintro _ _ ⟨i,j,hi,hj,d,rfl,rfl⟩
  have s : T.Step (T.f i) (T.f j) := ⟨i,j,hi,hj,d,rfl,rfl⟩
  have h := H.inside s.edge.left
  have k := H.inside s.edge.right
  have u := H.jumps s
  change Jump r (f (T.f i)) (f (T.f j))
  unfold OnBoard at h k
  unfold Jump Direct at u
  cases rot <;> simp only [Jump,Direct,f,turn,Bool.false_eq_true,↓reduceIte] <;> omega

end Panel
end Thin.Cord

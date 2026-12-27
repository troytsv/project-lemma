import NearLineMiddleFringeRailDrop
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem Rail.near (s : Size a c) (u : Rail a c r P) (b:1≤t) (v:t+1<r)
    (e:t%2=r%2) : Rail a c t (duo a c P (a+t) (a+t+1)) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.pos;have :=u.top
  exact u.lower s b (by omega) (.inl ⟨by omega,v⟩) (fun _=>e)
    (by intro;omega) (u.front _ (by omega) (by omega))

theorem Rail.back (s : Size a c) (u : Rail a c r P) (b:2≤t) (v:t<r)
    (e:t%2≠r%2) (q:P (3*a+(t-1))) : Rail a c t (duo a c P (a+t) (3*a+(t-1))) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.pos;have :=u.top
  exact u.lower s (by omega) v (.inr ⟨rfl,b⟩) (by intro;omega) (fun _=>e) q

theorem Rail.highDrop (s : Size a c) (u : Rail a c r P) (b:3*a≤x) (_v:x+1<3*a+r) :
    Rail a c r (duo a c P x (x+1)) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.pos;have :=u.top
  refine ⟨duoFrame u.toFrame (by omega) (by omega),u.pos,u.top,
    fun z f e=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.front _ f e),
    (fun p=>u.gap p.1.1),
    fun z f e=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.tail _ f e),
    (fun p=>u.blank p.1.1),
    fun z f e=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.high _ f e),
    ?_,?_,?_,(fun p=>u.d0 p.1.1),fun _ p=>u.roof _ p.1.1⟩
  · unfold above duo;rw [cPop (by omega) (by omega), cPop (by omega) (by omega)];exact u.count
  · unfold U duo;rw [cPop (by omega) (by omega), cPop (by omega) (by omega)];exact u.short
  intro z b d;rw [duoSame (by omega) (by omega) (by omega) (by omega)];exact u.row _ b d

theorem Tilt.trim (s : Size a c) (u : Tilt a c h r P) (b:1≤t) (v:t+1<r) (o:t%2=1)
    (g:t+4≤h) : Tilt a c h t (duo a c P (a+t) (a+t+1)) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.pos;have :=u.top;have :=u.low;have :=u.upper;have :=u.odd;have :=u.mode;have :=u.rh
  refine ⟨u.toRail.near s b v (by omega),u.low,u.upper,u.odd,o,.inr g,
    u.shifted.drop (by omega) (fun _ _ _=>duoBefore (by omega) (by omega)) (by omega),
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.guard,fun p=>u.stop p.1.1,
    u.aligned.byEq (by omega) (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega)),
    ?_,by intro;omega⟩
  rw [show min t (h-2)=t by omega]
  refine (u.block.sub (Nat.le_refl _) (by omega) rfl).byEq (by omega) ?_
  intro z j d;rw [duoEq];unfold D;exact and_iff_left (by omega)

theorem Tilt.drop (s : Size a c) (u : Tilt a c h r P) (b:3*a+1≤x)
    (v:x+1<3*a+min r (h-2)) (o:x%2=(3*a+1)%2) :
    Tilt a c h r (duo a c P x (x+1)) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.pos;have :=u.top;have :=u.low;have :=u.upper;have :=u.odd;have :=u.mode;have :=u.rh
  refine ⟨u.toRail.highDrop s (by omega) (by omega),u.low,u.upper,u.odd,u.mode,u.rh,
    u.shifted.byEq (by omega) (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega)),
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.guard,fun p=>u.stop p.1.1,
    u.aligned.byEq (by omega) (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega)),
    u.block.drop (by omega) (fun _ _ _=>duoBefore (by omega) (by omega)) o,?_⟩
  intro j
  exact ⟨(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.edge j).1,
    fun p=>(u.edge j).2 p.1.1⟩

theorem Still.drop (s : Size a c) (u : Still a c r P) (b:3*a+1≤x)
    (v:x+1<3*a+(r-1)) (o:x%2=(3*a+1)%2) :
    Still a c r (duo a c P x (x+1)) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.pos;have :=u.top;have :=u.even
  exact ⟨u.toRail.highDrop s (by omega) (by omega),u.even,
    u.aligned.byEq (by omega) (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega)),
    u.block.drop (by omega) (fun _ _ _=>duoBefore (by omega) (by omega)) o,fun p=>u.edge p.1.1⟩

end
end NearPass.Index

import EdgePassSwitch
namespace EdgePass
open Interval Rim
noncomputable section
variable {a c x y : Nat} {P : Board}

theorem plainJ (s : Size a c) (z : ∀ x, P x → plain a c x) : jCount a c P=0 := by
  have := s.width; have := s.offset
  apply pop0; intro y i j t; have h := z _ t; unfold plain at h; omega

theorem allN (s : Size a c) (d : Shut a c P) (p : P (a+c+1)) : N c P%2=0 := by
  have := s.width; have := s.offset; have := s.even
  unfold N; rw [popfull (by intro y i j; exact d y _ (.inl (by omega)) p (by unfold D; omega))]
  omega

theorem strips (s : Size a c) : Strips a c := by
  have := s.width; have := s.offset
  constructor
  · intro Q d f b n o t z
    exact one s ⟨d,f,fun _ p => .inl (b _ p),by rw [plainJ s b],n,o,t,z⟩
  · intro Q d f n o t z
    exact common s ⟨f.toFloor,d,fun _ p => .inl (f.rangeOK _ p),n,o,by rw [plainJ s f.rangeOK],.inl t,by omega⟩
  · intro Q d f n o t z
    exact common s ⟨f.toFloor,d,fun _ p => .inl (f.rangeOK _ p),n,o,by rw [plainJ s f.rangeOK],.inr t,by omega⟩
  · intro Q d f b k n o h z t j g
    exact six s ⟨⟨⟨f,d,n,o,h,z,t⟩,b,k⟩,j,g⟩
  intro Q d f b p o h z t j
  have e : fCount a c Q=0 := by
    apply pop0; intro y i k v
    have g := b y v; unfold plain Jay at g; omega
  exact switch s ⟨⟨f,d,allN s d p,o,h,z,t⟩,fun _ v =>
    (b _ v).imp_right (fun w => w.imp_right Or.inl),p,j,by rw [e]⟩

#print axioms strips
end
end EdgePass

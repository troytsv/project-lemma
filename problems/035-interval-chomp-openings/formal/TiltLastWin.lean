import TiltLastClear
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace Tilt
open UpperShelf
open Screen.Coast
variable {a c k m n r i j l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 4200000



theorem Rich.bridge (s : Bounds a c k m) (u : Rich a c k m j P)
    (_w : inside (4*a+k+1) (5*a-2) Q) (e : pop Q (4*a+k+1) (5*a-2)%2=0)
    (span : 4*a+k+1≤l) (wide : t≤5*a-2) (d : inside l t Q)
    (special : ∀ V, inside l t V → pop V (4*a+k+1) (5*a-2)%2=0 →
      ¬Loss a c off (cut a c (augment P V) (3*a-2))) :
    Loss a c off (augment P Q) := by
  have :=s.sum;have :=s.l;have :=s.w;have :=s.offset
  by_cases b : t<l
  · have q : augment P Q=P := by
      funext z;apply propext;exact or_iff_left (fun h=>by have :=d z h;omega)
    rw [q];exact u.bare s
  have count (V) (v : inside l t V) : pop V (4*a+k+1) (5*a-2)=pop V l t := by
    rw [Rim.popAdd _ span (by omega),Rim.popAdd _ (l:=l) (by omega : l≤t) wide,
      pop0 (l:=4*a+k+1) (fun z _ d h=>by have :=v z h;omega),
      pop0 (l:=t) (fun z d _ h=>by have :=v z h;omega),Nat.zero_add,Nat.add_zero]
  rw [count _ d] at e
  refine carry (fun x p=>by have :=u.cap _ p;omega) (by omega) d e ?_ (by omega)
  intro V v p x z
  by_cases b : x=3*a-2
  · rw [b];apply special V v;rw [count _ v];exact p
  by_cases g : ∃ z,4*a+k+1≤z ∧ z<5*a-2 ∧ ¬D a c x z
  · obtain ⟨y,t₀,t₁,r⟩:=u.clear s z b g
    exact clearing v (fun _ h d=>t₁ _ (by omega) (by omega)) t₀ r
  have eq : cut a c (augment P V) x=cut a c P x := by
    funext y;apply propext
    refine ⟨?_,fun h=>⟨.inl h.1,h.2⟩⟩
    rintro ⟨p,d⟩;rcases p with p|p
    · exact ⟨p,d⟩
    have := v _ p
    exact False.elim (g ⟨y,by omega,by omega,d⟩)
  rw [eq];exact fun h=>(recursion.mp (u.bare s)).2 ⟨x,z,h⟩

theorem Rich.direct (s : Bounds a c k m) (u : Rich a c k m j P)
    (w : inside (4*a+k+1) (5*a-2) Q) (e : pop Q (4*a+k+1) (5*a-2)%2=0)
    (last : Clear a c k P (3*a-2)) : Loss a c off (augment P Q) := by
  obtain ⟨y,p,b,v⟩:=last
  exact u.bridge s w e (by omega) (by omega) w
    (fun V k _=>clearing k (fun z l r=>b _ l (by omega)) p v)

theorem Rich.win (s : Bounds a c k m) (u : Rich a c k m j P)
    (w : inside (4*a+k+1) (5*a-2) Q) (e : pop Q (4*a+k+1) (5*a-2)%2=0)
    (co : ∀ x z, 3*a≤x → x<4*a → Q z → D a c x z → P x) :
    Loss a c off (augment P Q) := by
  have :=s.sum;have :=s.l;have :=s.w;have :=s.offset
  by_cases no : Loss a c off (poke a c m P)
  · exact u.direct s w e ⟨3*a+(m+1),⟨u.mid _ (by omega) (by omega),by unfold D;omega⟩,
      fun _ _ _=>.inr (by unfold D;omega),no⟩
  have light : P (4*a-3) := Classical.byContradiction (fun dark=>no (u.dark s dark))
  by_cases low : lo a P m%2=0
  · by_cases peak : Q (5*a-3)
    · have full (i) (b : 1≤i) (h : i≤m-2) : P (3*a+k+i) :=
        co _ _ (by omega) (by omega) peak (by unfold D;omega)
      obtain ⟨v,l,r,h,p,y⟩:=u.full s full low no
      have inside' : inside (4*a+k+v+1) (5*a-2) Q := by
        intro z g;have :=w z g
        refine ⟨?_,this.2⟩
        apply Nat.le_of_not_gt;intro d
        exact h (co _ _ (by omega) (by omega) g (by unfold D;omega))
      exact u.bridge s w e (by omega) (by omega) inside'
        (fun V k _ => clearing k (fun z b f=>.inr (by unfold D;omega)) p y)
    have inside' : inside (4*a+k+1) (5*a-3) Q := by
      intro z g;have :=w z g
      have h : z≠5*a-3 := by rintro rfl;exact peak g
      omega
    apply u.bridge s w e (by omega) (by omega) inside'
    intro V d ev f
    refine (recursion.mp f).2 ⟨4*a-3,⟨.inl light,by unfold D;omega⟩,?_⟩
    have eq : duo a c (augment P V) (3*a-2) (4*a-3)=augment (pick a c P) V := by
      funext z;apply propext
      refine ⟨?_,?_⟩
      · rintro ⟨⟨p,t⟩,g⟩;rcases p with p|p
        · exact .inl ⟨⟨p,t⟩,g⟩
        exact .inr p
      rintro (p|p)
      · exact ⟨⟨.inl p.1.1,p.1.2⟩,p.2⟩
      have :=d _ p
      exact ⟨⟨.inr p,by unfold D;omega⟩,by unfold D;omega⟩
    change Loss a c off (duo a c (augment P V) (3*a-2) (4*a-3))
    rw [eq]
    exact (u.pickUp s low light).carry s (u.last s low light no) (fun z f=>by have :=d z f;omega) ev
  exact u.direct s w e (u.odd s light low)
#print axioms Rich.win

end Tilt
end
end Screen.DuoPass.FifthHigh


module

public import Lemma028.SevenParity
public import Lemma028.SevenAssembly

@[expose] public section

/-! Connect the five root certificates to the actual seven integers. -/
namespace Seven
open Finset Reflection019 Balanced28 Route7 Route7.Book

private theorem broad {A : Finset ℤ} (bad : Bad A) (force : Pressure A) :
    ∃ r ∈ A, Shape (A.erase r) := by
  obtain ⟨a,b,x,y,c,d,h,_⟩ := demand force ∅ (by simp)
  let S := [a,b,x,y,c,d].toFinset
  have le : S.card ≤ 6 := List.toFinset_card_le _
  have outside : ∃ r ∈ A, r ∉ S := by
    by_contra! cover
    have := card_le_card (show A ⊆ S from fun _ hm => cover _ hm)
    have := bad.n
    omega
  obtain ⟨r,hr,out⟩ := outside
  have sub : A.erase r ⊆ A := erase_subset _ _
  have keep (i : ℤ) (hi : i ∈ A) (im : i ∈ S) : i ∈ A.erase r :=
    mem_erase.mpr ⟨fun e => out (e ▸ im),hi⟩
  refine ⟨r,hr,forms (a:=a) (b:=b) (u:=x) (v:=y) (c:=c) (d:=d)
    (by rw [card_erase_of_mem hr,bad.n])
    (fun _ ha _ hb _ hc => bad.ap _ (sub ha) _ (sub hb) _ (sub hc)) ?_⟩
  exact ⟨keep _ h.ha (by simp [S]),keep _ h.hb (by simp [S]),keep _ h.hu (by simp [S]),
    keep _ h.hv (by simp [S]),keep _ h.hc (by simp [S]),keep _ h.hd (by simp [S]),
    h.cd,h.au,h.first,h.second⟩

private theorem broad_impossible {A : Finset ℤ} (bad : Bad A) (force : Pressure A) : False := by
  obtain ⟨r,hr,z,t,x,y,_,shape⟩ := broad bad force
  have fill := insert_erase hr
  have go (T : Chart) (p : V) (hs : Safe (T,1)) (eq : labels T z p = A) : False := by
    apply hs z p
    · exact eq.symm ▸ bad
    · change Pressure (labels T z p)
      rwa [eq]
  rcases shape with e|e|e <;> rw [e] at fill
  · refine go R00.1 (t,x-z,y-z,r-z) safeR00 ?_
    rw [← fill]
    ext i
    simp [R00,labels,ev,dot]
    omega
  · refine go R01.1 (t,x-z,y-z,r-z) safeR01 ?_
    rw [← fill]
    ext i
    simp [R01,labels,ev,dot]
    omega
  · refine go R02.1 (t,x-z,y-z,r-z) safeR02 ?_
    rw [← fill]
    ext i
    simp [R02,labels,ev,dot]
    omega

private theorem cover_from_full {A : Finset ℤ} {u v : ℤ} {B : List ℤ}
    (hu : Full A u v) (hv : Full A v u) (he : B.toFinset = A \ {u,v}) :
    Covered (u::v::B) := by
  have keep (x : ℤ) : x ∈ B ↔ x ∈ A ∧ x≠u ∧ x≠v := by
    rw [← List.mem_toFinset,he]
    simp
  intro c hc
  rw [calls] at hc
  rcases List.mem_append.mp hc with h|h
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    obtain ⟨xa,xu,xv⟩ := (keep x).mp hx
    obtain ⟨a,ha,au,b,hb,bu,bv,e⟩ := hu _ xa xu xv
    refine ⟨a,?_,b,(keep b).mpr ⟨hb,bu,bv⟩,e⟩
    exact List.mem_cons.mpr (or_iff_not_imp_left.mpr fun ne => (keep a).mpr ⟨ha,au,ne⟩)
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    obtain ⟨xa,xu,xv⟩ := (keep x).mp hx
    obtain ⟨a,ha,av,b,hb,bv,bu,e⟩ := hv _ xa xv xu
    refine ⟨a,?_,b,(keep b).mpr ⟨hb,bu,bv⟩,e⟩
    exact List.mem_cons.mpr (or_iff_not_imp_left.mpr fun ne => (keep a).mpr ⟨ha,ne,av⟩)

private theorem thin_impossible {A : Finset ℤ} (bad : Bad A) (pair : PairCase A) : False := by
  obtain ⟨u,hu,v,hv,_,fu,fv,d,hd,shape⟩ := pair
  have go (T : Chart) (mode : ℕ) (z : ℤ) (p : V) (B : List ℤ)
      (hs : Safe (T,mode)) (hm : 1 < mode) (he : B.toFinset = A \ {u,v})
      (eq : T.map (ev z p)=u::v::B) : False := by
    have seteq : labels T z p = A := by
      rw [labels,eq,List.toFinset_cons,List.toFinset_cons,he]
      ext x
      simp only [mem_insert,mem_sdiff,mem_singleton]
      grind
    apply hs z p
    · exact seteq.symm ▸ bad
    · change need mode (T.map (ev z p))
      rw [eq]
      simpa [need,show mode≠0 by omega,show mode≠1 by omega] using cover_from_full fu fv he
  rcases shape with ⟨a,b,w,hb⟩|⟨x,y,w,hb⟩
  · refine go R03.1 2 a (d,b-a,u-a,w-a) [a,a+d,b,b+d,w] safeR03 (by decide)
      (by rw [hb]; simp) ?_
    simp [R03,ev,dot]
    omega
  · refine go R04.1 3 (u-d) (d,x-(u-d),y-(u-d),w-(u-d)) [u-d,v+d,x,y,w] safeR04 (by decide)
      (by rw [hb]; simp) ?_
    simp [R04,ev,dot]
    omega

theorem physical {A : Finset ℤ} : ¬Bad A := by
  intro h
  exact (parity h).elim (broad_impossible h) (thin_impossible h)

end Seven

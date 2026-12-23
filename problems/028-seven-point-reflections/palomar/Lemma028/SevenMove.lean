module

public import Lemma028.SevenCalls
public import Lemma028.SevenCert

@[expose] public section

namespace Route7
open Seven Finset Reflection019

theorem projected {r p : V} (h : dot p r = 0) (x : V) :
    dot p (proj r x) = pick r r * dot p x := by
  simp [proj,h]

theorem propagate {r p : V} (ne : r ≠ O) (h : dot p r = 0) {x : V}
    (e : proj r x = O) : dot p x = 0 := by
  have nz : pick r r ≠ 0 := by
    unfold pick
    simp [O,Prod.ext_iff] at ne
    split_ifs <;> simp_all
  have eq := projected h x
  rw [e,show dot p O = 0 by simp [dot,O]] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left nz

private theorem move {S D : Region} {m : Link} {t : ℤ} {p : V}
    (ok : covers S D m = true) (child : Safe D) (bad : Bad (labels S.1 t p))
    (req : need S.2 (S.1.map (ev t p))) (h : dot p m.axis=0) : False := by
  let k := m.den * pick m.axis m.axis
  let v : V := (dot p m.a,dot p m.b,dot p m.c,0)
  let w := k*t + dot p m.origin
  simp only [covers,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,List.all_eq_true,
    List.contains_iff_mem,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨nd,np⟩,len⟩,maps⟩,md⟩ := ok
  have hk : k ≠ 0 := mul_ne_zero nd np
  have left : (S.1.map (ev t p)).map (affine 0 k) =
      (S.1.map (src m)).map (ev (k*t) p) := by
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply,ev,src,affine,dot_times,projected h,k]
    ring
  have right : (D.1.map (dst m)).map (ev (k*t) p) = D.1.map (ev w v) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply,ev,dst,dot_plus,dot_times,w,v]
    unfold dot
    ring
  have sub : (labels S.1 t p).image (affine 0 k) ⊆ labels D.1 w v := by
    intro x hx
    have hx' : x ∈ (S.1.map (ev t p)).map (affine 0 k) := by
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact List.mem_map_of_mem (List.mem_toFinset.mp hy)
    rw [left] at hx'
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx'
    apply List.mem_toFinset.mpr
    rw [← right]
    exact List.mem_map_of_mem (maps u hu)
  have bad' := bad.scale 0 hk
  have eq : (labels S.1 t p).image (affine 0 k) = labels D.1 w v := by
    apply eq_of_subset_of_card_le sub
    rw [bad'.n]
    exact (List.toFinset_card_le _).trans (by rw [List.length_map,len])
  rw [eq] at bad'
  apply child w v bad'
  rcases md with (m0|⟨m1,n1⟩)|⟨⟨mh,nh⟩,he⟩
  · simp [need,m0]
  · have hp : Pressure (labels S.1 t p) := by simpa [need,n1,labels] using req
    have hp' := hp.scale 0 hk
    rw [eq] at hp'
    simpa [need,m1,labels] using hp'
  · have hs : Covered (S.1.map (ev t p)) := by
      simpa [need,show S.2≠0 by omega,show S.2≠1 by omega] using req
    have hs' := hs.image k
    rw [left,he,right] at hs'
    simpa [need,show D.2≠0 by omega,show D.2≠1 by omega] using hs'

theorem useLink {S : Region} {next : List Region} {m : Link} {t : ℤ} {p : V}
    (ok : linkOK S next m = true) (all : ∀ D ∈ next, Safe D)
    (bad : Bad (labels S.1 t p)) (req : need S.2 (S.1.map (ev t p))) (h : dot p m.axis=0) :
    False := by
  cases e : next[m.child]? with
  | none => simp [linkOK,e] at ok
  | some D =>
    have v : covers S D m = true := by simpa [linkOK,e] using ok
    exact move v (all _ (List.mem_of_getElem? e)) bad req h

end Route7

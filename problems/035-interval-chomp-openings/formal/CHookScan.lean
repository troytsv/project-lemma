import CHookSlots
namespace Current.Hook
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}
open Watch Bell

structure Scan (a p i : Nat) (l : List Tile) : Prop where
  order : List.Pairwise (connected (D a (p+4))) l
  rank : ∀ t∈l, t.d.site=true → ∃ r, Spot a p r t ∧ i≤r

variable {l : List Tile} {t : Tile}

theorem Scan.step (lo : 4≤p) (wide : 4*p+14≤a) (z : Spot a p i t)
    (e : i<j) (h : Scan a p j l) : Scan a p i (t::l) := by
  constructor
  · refine List.pairwise_cons.mpr ⟨?_,h.order⟩
    intro u r b v
    obtain ⟨_,q,s⟩ := h.rank _ r v
    exact sorted lo wide z q (by omega) b v
  intro s f b
  rcases List.mem_cons.mp f with rfl|w
  · exact ⟨_,z,Nat.le_refl _⟩
  obtain ⟨_,q,k⟩ := h.rank _ w b
  exact ⟨_,q,by omega⟩

theorem Scan.skip (h : Scan a p i l) : Scan a p i (⟨v,branch,z⟩::l) := by
  constructor
  · exact List.pairwise_cons.mpr ⟨by simp [connected,branch],h.order⟩
  intro s f b
  rcases List.mem_cons.mp f with rfl|w
  · contradiction
  exact h.rank _ w b

theorem empty : Scan a p i [] := ⟨by simp,by simp⟩
theorem Scan.colStep {t₀ t₁ t₂ t₃} (lo : 4≤p) (wide : 4*p+14≤a) (u : i+1<p)
    (h : Scan a p (11+4*(i+1)) l) :
    Scan a p (11+4*i) (col a p i t₀ t₁ t₂ t₃++l) := by
  have b : i<p := by omega
  exact step lo wide (.X b) (by omega) <| step lo wide (.W b) (by omega) <|
    step lo wide (.E u) (by omega) <| step lo wide (.R b) (by omega) h

theorem Scan.lead (lo : 4≤p) (wide : 4*p+14≤a) (h : Scan a p 11 l) :
    Scan a p 0 (init a p++l) := by
  exact step lo wide .Q (by decide) <| step lo wide .S (by decide) <|
    step lo wide .O (by decide) <| step lo wide .D (by decide) <|
    step lo wide .H (by decide) <| step lo wide .K (by decide) <|
    step lo wide (.W0 (i:=0) (by decide)) (by decide) <|
    step lo wide (.W0 (i:=1) (by decide)) (by decide) <|
    step lo wide (.W0 (i:=2) (by decide)) (by decide) <|
    step lo wide .E0 (by decide) <| step lo wide .R0 (by decide) h

theorem tailScan (lo : 4≤p) (wide : 4*p+14≤a) (q : i+1=p) :
    Scan a p (11+4*i) (tail a p i) := by
  have b : i<p := by omega
  exact Scan.step lo wide (.X b) (by omega) <|
    Scan.step lo wide (.W b) (by omega) <|
    Scan.step lo wide (.R b) (by omega) <| Scan.step lo wide .I (by omega) <|
    Scan.step lo wide .J (by omega) (empty (i:=13+4*p))

theorem restScan (lo : 4≤p) (wide : 4*p+14≤a) (q : i+2*n+1=p) :
    Scan a p (11+4*i) (rest a p i n) := by
  induction n generalizing i with
  | zero =>
    rw [rest]
    exact (tailScan lo wide (by omega)).skip
  | succ n ih =>
    rw [rest]
    apply Scan.skip
    have t := ih (i:=i+2) (by omega)
    unfold block
    split <;> try split
    all_goals
      rw [List.append_assoc]
      exact Scan.colStep lo wide (by omega) <| Scan.colStep lo wide (by omega) t

theorem scanWord (q : p=4+2*n) (wide : 4*p+14≤a) : Scan a p 0 (word a p n) := by
  have lo : 4≤p := by omega
  simp only [word,first,List.append_assoc]
  exact Scan.lead lo wide <| Scan.colStep (i:=0) lo wide (by omega) <|
    Scan.colStep (i:=1) lo wide (by omega) <| Scan.colStep (i:=2) lo wide (by omega) <|
    restScan (i:=3) lo wide (by omega)
#print axioms scanWord

end
end Current.Hook

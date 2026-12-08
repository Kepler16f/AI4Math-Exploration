import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Basic
import Std.Tactic

namespace FriedmanL5
abbrev Cell := Nat × Nat
abbrev Tile := Finset Cell

def offsets (k : Fin 8) : Tile :=
  match k.val with
  | 0 => {(0,0),(0,1),(0,2),(0,3),(1,0)}
  | 1 => {(0,0),(0,1),(0,2),(0,3),(1,3)}
  | 2 => {(1,0),(1,1),(1,2),(1,3),(0,0)}
  | 3 => {(1,0),(1,1),(1,2),(1,3),(0,3)}
  | 4 => {(0,0),(1,0),(2,0),(3,0),(0,1)}
  | 5 => {(0,0),(1,0),(2,0),(3,0),(3,1)}
  | 6 => {(0,1),(1,1),(2,1),(3,1),(0,0)}
  | _ => {(0,1),(1,1),(2,1),(3,1),(3,0)}

def translate (t : Tile) (xy : Cell) : Tile :=
  t.image (fun p => (p.1+xy.1,p.2+xy.2))

def IsL5 (t : Tile) : Prop := ∃ (k : Fin 8) (xy : Cell), t = translate (offsets k) xy

def inside (w h : Nat) (p : Cell) : Prop := p.1 < w ∧ p.2 < h
instance (w h : Nat) (p : Cell) : Decidable (inside w h p) := by unfold inside; infer_instance

def side (p q : Cell) : Prop :=
  (p.1=q.1 ∧ (p.2+1=q.2 ∨ q.2+1=p.2)) ∨
  (p.2=q.2 ∧ (p.1+1=q.1 ∨ q.1+1=p.1))

theorem offset_bound : ∀ (k : Fin 8), ∀ p ∈ offsets k, inside 4 4 p := by decide

theorem offset_card : ∀ k : Fin 8, (offsets k).card = 5 := by decide

theorem tile_card {t : Tile} (h : IsL5 t) : t.card = 5 := by
  obtain ⟨k,xy,rfl⟩ := h
  rw [translate,Finset.card_image_of_injective]
  · exact offset_card k
  · intro a b he
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    apply Prod.ext <;> simp at * <;> omega

theorem tile_span {t : Tile} (ht : IsL5 t) {p q : Cell}
    (hp : p ∈ t) (hq : q ∈ t) : q.1 ≤ p.1+3 ∧ q.2 ≤ p.2+3 := by
  obtain ⟨k,xy,rfl⟩ := ht
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hq
  have hA := offset_bound k a ha
  have hB := offset_bound k b hb
  simp [inside] at *
  omega

theorem side_span {p q : Cell} (h : side p q) : q.1 ≤ p.1+1 ∧ q.2 ≤ p.2+1 := by
  unfold side at h
  omega

-- Includes the placement, its side halo, and any other L5 placement
-- sharing that halo, all on their original lattice coordinates.
theorem clip_selected {w h c d : Nat} {t : Tile}
    (ht : IsL5 t) (hfit : ∀ x ∈ t, inside w h x)
    (hwin : ∃ x ∈ t, inside c d x) :
    ∀ q ∈ t, inside (min w (c+7)) (min h (d+7)) q := by
  obtain ⟨p,hp,hP⟩ := hwin
  intro q hq
  have hA := tile_span ht hp hq
  have hB := hfit q hq
  simp [inside,Nat.lt_min] at *
  omega

theorem clip_halo {w h c d : Nat} {t : Tile}
    (ht : IsL5 t) (hwin : ∃ x ∈ t, inside c d x)
    {p r : Cell} (hp : p ∈ t) (hr : inside w h r) (hpr : side p r) :
    inside (min w (c+7)) (min h (d+7)) r := by
  obtain ⟨z,hz,hZ⟩ := hwin
  have hA := tile_span ht hz hp
  have hB := side_span hpr
  simp [inside,Nat.lt_min] at *
  omega

theorem clip_future_neighbor {w h c d : Nat} {t u : Tile}
    (ht : IsL5 t) (hu : IsL5 u) (hwin : ∃ x ∈ t, inside c d x)
    (hfit : ∀ x ∈ u, inside w h x)
    {p r : Cell} (hp : p ∈ t) (hr : r ∈ u) (hpr : side p r) :
    ∀ q ∈ u, inside (min w (c+7)) (min h (d+7)) q := by
  obtain ⟨z,hz,hZ⟩ := hwin
  intro q hq
  have hA := tile_span ht hz hp
  have hB := side_span hpr
  have hC := tile_span hu hr hq
  have hD := hfit q hq
  simp [inside,Nat.lt_min] at *
  omega

def candidates (w h : Nat) : Finset Tile :=
  (((Finset.range w ×ˢ Finset.range h) ×ˢ (Finset.univ : Finset (Fin 8))).image
    (fun x => translate (offsets x.2) x.1)).filter
      (fun t => ∀ q ∈ t, inside w h q)

theorem candidate_complete {w h : Nat} {t : Tile} (ht : IsL5 t)
    (hfit : ∀ q ∈ t, inside w h q) : t ∈ candidates w h := by
  obtain ⟨k,xy,rfl⟩ := ht
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(xy,k),?_,rfl⟩,hfit⟩
  simp only [Finset.mem_product,Finset.mem_univ,and_true,Finset.mem_range]
  have hex : 0 < (offsets k).card := by rw [offset_card]; decide
  obtain ⟨z,hz⟩ := Finset.card_pos.mp hex
  have hs := hfit (z.1+xy.1,z.2+xy.2) (Finset.mem_image.mpr ⟨z,hz,rfl⟩)
  unfold inside at hs
  simp at hs
  omega

theorem future_neighbor_listed {w h c d : Nat} {t u : Tile}
    (ht : IsL5 t) (hu : IsL5 u) (hwin : ∃ x ∈ t, inside c d x)
    (hfit : ∀ x ∈ u, inside w h x)
    {p r : Cell} (hp : p ∈ t) (hr : r ∈ u) (hpr : side p r) :
    u ∈ candidates (min w (c+7)) (min h (d+7)) :=
  candidate_complete hu (clip_future_neighbor ht hu hwin hfit hp hr hpr)

def contact (t u : Tile) : Prop := t ≠ u ∧ ∃ p ∈ t, ∃ q ∈ u, side p q
instance (p q : Cell) : Decidable (side p q) := by unfold side; infer_instance
instance (t u : Tile) : Decidable (contact t u) := by unfold contact; infer_instance

def openHalo (t : Tile) (K : Finset Tile) (R : Finset Cell) : Finset Cell :=
  R.filter (fun q => q ∉ t ∧ (∃ p ∈ t, side p q) ∧ q ∉ K.biUnion id)

def future (t : Tile) (K D : Finset Tile) : Finset Tile :=
  D.filter (fun u => u ∉ K ∧ contact t u)

def mask (X t : Tile) : Tile := X ∩ t

theorem mask_cover {R : Finset Cell} {D K : Finset Tile} {t : Tile}
    (hcover : ∀ q ∈ R, ∃ u ∈ D, q ∈ u) :
    ∀ q ∈ openHalo t K R, ∃ u ∈ future t K D, q ∈ mask (openHalo t K R) u := by
  intro q hq
  obtain ⟨hqR,hn,⟨p,hp,hpS⟩,hx⟩ := Finset.mem_filter.mp hq
  obtain ⟨u,hu,hqU⟩ := hcover q hqR
  refine ⟨u,Finset.mem_filter.mpr ⟨hu,?_,?_,p,hp,q,hqU,hpS⟩,
    Finset.mem_inter.mpr ⟨hq,hqU⟩⟩
  · intro hmem
    exact hx (Finset.mem_biUnion.mpr ⟨u,hmem,hqU⟩)
  · intro he
    exact hn (he.symm ▸ hqU)

theorem mask_nonempty {R : Finset Cell} {D K : Finset Tile} {t u : Tile}
    (hfit : ∀ b ∈ D, b ⊆ R)
    (hdisj : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → Disjoint a b)
    (hKD : K ⊆ D) (ht : t ∈ D)
    (hu : u ∈ future t K D) :
    (mask (openHalo t K R) u).Nonempty := by
  obtain ⟨huD,huK,hne,p,hpt,q,hqu,hpq⟩ := Finset.mem_filter.mp hu
  refine ⟨q,Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
    ⟨hfit u huD hqu,?_,⟨p,hpt,hpq⟩,?_⟩,hqu⟩⟩
  · exact fun hqt => (Finset.disjoint_left.mp (hdisj t ht u huD hne) hqt) hqu
  · intro hx
    obtain ⟨v,hv,hqv⟩ := Finset.mem_biUnion.mp hx
    have hvu : v ≠ u := fun h => huK (h ▸ hv)
    exact (Finset.disjoint_left.mp (hdisj v (hKD hv) u huD hvu) hqv) hqu

theorem masks_disjoint {R : Finset Cell} {D K : Finset Tile} {t a b : Tile}
    (hdisj : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → Disjoint a b)
    (ha : a ∈ future t K D) (hb : b ∈ future t K D) (hne : a ≠ b) :
    Disjoint (mask (openHalo t K R) a) (mask (openHalo t K R) b) := by
  refine Finset.disjoint_left.mpr ?_
  intro q hqA hqB
  exact Finset.disjoint_left.mp (hdisj a (Finset.mem_filter.mp ha).1
    b (Finset.mem_filter.mp hb).1 hne) (Finset.mem_inter.mp hqA).2 (Finset.mem_inter.mp hqB).2

#print axioms FriedmanL5.future_neighbor_listed
#print axioms FriedmanL5.mask_cover
#print axioms FriedmanL5.mask_nonempty
#print axioms FriedmanL5.masks_disjoint

/-- Relational form of the mask-count DP. At a nonempty mask of cells one
may choose *any* pivot cell: a partition has a block containing that pivot. -/
def MaskReach (A : Finset Tile) (X : Tile) : Nat → Prop
  | 0 => X = ∅
  | n+1 => X.Nonempty ∧
      (∀ p ∈ X, ∃ S ∈ A, p ∈ S ∧ S ⊆ X ∧ MaskReach A (X \ S) n)

theorem reachable_of_partition (A M : Finset Tile) (X : Tile)
    (ha : M ⊆ A)
    (hcov : ∀ p, p ∈ X ↔ ∃ S ∈ M, p ∈ S)
    (hne : ∀ S ∈ M, S.Nonempty)
    (hd : ∀ S ∈ M, ∀ U ∈ M, S ≠ U → Disjoint S U) :
    MaskReach A X M.card := by
  induction M using Finset.strongInductionOn generalizing X
  rename_i M ih
  by_cases hM : M.Nonempty
  · obtain ⟨S,hS⟩ := hM
    obtain ⟨p,hp⟩ := hne S hS
    have hX : X.Nonempty := ⟨p,(hcov p).2 ⟨S,hS,hp⟩⟩
    let k := M.card-1
    have hk : k+1 = M.card := by
      have hc := Finset.card_pos.mpr ⟨S,hS⟩
      simp [k]; omega
    rw [← hk]
    refine ⟨hX, ?_⟩
    intro q hq
    obtain ⟨U,hU,hqU⟩ := (hcov q).1 hq
    refine ⟨U,ha hU,hqU,fun r hr => (hcov r).2 ⟨U,hU,hr⟩,?_⟩
    have hk' : (M.erase U).card = k := by
      have hc := Finset.card_erase_add_one hU
      simp [k]; omega
    rw [← hk']
    apply ih (M.erase U) (Finset.erase_ssubset hU) (X \ U)
    · exact fun _ hs => ha (Finset.mem_erase.mp hs).2
    · intro r
      constructor
      · intro hr
        obtain ⟨hrX,hrU⟩ := Finset.mem_sdiff.mp hr
        obtain ⟨V,hV,hrV⟩ := (hcov r).1 hrX
        have hVU : V ≠ U := fun he => hrU (he ▸ hrV)
        exact ⟨V,Finset.mem_erase.mpr ⟨hVU,hV⟩,hrV⟩
      · rintro ⟨V,hV,hrV⟩
        obtain ⟨hVU,hVM⟩ := Finset.mem_erase.mp hV
        exact Finset.mem_sdiff.mpr ⟨(hcov r).2 ⟨V,hVM,hrV⟩,
          Finset.disjoint_left.mp (hd V hVM U hU hVU) hrV⟩
    · exact fun _ hs => hne _ (Finset.mem_erase.mp hs).2
    · exact fun _ hs _ ht hh => hd _ (Finset.mem_erase.mp hs).2 _ (Finset.mem_erase.mp ht).2 hh
  · have he := Finset.not_nonempty_iff_eq_empty.mp hM
    subst M
    have hX : X = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨p,hp⟩
      simpa using (hcov p).1 hp
    subst X
    rfl

theorem future_masks_reachable (R : Finset Cell) (D K A : Finset Tile) (t : Tile)
    (hcover : ∀ q ∈ R, ∃ u ∈ D, q ∈ u)
    (hfit : ∀ b ∈ D, b ⊆ R)
    (hdisj : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → Disjoint a b)
    (hKD : K ⊆ D) (ht : t ∈ D)
    (hAvail : ∀ u ∈ future t K D, mask (openHalo t K R) u ∈ A) :
    MaskReach A (openHalo t K R) (future t K D).card := by
  let X := openHalo t K R
  let F := future t K D
  let M := F.image (mask X)
  have hcard : M.card = F.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb he
    have ha' : a ∈ F := ha
    have hb' : b ∈ F := hb
    by_contra hne
    obtain ⟨p,hp⟩ := mask_nonempty hfit hdisj hKD ht ha'
    exact (Finset.disjoint_left.mp (masks_disjoint hdisj ha' hb' hne) hp) (he ▸ hp)
  rw [← show M.card = (future t K D).card from hcard]
  apply reachable_of_partition
  · intro s hs
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hs
    exact hAvail u hu
  · intro p
    constructor
    · intro hp
      obtain ⟨u,hu,hpu⟩ := mask_cover hcover p hp
      exact ⟨mask X u,Finset.mem_image.mpr ⟨u,hu,rfl⟩,hpu⟩
    · rintro ⟨s,hs,hps⟩
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hs
      exact (Finset.mem_inter.mp hps).1
  · intro s hs
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hs
    exact mask_nonempty hfit hdisj hKD ht hu
  · intro s hs v hv hne
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv
    exact masks_disjoint hdisj hu hz (fun he => hne (congrArg (mask X) he))

#print axioms FriedmanL5.future_masks_reachable

end FriedmanL5

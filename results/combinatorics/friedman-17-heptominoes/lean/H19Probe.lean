import H19Parity

namespace F17.H19Probe
open Friedman17.Witness

def placements (F P : Shape) (p0 : Point) : Finset Shape :=
  ((Finset.univ : Finset Orient).biUnion fun a =>
    F.image fun x => act a (delta x (rot a p0)) P).filter (· ⊆ F)

theorem sub_add_back (t p : Point) : delta (shift t p) p = t := by
  apply Prod.ext <;> simp [delta,shift]

theorem mem_placements {F P Q : Shape} {p0 : Point} (hp : p0 ∈ P) :
    Q ∈ placements F P p0 ↔ Q ⊆ F ∧ Congruent P Q := by
  constructor
  · intro h
    obtain ⟨h,hq⟩ := Finset.mem_filter.mp h
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp h
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨hq,⟨a,delta x (rot a p0),rfl⟩⟩
  · rintro ⟨hsub,a,t,rfl⟩
    have hx : shift t (rot a p0) ∈ F := hsub (Finset.mem_image_of_mem _ hp)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _, Finset.mem_image.mpr ?_⟩,hsub⟩
    exact ⟨shift t (rot a p0),hx,by rw [sub_add_back]⟩

def fastAtLeast (F P : Shape) (p0 : Point) (k : ℕ) : Bool :=
  tryPack k (placements F P p0)

theorem fastAtLeast_iff {F P : Shape} {p0 : Point} {k : ℕ} (hp : p0 ∈ P) :
    fastAtLeast F P p0 k = true ↔ AtLeast F P k := by
  rw [fastAtLeast,tryPack_iff]
  constructor
  · rintro ⟨S,hS,hcard,hdis⟩
    exact ⟨S,hcard,hdis,fun Q hQ => (mem_placements hp).mp (hS hQ)⟩
  · rintro ⟨S,hcard,hdis,hS⟩
    exact ⟨S,fun Q hQ => (mem_placements hp).mpr (hS Q hQ),hcard,hdis⟩

theorem count_two_of_area_le_nineteen {F P : Shape} {k : ℕ}
    (h : Distinguishing F P k) (hk : 0 < k) (hp : P.card = 7) (hF : F.card ≤ 19) :
    k = 2 := by
  have hb := Friedman17.HepWitness.heptomino_lower_bound h hk hp
  omega

theorem donor_has_three {F P Q : Shape} {k : ℕ}
    (h : Distinguishing F P k) (hk : 0 < k) (hp : P.card = 7)
    (hs : Q ⊆ P) (hc : Connected Q) (h6 : Q.card = 6) :
    AtLeast F Q 3 := by
  have hl := H19Parity.lower_model h hk
  obtain ⟨u,hu,ham⟩ := Lower.deletion_packs_more hl hs
    ((Bridge.connected_as_paths Q).mp hc) (by omega) (by omega)
  have h2 := (Friedman17.HepWitness.heptomino_lower_bound h hk hp).1
  exact (Bridge.atleast_equiv (connected_nonempty hc)).mpr (Bridge.packs_mono (by omega) ham.1)

theorem exactFast_iff {F P : Shape} {p0 : Point} {k : ℕ} (hp : p0 ∈ P) :
    (fastAtLeast F P p0 k && !fastAtLeast F P p0 (k+1)) = true ↔ ExactPack F P k := by
  rw [Bool.and_eq_true, fastAtLeast_iff hp]
  cases h : fastAtLeast F P p0 (k+1) with
  | false =>
    have hn : ¬ AtLeast F P (k+1) := fun ha => by
      simpa [h] using (fastAtLeast_iff hp).mpr ha
    simp [ExactPack,hn]
  | true =>
    have hy := (fastAtLeast_iff hp).mp h
    simp [ExactPack,hy]

#print axioms fastAtLeast_iff
#print axioms donor_has_three

end F17.H19Probe

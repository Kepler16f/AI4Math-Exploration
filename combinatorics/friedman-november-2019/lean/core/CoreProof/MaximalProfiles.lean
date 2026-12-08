import CoreProof.ProfileAccounting
import Mathlib.Data.Finset.Max

namespace Friedman2019

/-- The finite vertex-set consequences of laminar Jordan profile disks.
This structure does not assert or check that the sets arose from a plane map. -/
structure LaminarProfiles (V I : Type*) [DecidableEq V] [DecidableEq I] where
  active : Finset I
  inside : I → Finset V
  ends : I → Finset V
  ends_size : ∀ i ∈ active, (ends i).card = 2
  ends_injective : (active : Set I).InjOn ends
  self_separated : ∀ i ∈ active, Disjoint (inside i) (ends i)
  laminar : ∀ i ∈ active, ∀ j ∈ active, i ≠ j →
      (Disjoint (inside i) (inside j ∪ ends j) ∧
        Disjoint (inside j) (inside i ∪ ends i)) ∨
      inside i ∪ ends i ⊂ inside j ∪ ends j ∨
      inside j ∪ ends j ⊂ inside i ∪ ends i

namespace LaminarProfiles

variable {V I : Type*} [DecidableEq V] [DecidableEq I] (L : LaminarProfiles V I)

def closed (i : I) : Finset V := L.inside i ∪ L.ends i

noncomputable def maximal : Finset I := by
  classical
  exact L.active.filter (fun i => ∀ j ∈ L.active, ¬ L.closed i ⊂ L.closed j)

theorem mem_maximal {i : I} :
    i ∈ L.maximal ↔ i ∈ L.active ∧ ∀ j ∈ L.active, ¬ L.closed i ⊂ L.closed j := by
  classical
  simp [maximal]

theorem max_separated {i j : I} (hi : i ∈ L.maximal) (hj : j ∈ L.maximal)
    (hij : i ≠ j) :
    Disjoint (L.inside i) (L.closed j) ∧ Disjoint (L.inside j) (L.closed i) := by
  obtain ⟨hia, him⟩ := L.mem_maximal.1 hi
  obtain ⟨hja, hjm⟩ := L.mem_maximal.1 hj
  rcases L.laminar i hia j hja hij with hsep | hsub | hsub
  · exact hsep
  · exact False.elim (him j hja hsub)
  · exact False.elim (hjm i hia hsub)

theorem contained_in_maximal {i : I} (hi : i ∈ L.active) :
    ∃ j ∈ L.maximal, L.closed i ⊆ L.closed j := by
  classical
  let r := L.active.filter (fun j => L.closed i ⊆ L.closed j)
  have hr : r.Nonempty := ⟨i,Finset.mem_filter.2 ⟨hi,fun _ hv => hv⟩⟩
  obtain ⟨j,hjr,hmax⟩ := Finset.exists_max_image r (fun j => (L.closed j).card) hr
  obtain ⟨hja,hij⟩ := Finset.mem_filter.1 hjr
  refine ⟨j,L.mem_maximal.2 ⟨hja,?_⟩,hij⟩
  intro k hka hjk
  have hkr : k ∈ r := Finset.mem_filter.2 ⟨hka, fun v hv => (Finset.ssubset_iff_subset_ne.1 hjk).1 (hij hv)⟩
  exact (not_lt_of_ge (hmax k hkr)) (Finset.card_lt_card hjk)

theorem nested_end_removed {i j : I} (hi : i ∈ L.active) (hj : j ∈ L.active)
    (hij : i ≠ j) (hsub : L.closed i ⊆ L.closed j) :
    ∃ v ∈ L.ends i, v ∈ L.inside j := by
  classical
  have hends : ¬ L.ends i ⊆ L.ends j := by
    intro h
    have heq : L.ends i = L.ends j := Finset.eq_of_subset_of_card_le h (by
      rw [L.ends_size i hi,L.ends_size j hj])
    exact hij (L.ends_injective hi hj heq)
  have hx : ∃ v ∈ L.ends i, v ∉ L.ends j := by
    by_contra hnone
    apply hends
    intro v hv
    by_contra h'
    exact hnone ⟨v,hv,h'⟩
  obtain ⟨v,hvi,hvj⟩ := hx
  refine ⟨v,hvi,?_⟩
  exact (Finset.mem_union.1 (hsub (Finset.mem_union_right _ hvi))).resolve_right hvj

noncomputable def core (vertices : Finset V) : Finset V :=
  vertices \ L.maximal.biUnion L.inside

/-- A pair from any nonmaximal disk loses at least one endpoint.
Thus any pair still carrying parallel arcs is one of the maximal pairs
whose multiple arcs are collapsed explicitly. -/
theorem surviving_endpoints_force_maximal (vertices : Finset V)
    {i : I} (hi : i ∈ L.active) (hs : L.ends i ⊆ L.core vertices) : i ∈ L.maximal := by
  obtain ⟨j,hjm,hsub⟩ := L.contained_in_maximal hi
  by_cases hij : i = j
  · exact hij ▸ hjm
  · obtain ⟨v,hvi,hvj⟩ := L.nested_end_removed hi (L.mem_maximal.1 hjm).1 hij hsub
    exact False.elim ((Finset.mem_sdiff.1 (hs hvi)).2 (Finset.mem_biUnion.2 ⟨j,hjm,hvj⟩))

theorem maximal_endpoints_survive {vertices : Finset V}
    (hwithin : ∀ i ∈ L.active, L.closed i ⊆ vertices)
    {i : I} (hi : i ∈ L.maximal) : L.ends i ⊆ L.core vertices := by
  intro v hv
  refine Finset.mem_sdiff.2 ⟨hwithin i (L.mem_maximal.1 hi).1
    (Finset.mem_union_right _ hv),?_⟩
  intro hrem
  obtain ⟨j,hj,hvj⟩ := Finset.mem_biUnion.1 hrem
  by_cases hij : i = j
  · subst j
    exact (Finset.disjoint_left.1 (L.self_separated i (L.mem_maximal.1 hi).1)) hvj hv
  · exact (Finset.disjoint_left.1 (L.max_separated hj hi (fun he => hij he.symm)).1)
      hvj (Finset.mem_union_right _ hv)

/-- Build the concrete unordered-pair partition from the finite
laminar data, global contact set, and local exit property of the disks. -/
noncomputable def toPartition (vertices : Finset V) (contacts : Finset (Finset V))
    (hwithin : ∀ i ∈ L.active, L.closed i ⊆ vertices)
    (hContacts : ∀ c ∈ contacts, c.card = 2 ∧ c ⊆ vertices)
    (hEnds : ∀ i ∈ L.active, L.ends i ∈ contacts)
    (hExit : ∀ i ∈ L.active, ∀ c ∈ contacts,
      (∃ v ∈ c, v ∈ L.inside i) → c ⊆ L.closed i) :
    ProfilePartition V I where
  vertices := vertices
  core := L.core vertices
  contacts := contacts
  regions := L.maximal
  insides := L.inside
  endpoints := L.ends
  vertex_split := by
    classical
    ext v
    constructor
    · intro hv
      by_cases hi : v ∈ L.maximal.biUnion L.inside
      · exact Finset.mem_union_right _ hi
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hv,hi⟩)
    · intro hv
      rcases Finset.mem_union.1 hv with h | h
      · exact (Finset.mem_sdiff.1 h).1
      · obtain ⟨i,hi,hvi⟩ := Finset.mem_biUnion.1 h
        exact hwithin i (L.mem_maximal.1 hi).1 (Finset.mem_union_left _ hvi)
  interiors_separate := by
    intro i hi j hj hij
    refine Finset.disjoint_left.2 ?_
    intro v hvi hvj
    exact (Finset.disjoint_left.1 (L.max_separated hi hj hij).1)
      hvi (Finset.mem_union_left _ hvj)
  core_separate := by
    intro i hi
    refine Finset.disjoint_left.2 ?_
    intro v hvc hvi
    exact (Finset.mem_sdiff.1 hvc).2 (Finset.mem_biUnion.2 ⟨i,hi,hvi⟩)
  contact_valid := hContacts
  endpoint_contact := fun i hi => hEnds i (L.mem_maximal.1 hi).1
  endpoint_core := fun _ hi => L.maximal_endpoints_survive hwithin hi
  endpoints_injective := by
    intro i hi j hj he
    exact L.ends_injective (L.mem_maximal.1 hi).1 (L.mem_maximal.1 hj).1 he
  no_cross_contact := fun i hi => hExit i (L.mem_maximal.1 hi).1

/-- Combined endpoint for the contact bound and the all-shape width theorem,
assuming the planar and geometric certificate premises described in the paper. -/
theorem width_from_laminar_contact_data
    (vertices : Finset V) (contacts : Finset (Finset V))
    (hwithin : ∀ i ∈ L.active, L.closed i ⊆ vertices)
    (hContacts : ∀ c ∈ contacts, c.card = 2 ∧ c ⊆ vertices)
    (hEnds : ∀ i ∈ L.active, L.ends i ∈ contacts)
    (hExit : ∀ i ∈ L.active, ∀ c ∈ contacts,
      (∃ v ∈ c, v ∈ L.inside i) → c ⊆ L.closed i)
    {C : Type*} [DecidableEq C] {a w h D : ℕ} {μ : ℚ}
    (ha : 0 < a) (hμ : μ ≤ 3) (hh : 0 < h) (hwh : w ≤ h) :
    let X := L.toPartition vertices contacts hwithin hContacts hEnds hExit
    ∀ f : ℤ,
      f = (X.coreContacts.card:ℤ) - (X.core.card:ℤ) + 1 →
      2*(X.coreContacts.card:ℤ) ≤ (2*((w:ℤ)+(h:ℤ))-4) + 4*f →
      2*(contacts.card:ℚ) = μ*(vertices.card:ℚ) →
      (a:ℚ)*(vertices.card:ℚ) = (w:ℚ)*(h:ℚ) →
      (∀ i ∈ X.regions, Nonempty (X.RegionPacking C i a D)) →
      (∀ i ∈ X.regions, DigonBudget (X.insides i).card (X.regionContacts i).card) →
      w ≤ ⌊4*(a:ℚ)/(3+1/(1+2*((4*D*D)/a-2 : ℕ))-μ)⌋₊ := by
  intro X f hEuler hFaces hBalance hArea hPacking hDigons
  have hc := simple_core_from_face_count hEuler hFaces
  have hc' : 2*(X.core.card:ℚ) - ((w:ℚ)+(h:ℚ)) ≤ (X.coreContacts.card:ℚ) := by
    rw [sub_le_iff_le_add] at hc ⊢
    exact_mod_cast hc
  exact X.mean_three_cutoff_from_packing ha hμ hh hwh hBalance hArea hc' hPacking hDigons

end LaminarProfiles

#print axioms Friedman2019.LaminarProfiles.contained_in_maximal
#print axioms Friedman2019.LaminarProfiles.surviving_endpoints_force_maximal
#print axioms Friedman2019.LaminarProfiles.toPartition
#print axioms Friedman2019.LaminarProfiles.width_from_laminar_contact_data

end Friedman2019

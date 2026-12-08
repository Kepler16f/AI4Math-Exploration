import CoreProof.CoreArithmetic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

open scoped BigOperators

namespace Friedman2019

/-- Combinatorial information supplied by the global plane-profile construction.
A contact is an unordered two-element set. In particular parallel unit contacts
of the same tile pair are not counted as distinct here. -/
structure ProfilePartition (V I : Type*) [DecidableEq V] [DecidableEq I] where
  vertices : Finset V
  core : Finset V
  contacts : Finset (Finset V)
  regions : Finset I
  insides : I → Finset V
  endpoints : I → Finset V
  vertex_split : vertices = core ∪ regions.biUnion insides
  interiors_separate : (regions : Set I).PairwiseDisjoint insides
  core_separate : ∀ i ∈ regions, Disjoint core (insides i)
  contact_valid : ∀ c ∈ contacts, c.card = 2 ∧ c ⊆ vertices
  endpoint_contact : ∀ i ∈ regions, endpoints i ∈ contacts
  endpoint_core : ∀ i ∈ regions, endpoints i ⊆ core
  endpoints_injective : (regions : Set I).InjOn endpoints
  no_cross_contact : ∀ i ∈ regions, ∀ c ∈ contacts,
    (∃ v ∈ c, v ∈ insides i) → c ⊆ insides i ∪ endpoints i

namespace ProfilePartition

variable {V I : Type*} [DecidableEq V] [DecidableEq I] (X : ProfilePartition V I)

def coreContacts : Finset (Finset V) :=
  X.contacts.filter (fun c => c ⊆ X.core)

noncomputable def regionContacts (i : I) : Finset (Finset V) := by
  classical
  exact X.contacts.filter (fun c => ∃ v ∈ c, v ∈ X.insides i)

theorem mem_coreContacts {c : Finset V} :
    c ∈ X.coreContacts ↔ c ∈ X.contacts ∧ c ⊆ X.core := by
  simp [coreContacts]

theorem mem_regionContacts {i : I} {c : Finset V} :
    c ∈ X.regionContacts i ↔ c ∈ X.contacts ∧ ∃ v ∈ c, v ∈ X.insides i := by
  classical
  simp [regionContacts]

theorem separate_core_vertices : Disjoint X.core (X.regions.biUnion X.insides) := by
  refine Finset.disjoint_left.2 ?_
  intro v hv hv'
  obtain ⟨i,hi,hvi⟩ := Finset.mem_biUnion.1 hv'
  exact (Finset.disjoint_left.1 (X.core_separate i hi)) hv hvi

theorem vertex_count :
    X.vertices.card = X.core.card + ∑ i ∈ X.regions, (X.insides i).card := by
  rw [X.vertex_split, Finset.card_union_of_disjoint X.separate_core_vertices,
      Finset.card_biUnion X.interiors_separate]

theorem core_regions_contacts_disjoint :
    Disjoint X.coreContacts (X.regions.biUnion X.regionContacts) := by
  classical
  refine Finset.disjoint_left.2 ?_
  intro c hc hc'
  obtain ⟨i,hi,hci⟩ := Finset.mem_biUnion.1 hc'
  obtain ⟨_,v,hvc,hvi⟩ := X.mem_regionContacts.1 hci
  exact (Finset.disjoint_left.1 (X.core_separate i hi)) ((X.mem_coreContacts.1 hc).2 hvc) hvi

theorem regions_contacts_disjoint :
    (X.regions : Set I).PairwiseDisjoint X.regionContacts := by
  classical
  intro i hi j hj hij
  refine Finset.disjoint_left.2 ?_
  intro c hci hcj
  obtain ⟨hmem, vi, hvi, hvii⟩ := X.mem_regionContacts.1 hci
  obtain ⟨_, vj, hvj, hvjj⟩ := X.mem_regionContacts.1 hcj
  have hji := X.no_cross_contact i hi c hmem ⟨vi,hvi,hvii⟩ hvj
  rcases Finset.mem_union.1 hji with hvji | hvje
  · exact (Finset.disjoint_left.1 (X.interiors_separate hi hj hij)) hvji hvjj
  · exact (Finset.disjoint_left.1 (X.core_separate j hj))
      (X.endpoint_core i hi hvje) hvjj

theorem contact_split :
    X.contacts = X.coreContacts ∪ X.regions.biUnion X.regionContacts := by
  classical
  ext c
  constructor
  · intro hc
    by_cases hcore : c ⊆ X.core
    · exact Finset.mem_union_left _ (X.mem_coreContacts.2 ⟨hc,hcore⟩)
    · have hv : ∃ v ∈ c, v ∉ X.core := by
        by_contra hno
        apply hcore
        intro v hvc
        by_contra hnc
        exact hno ⟨v,hvc,hnc⟩
      obtain ⟨v,hvc,hvnot⟩ := hv
      have hvall := (X.contact_valid c hc).2 hvc
      rw [X.vertex_split] at hvall
      obtain ⟨i,hi,hvi⟩ := Finset.mem_biUnion.1 ((Finset.mem_union.1 hvall).resolve_left hvnot)
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨i,hi,X.mem_regionContacts.2 ⟨hc,v,hvc,hvi⟩⟩)
  · intro hc
    rcases Finset.mem_union.1 hc with h | h
    · exact (X.mem_coreContacts.1 h).1
    · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.1 h
      exact (X.mem_regionContacts.1 hi).1

theorem contact_count :
    X.contacts.card = X.coreContacts.card + ∑ i ∈ X.regions, (X.regionContacts i).card := by
  classical
  rw [X.contact_split, Finset.card_union_of_disjoint X.core_regions_contacts_disjoint,
      Finset.card_biUnion X.regions_contacts_disjoint]

theorem regions_le_coreContacts : X.regions.card ≤ X.coreContacts.card :=
  Finset.card_le_card_of_injOn X.endpoints
    (fun i hi => X.mem_coreContacts.2 ⟨X.endpoint_contact i hi, X.endpoint_core i hi⟩)
    X.endpoints_injective

theorem vertex_budget {M : ℕ} (hM : ∀ i ∈ X.regions, (X.insides i).card ≤ M) :
    X.vertices.card ≤ X.core.card + M*X.coreContacts.card := by
  rw [X.vertex_count]
  apply Nat.add_le_add_left
  calc
    (∑ i ∈ X.regions, (X.insides i).card) ≤ ∑ _i ∈ X.regions, M := Finset.sum_le_sum hM
    _ = M * X.regions.card := by simp [Nat.mul_comm]
    _ ≤ M * X.coreContacts.card := Nat.mul_le_mul_left _ X.regions_le_coreContacts

theorem contact_budget
    (hd : ∀ i ∈ X.regions, DigonBudget (X.insides i).card (X.regionContacts i).card) :
    2*X.coreContacts.card + 3*X.vertices.card ≤
      2*X.contacts.card + 3*X.core.card := by
  have hs : (∑ i ∈ X.regions, 3*(X.insides i).card) ≤
      ∑ i ∈ X.regions, 2*(X.regionContacts i).card :=
    Finset.sum_le_sum (fun i hi => (hd i hi).contact_bound)
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hs
  rw [X.vertex_count, X.contact_count]
  omega

/-- The natural cutoff, now with distinct-pair set accounting checked.
The remaining geometric inputs are the finite profile partition, its local
budgets, core face bound, area and balanced handshaking identity. -/
theorem mean_three_cutoff {a μ : ℚ} {w h M : ℕ}
    (ha : 0 < a) (hμ : μ ≤ 3) (hh : 0 < h) (hwh : w ≤ h)
    (hBalance : 2*(X.contacts.card:ℚ) = μ*(X.vertices.card:ℚ))
    (hArea : a*(X.vertices.card:ℚ) = (w:ℚ)*(h:ℚ))
    (hCore : 2*(X.core.card:ℚ) - ((w:ℚ)+(h:ℚ)) ≤ (X.coreContacts.card:ℚ))
    (hM : ∀ i ∈ X.regions, (X.insides i).card ≤ M)
    (hd : ∀ i ∈ X.regions, DigonBudget (X.insides i).card (X.regionContacts i).card) :
    w ≤ ⌊4*a/(3 + 1/(1+2*(M:ℚ)) - μ)⌋₊ := by
  have hM' : 0 ≤ (M:ℚ) := Nat.cast_nonneg _
  have hv : (X.vertices.card:ℚ) ≤ (X.core.card:ℚ) + (M:ℚ)*(X.coreContacts.card:ℚ) := by
    exact_mod_cast X.vertex_budget hM
  have he : 2*(X.coreContacts.card:ℚ) + 3*(X.vertices.card:ℚ) ≤
      2*(X.contacts.card:ℚ) + 3*(X.core.card:ℚ) := by
    exact_mod_cast X.contact_budget hd
  exact mean_at_most_three_cutoff ha hM' hμ hh hwh hBalance hArea hCore
    (by linarith only [hv]) (by linarith only [he])

/-- A finite-cell witness for the area budget of one two-endpoint profile.
The geometric proof supplies the containing box and the tile placement sets. -/
structure RegionPacking (C : Type*) [DecidableEq C] (i : I) (a D : ℕ) where
  boxCells : Finset C
  tileCells : V → Finset C
  pairwiseDisjoint : ((X.insides i ∪ X.endpoints i : Finset V) : Set V).PairwiseDisjoint tileCells
  inBox : ∀ v ∈ X.insides i ∪ X.endpoints i, tileCells v ⊆ boxCells
  tile_area : ∀ v ∈ X.insides i ∪ X.endpoints i, (tileCells v).card = a
  box_area : boxCells.card ≤ 4*D*D

theorem region_bound_from_packing {C : Type*} [DecidableEq C] {i : I} {a D : ℕ}
    (hi : i ∈ X.regions) (ha : 0 < a) (P : X.RegionPacking C i a D) :
    (X.insides i).card ≤ (4*D*D)/a - 2 := by
  let s := X.insides i ∪ X.endpoints i
  have hsep : Disjoint (X.insides i) (X.endpoints i) := by
    refine Finset.disjoint_left.2 ?_
    intro v hv hv'
    exact (Finset.disjoint_left.1 (X.core_separate i hi)) (X.endpoint_core i hi hv') hv
  have h2 := (X.contact_valid _ (X.endpoint_contact i hi)).1
  have hCard : s.card = (X.insides i).card + 2 := by
    simp [s, Finset.card_union_of_disjoint hsep, h2]
  have hsum : (s.biUnion P.tileCells).card = s.card*a := by
    rw [Finset.card_biUnion P.pairwiseDisjoint]
    calc
      (∑ v ∈ s, (P.tileCells v).card) = ∑ _v ∈ s, a :=
        Finset.sum_congr rfl P.tile_area
      _ = s.card*a := by simp
  have hsub : s.biUnion P.tileCells ⊆ P.boxCells := by
    intro p hp
    obtain ⟨v,hv,hp'⟩ := Finset.mem_biUnion.1 hp
    exact P.inBox v hv hp'
  have hmul : s.card*a ≤ 4*D*D := by
    rw [← hsum]
    exact le_trans (Finset.card_le_card hsub) P.box_area
  have hdiv := (Nat.le_div_iff_mul_le ha).2 hmul
  omega

/-- End-to-end arithmetic cutoff from a labeled finite contact partition,
local digon splits and local finite-cell witnesses, using the paper's M. -/
theorem mean_three_cutoff_from_packing {C : Type*} [DecidableEq C] {a w h D : ℕ} {μ : ℚ}
    (ha : 0 < a) (hμ : μ ≤ 3) (hh : 0 < h) (hwh : w ≤ h)
    (hBalance : 2*(X.contacts.card:ℚ) = μ*(X.vertices.card:ℚ))
    (hArea : (a:ℚ)*(X.vertices.card:ℚ) = (w:ℚ)*(h:ℚ))
    (hCore : 2*(X.core.card:ℚ) - ((w:ℚ)+(h:ℚ)) ≤ (X.coreContacts.card:ℚ))
    (hPack : ∀ i ∈ X.regions, Nonempty (X.RegionPacking C i a D))
    (hd : ∀ i ∈ X.regions, DigonBudget (X.insides i).card (X.regionContacts i).card) :
    w ≤ ⌊4*(a:ℚ)/(3 + 1/(1+2*((4*D*D)/a - 2 : ℕ)) - μ)⌋₊ := by
  have haq : 0 < (a:ℚ) := by exact_mod_cast ha
  apply X.mean_three_cutoff haq hμ hh hwh hBalance hArea hCore _ hd
  intro i hi
  obtain ⟨P⟩ := hPack i hi
  exact X.region_bound_from_packing hi ha P

end ProfilePartition

#print axioms Friedman2019.ProfilePartition.contact_count
#print axioms Friedman2019.ProfilePartition.mean_three_cutoff
#print axioms Friedman2019.ProfilePartition.region_bound_from_packing
#print axioms Friedman2019.ProfilePartition.mean_three_cutoff_from_packing

end Friedman2019

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Finset
namespace Rank36Lower

/-!
The core-and-private-points construction of Erdős, Hajnal and Tuza.
Take every k-subset of n points, and give each set d private vertices.
Theorems use actual finite families of finite sets, not multisets.
-/
abbrev Vertex (n d : ℕ) := (Fin n) ⊕ (Finset (Fin n) × Fin d)

def edge {n : ℕ} (d : ℕ) (u : Finset (Fin n)) : Finset (Vertex n d) :=
  u.disjSum (({u} : Finset (Finset (Fin n))) ×ˢ (univ : Finset (Fin d)))

def family (n k d : ℕ) : Finset (Finset (Vertex n d)) :=
  ((univ : Finset (Fin n)).powersetCard k).image (edge d)

def Hits {V : Type} (F : Finset (Finset V)) (T : Finset V) : Prop :=
  ∀ e ∈ F, ∃ x ∈ T, x ∈ e

variable {n k d : ℕ}

theorem edge_injective : Function.Injective (edge (n := n) d) := by
  intro a b h
  ext x
  have e : (Sum.inl x ∈ edge d a) ↔ (Sum.inl x ∈ edge d b) := by rw [h]
  simpa [edge] using e

theorem mem_family {e : Finset (Vertex n d)} :
    e ∈ family n k d ↔ ∃ u : Finset (Fin n), u.card = k ∧ edge d u = e := by
  simp [family, mem_powersetCard]

theorem uniform {e : Finset (Vertex n d)} (he : e ∈ family n k d) :
    e.card = k + d := by
  obtain ⟨u,hu,rfl⟩ := mem_family.mp he
  simp [edge,hu]

theorem union_eq (I : Finset (Finset (Fin n))) :
    ((I.image (edge d)).biUnion id) =
      (I.biUnion id).disjSum (I ×ˢ (univ : Finset (Fin d))) := by
  ext x
  cases x with
  | inl v => simp [image_biUnion, edge]
  | inr v => rcases v with ⟨u,i⟩; simp [image_biUnion, edge]

theorem lift_subfamily {S : Finset (Finset (Vertex n d))} (hS : S ⊆ family n k d) :
    ∃ I : Finset (Finset (Fin n)), (∀ u ∈ I, u.card = k) ∧
      S = I.image (edge d) ∧ S.card = I.card ∧
      (S.biUnion id).card = (I.biUnion id).card + I.card * d := by
  let I := ((univ : Finset (Fin n)).powersetCard k).filter (fun u => edge d u ∈ S)
  have hI : S = I.image (edge d) := by
    ext e
    constructor
    · intro he
      obtain ⟨u,hu,rfl⟩ := mem_family.mp (hS he)
      exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hu⟩,he⟩,rfl⟩
    · intro he
      obtain ⟨u,hu,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp hu).2
  refine ⟨I,fun u hu => (mem_powersetCard.mp (mem_filter.mp hu).1).2,hI,?_,?_⟩
  · rw [hI,card_image_of_injective I edge_injective]
  · rw [hI,union_eq,card_disjSum,card_product,card_univ,Fintype.card_fin]

/-- Move a private point into the corresponding core block. The default
    value is immaterial: the empty block never occurs if k is positive. -/
noncomputable def retract (hn : 0 < n) : Vertex n d → Fin n
  | .inl i => i
  | .inr (u,_) => if h : u.Nonempty then h.choose else ⟨0,hn⟩

theorem retract_mem (hn : 0 < n) {u : Finset (Fin n)}
    (hu : u.Nonempty) {v : Vertex n d} (h : v ∈ edge d u) :
    retract hn v ∈ u := by
  cases v with
  | inl i => exact inl_mem_disjSum.mp h
  | inr w =>
    rcases w with ⟨b,i⟩
    have hb : b = u := mem_singleton.mp (mem_product.mp (inr_mem_disjSum.mp h)).1
    subst b
    simp only [retract, dite_eq_left hu]
    exact hu.choose_spec

theorem tau (hpos : 0 < k) (hkn : k ≤ n) :
    (∃ T : Finset (Vertex n d), T.card = n - k + 1 ∧ Hits (family n k d) T) ∧
    (∀ T, Hits (family n k d) T → n - k + 1 ≤ T.card) := by
  have hn : 0 < n := by omega
  constructor
  · have hc : n - k + 1 ≤ (univ : Finset (Fin n)).card := by
      rw [card_univ,Fintype.card_fin]; omega
    obtain ⟨B,_,hB⟩ := exists_subset_card_eq hc
    refine ⟨B.disjSum (∅ : Finset (Finset (Fin n) × Fin d)),by simp [hB],?_⟩
    intro e he
    obtain ⟨u,hu,rfl⟩ := mem_family.mp he
    have hsmall : (univ \ B).card < u.card := by
      rw [card_sdiff_of_subset (subset_univ B),card_univ,Fintype.card_fin]
      omega
    obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card hsmall
    have hxB : x ∈ B := by simpa using hx'
    exact ⟨Sum.inl x,inl_mem_disjSum.mpr hxB,inl_mem_disjSum.mpr hx⟩
  · intro T hT
    by_contra hs
    let D := T.image (retract hn)
    have hD : D.card ≤ T.card := card_image_le
    have hroom : k ≤ (univ \ D).card := by
      rw [card_sdiff_of_subset (subset_univ D),card_univ,Fintype.card_fin]
      omega
    obtain ⟨u,hu,hu'⟩ := exists_subset_card_eq hroom
    have hmem : edge d u ∈ family n k d := mem_family.mpr ⟨u,hu',rfl⟩
    obtain ⟨v,hv,hv'⟩ := hT _ hmem
    have hne : u.Nonempty := card_pos.mp (by omega)
    have hvu := retract_mem hn hne hv'
    exact (mem_sdiff.mp (hu hvu)).2 (mem_image.mpr ⟨v,hv,rfl⟩)

/-- A subfamily with p core blocks on u core points has common
    intersection if their p complements inside that union cannot cover it. -/
theorem local_of_count {S : Finset (Finset (Vertex n d))} (hS : S ⊆ family n k d)
    (hne : S.Nonempty)
    (arith : ∀ p u : ℕ, 0 < p → p = S.card → k ≤ u → u ≤ n →
        u + p * d = (S.biUnion id).card → p * (u - k) < u) :
    ∃ x, ∀ e ∈ S, x ∈ e := by
  obtain ⟨I,hI,hF,hcard,hunion⟩ := lift_subfamily hS
  let U := I.biUnion id
  have hsub : ∀ a ∈ I, a ⊆ U :=
    fun a ha x hx => mem_biUnion.mpr ⟨a,ha,hx⟩
  have hp : 0 < I.card := hcard ▸ card_pos.mpr hne
  obtain ⟨a,ha⟩ := card_pos.mp hp
  have hk : k ≤ U.card := by rw [← hI a ha]; exact card_le_card (hsub a ha)
  have hu : U.card ≤ n := by
    simpa using card_le_card (subset_univ U)
  have hlt : I.card * (U.card - k) < U.card :=
    arith I.card U.card hp hcard.symm hk hu hunion.symm
  have hc : (I.biUnion (fun b => U \ b)).card < U.card := by
    apply Nat.lt_of_le_of_lt card_biUnion_le
    have hsum : (∑ b ∈ I, (U \ b).card) = I.card * (U.card - k) :=
      sum_const_nat (fun b hb => by rw [card_sdiff_of_subset (hsub b hb),hI b hb])
    exact hsum.symm ▸ hlt
  obtain ⟨x,hx,hmiss⟩ := exists_mem_notMem_of_card_lt_card hc
  refine ⟨Sum.inl x,?_⟩
  rw [hF]
  intro e he
  obtain ⟨u,hu',rfl⟩ := mem_image.mp he
  apply inl_mem_disjSum.mpr
  by_contra hno
  exact hmiss (mem_biUnion.mpr ⟨u,hu',mem_sdiff.mpr ⟨hx,hno⟩⟩)

/-- The rank-36 example has the local property even on 109 vertices.
For p ≤ 3 use u ≤ 19. Otherwise the budget u + 23p ≤ 109 and
u ≥ 13 force p = 4, u ≤ 17, hence p(u-13) < u. -/
theorem local109 (S : Finset (Finset (Vertex 19 23)))
    (hS : S ⊆ family 19 13 23) (hne : S.Nonempty)
    (hb : (S.biUnion id).card ≤ 109) : ∃ x, ∀ e ∈ S, x ∈ e := by
  apply local_of_count hS hne
  intro p u _ _ _ _ h
  by_cases hp : p ≤ 3
  · have := Nat.mul_le_mul_right (u - 13) hp
    omega
  · have hp' : p ≤ 4 := by omega
    have := Nat.mul_le_mul_right (u - 13) hp'
    omega

/-- Finset version of the construction. -/
theorem lower :
    let F := family 19 13 23
    (∀ e ∈ F, e.card = 36) ∧
    (∀ S ⊆ F, S.Nonempty → (S.biUnion id).card ≤ 109 → ∃ x, ∀ e ∈ S, x ∈ e) ∧
    (∃ T : Finset (Vertex 19 23), T.card = 7 ∧ Hits F T) ∧
    (∀ T, Hits F T → 7 ≤ T.card) := by
  exact ⟨fun _ he => uniform he,local109,tau (n:=19) (k:=13) (d:=23) (by decide) (by decide)⟩

/-- The example as a set of edges. -/
def eht36 : Set (Finset (Vertex 19 23)) := ↑(family 19 13 23)

/-- The local condition is tested on arbitrary nonempty finite subfamilies:
there is no seven-edge restriction here. The transversal number is exactly seven. -/
theorem rank36_lower_original :
    (∀ E ∈ eht36, E.card = 36) ∧
    (∀ S : Finset (Finset (Vertex 19 23)), (∀ E ∈ S, E ∈ eht36) → S.Nonempty →
      (S.biUnion id).card ≤ 105 → ∃ x, ∀ E ∈ S, x ∈ E) ∧
    (∃ T : Finset (Vertex 19 23), T.card = 7 ∧ ∀ E ∈ eht36, (T ∩ E).Nonempty) ∧
    (∀ T : Finset (Vertex 19 23), T.card ≤ 6 → ¬ (∀ E ∈ eht36, (T ∩ E).Nonempty)) := by
  obtain ⟨hu,hl,⟨T,hT,hit⟩,hmin⟩ := lower
  refine ⟨hu, ?_, ⟨T,hT,?_⟩, ?_⟩
  · intro S hS hn hb
    exact hl S (fun {E} he ↦ hS E he) hn (by omega)
  · intro E he
    obtain ⟨x,hx,hx'⟩ := hit E he
    exact ⟨x,mem_inter.mpr ⟨hx,hx'⟩⟩
  · intro U hU hh
    have h : Hits (family 19 13 23) U := by
      intro E he
      obtain ⟨x,hx⟩ := hh E he
      exact ⟨x,(mem_inter.mp hx).1,(mem_inter.mp hx).2⟩
    have := hmin U h
    omega

/-- Arbitrary subfamilies supported on at most 105 vertices also satisfy
the local condition. In particular the finset formulation misses no subfamily. -/
theorem rank36_ground_lower :
    (∀ E ∈ eht36, E.card = 36) ∧
    (∀ U : Finset (Vertex 19 23), U.card ≤ 105 →
      ∀ H : Set (Finset (Vertex 19 23)), H ⊆ eht36 → H.Nonempty →
      (∀ E ∈ H, E ⊆ U) → ∃ x, ∀ E ∈ H, x ∈ E) ∧
    (∃ T : Finset (Vertex 19 23), T.card = 7 ∧ ∀ E ∈ eht36, (T ∩ E).Nonempty) ∧
    (∀ T : Finset (Vertex 19 23), T.card ≤ 6 → ¬ (∀ E ∈ eht36, (T ∩ E).Nonempty)) := by
  classical
  obtain ⟨hU,hL,hT⟩ := rank36_lower_original
  refine ⟨hU,?_,hT⟩
  intro U hu H hfam hnon hU
  let S := U.powerset.filter (fun E ↦ E ∈ H)
  have mem (E : Finset (Vertex 19 23)) : E ∈ S ↔ E ∈ H := by
    exact ⟨fun he ↦ (mem_filter.mp he).2,
      fun he ↦ mem_filter.mpr ⟨mem_powerset.mpr (hU E he),he⟩⟩
  have sF : ∀ E ∈ S, E ∈ eht36 := fun E he ↦ hfam ((mem E).mp he)
  have sN : S.Nonempty := by
    obtain ⟨E,he⟩ := hnon
    exact ⟨E,(mem E).mpr he⟩
  have sU : S.biUnion id ⊆ U := by
    intro x hx
    obtain ⟨E,he,xe⟩ := mem_biUnion.mp hx
    exact hU E ((mem E).mp he) xe
  obtain ⟨x,hx⟩ := hL S sF sN ((card_le_card sU).trans hu)
  exact ⟨x,fun E he ↦ hx E ((mem E).mpr he)⟩

/-- At the weaker cutoff 103, the transversal number can be eight. This
does not decide what happens at 104. -/
theorem lower103 :
    let F := family 22 15 21
    (∀ e ∈ F, e.card = 36) ∧
    (∀ S ⊆ F, S.Nonempty → (S.biUnion id).card ≤ 103 → ∃ x, ∀ e ∈ S, x ∈ e) ∧
    (∃ T : Finset (Vertex 22 21), T.card = 8 ∧ Hits F T) ∧
    (∀ T, Hits F T → 8 ≤ T.card) := by
  refine ⟨fun _ he => uniform he,?_,tau (n:=22) (k:=15) (d:=21) (by decide) (by decide)⟩
  intro S hS hne hb
  apply local_of_count hS hne
  intro p u _ _ _ _ h
  by_cases hp : p ≤ 3
  · have := Nat.mul_le_mul_right (u - 15) hp
    omega
  · have hp' : p ≤ 4 := by omega
    have := Nat.mul_le_mul_right (u - 15) hp'
    omega

/-- Testing only six members, even with no union budget at all, cannot
imply the existence of a seven-point transversal. -/
theorem lowerSix :
    let F := family 43 36 0
    (∀ e ∈ F, e.card = 36) ∧
    (∀ S ⊆ F, S.Nonempty → S.card ≤ 6 → ∃ x, ∀ e ∈ S, x ∈ e) ∧
    (∃ T : Finset (Vertex 43 0), T.card = 8 ∧ Hits F T) ∧
    (∀ T, Hits F T → 8 ≤ T.card) := by
  refine ⟨fun _ he => uniform he,?_,tau (n:=43) (k:=36) (d:=0) (by decide) (by decide)⟩
  intro S hS hne hb
  apply local_of_count hS hne
  intro p u _ _ _ _ _
  have hp : p ≤ 6 := by omega
  have := Nat.mul_le_mul_right (u - 36) hp
  omega

end Rank36Lower

#print axioms Rank36Lower.rank36_lower_original
#print axioms Rank36Lower.rank36_ground_lower
#print axioms Rank36Lower.lower103
#print axioms Rank36Lower.lowerSix

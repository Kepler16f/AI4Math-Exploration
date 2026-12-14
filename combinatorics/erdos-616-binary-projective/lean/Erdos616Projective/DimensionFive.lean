import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByContra

/-!
The dimension-five obstruction for admissible binary projective families.
This file does not assert a result for unrestricted set systems.
-/

open Finset Module
open scoped Classical

namespace Erdos616Projective
namespace Five

private theorem union_three_count {α : Type*} (A B C : Finset α) :
    (A ∪ B ∪ C).card + (A ∩ B).card + (A ∩ C).card + (B ∩ C).card =
      A.card + B.card + C.card + (A ∩ B ∩ C).card := by
  have h₁ := card_union_add_card_inter A B
  have h₂ := card_union_add_card_inter (A ∪ B) C
  have h₃ := card_union_add_card_inter (A ∩ C) (B ∩ C)
  have he : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext; simp
  have hu : (A ∩ C) ∪ (B ∩ C) = (A ∪ B) ∩ C := by
    ext; simp; tauto
  rw [he, hu] at h₃
  omega

private theorem union_four_count {α : Type*} (A B C D : Finset α) :
    (A ∪ B ∪ C ∪ D).card + (A ∩ B).card + (A ∩ C).card + (B ∩ C).card +
    (A ∩ D).card + (B ∩ D).card + (C ∩ D).card + (A ∩ B ∩ C ∩ D).card =
    A.card + B.card + C.card + D.card + (A ∩ B ∩ C).card +
    (A ∩ B ∩ D).card + (A ∩ C ∩ D).card + (B ∩ C ∩ D).card := by
  have h₁ := union_three_count A B C
  have h₂ := card_union_add_card_inter (A ∪ B ∪ C) D
  have h₃ := union_three_count (A ∩ D) (B ∩ D) (C ∩ D)
  have hu : (A ∩ D) ∪ (B ∩ D) ∪ (C ∩ D) = (A ∪ B ∪ C) ∩ D := by
    ext; simp; tauto
  have he (P Q : Finset α) : (P ∩ D) ∩ (Q ∩ D) = P ∩ Q ∩ D := by
    ext; simp
  rw [hu, he, he, he, he] at h₃
  omega

abbrev K := ZMod 2
variable {V : Type*} [AddCommGroup V] [Module K V] [Fintype V]

/-- In a binary space every projective point is one nonzero vector. -/
noncomputable def points (A : Submodule K V) : Finset V :=
  (univ.filter fun x => x ∈ A).erase 0

@[simp] theorem mem_points {A : Submodule K V} {x : V} :
    x ∈ points A ↔ x ≠ 0 ∧ x ∈ A := by simp [points]

@[simp] theorem points_inf (A B : Submodule K V) :
    points (A ⊓ B) = points A ∩ points B := by
  ext; simp; tauto

/-- A direct finite-family version of the local common-point condition. -/
def Admissible (F : Finset (Submodule K V)) : Prop :=
  ∀ G : Finset (Submodule K V), G ⊆ F → G.Nonempty →
    (G.biUnion points).card ≤ 90 → ∃ x : V, x ≠ 0 ∧ ∀ A ∈ G, x ∈ A

def HasCover (F : Finset (Submodule K V)) (s : ℕ) : Prop :=
  ∃ S : Finset V, S.card ≤ s ∧ ∀ A ∈ F, ∃ x ∈ S, x ∈ points A

private theorem pair {F : Finset (Submodule K V)} (hf : Admissible F)
    (hc : ∀ A ∈ F, (points A).card = 31)
    {A B : Submodule K V} (a : A ∈ F) (b : B ∈ F) :
    1 ≤ (points (A ⊓ B)).card := by
  have hu : (({A, B} : Finset (Submodule K V)).biUnion points).card ≤ 90 := by
    have e := card_union_add_card_inter (points A) (points B)
    rw [hc A a, hc B b] at e
    simp only [biUnion_insert, singleton_biUnion]
    omega
  obtain ⟨x, hx, he⟩ := hf {A, B} (by simp [Finset.insert_subset_iff, a,b]) (by simp) hu
  exact card_pos.mpr ⟨x, mem_points.mpr ⟨hx,he A (by simp),he B (by simp)⟩⟩

private theorem triple {F : Finset (Submodule K V)} (hf : Admissible F)
    (hc : ∀ A ∈ F, (points A).card = 31)
    {A B C : Submodule K V} (a : A ∈ F) (b : B ∈ F) (c : C ∈ F) :
    ∃ x : V, x ≠ 0 ∧ x ∈ A ⊓ B ⊓ C := by
  by_contra h
  have hz : points (A ⊓ B ⊓ C) = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
    h ⟨x, (mem_points.mp hx).1, (mem_points.mp hx).2⟩
  have h₁ := pair hf hc a b
  have h₂ := pair hf hc a c
  have h₃ := pair hf hc b c
  simp only [points_inf] at h₁ h₂ h₃ hz
  have hu : (({A, B, C} : Finset (Submodule K V)).biUnion points).card ≤ 90 := by
    have e := union_three_count (points A) (points B) (points C)
    rw [hc A a, hc B b, hc C c, hz, card_empty] at e
    simp only [biUnion_insert, singleton_biUnion, ← union_assoc]
    omega
  obtain ⟨x, hx, he⟩ := hf {A, B, C} (by simp [Finset.insert_subset_iff, a,b,c]) (by simp) hu
  exact h ⟨x, hx, ⟨he A (by simp), he B (by simp)⟩, he C (by simp)⟩


noncomputable abbrev rk (A : Submodule K V) : ℕ := finrank K A

theorem card_points (A : Submodule K V) : (points A).card + 1 = 2 ^ rk A := by
  unfold points rk
  rw [card_erase_add_one (by simp : (0 : V) ∈ univ.filter (fun x => x ∈ A))]
  calc
    _ = Fintype.card A := (Fintype.card_subtype fun x : V => x ∈ A).symm
    _ = _ := by rw [Module.card_eq_pow_finrank (K:=K), ZMod.card]

private theorem card_le_pow (A : Submodule K V) {j : ℕ} (hr : rk A ≤ j) :
    (points A).card + 1 ≤ 2 ^ j := by
  rw [card_points]
  exact Nat.pow_le_pow_right (by decide) hr

private theorem pair_cover {F : Finset (Submodule K V)} (hf : Admissible F)
    (hc : ∀ A ∈ F, (points A).card = 31) (hn : ¬ HasCover F 3)
    {A B : Submodule K V} (a : A ∈ F) (b : B ∈ F) :
    3 ≤ rk (A ⊓ B) := by
  by_contra! h
  have hv := card_le_pow (A ⊓ B) (show rk (A ⊓ B) ≤ 2 by omega)
  apply hn
  refine ⟨points (A ⊓ B), by omega, ?_⟩
  intro C c
  obtain ⟨x, hx, h⟩ := triple hf hc a b c
  exact ⟨x, mem_points.mpr ⟨hx, h.1⟩, mem_points.mpr ⟨hx, h.2⟩⟩

private theorem avoid {F : Finset (Submodule K V)} (hn : ¬ HasCover F 3)
    (P : Submodule K V) (hp : rk P ≤ 2) : ∃ A ∈ F, P ⊓ A = ⊥ := by
  by_contra! h
  have hs := card_le_pow P hp
  apply hn
  refine ⟨points P, by omega, ?_⟩
  intro A a
  obtain ⟨x, hx, he⟩ := (P ⊓ A : Submodule K V).ne_bot_iff.mp (h A a)
  exact ⟨x, mem_points.mpr ⟨he, hx.1⟩, mem_points.mpr ⟨he, hx.2⟩⟩

variable [FiniteDimensional K V]

omit [Fintype V] in
private theorem rank_bound {P Q R : Submodule K V} (hp : P ≤ R) (hq : Q ≤ R) :
    rk P + rk Q ≤ rk R + rk (P ⊓ Q) := by
  unfold rk
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.add_le_add_right (Submodule.finrank_mono (sup_le hp hq)) _

omit [Fintype V] in
private theorem rank_bound_zero {P Q R : Submodule K V}
    (hp : P ≤ R) (hq : Q ≤ R) (hz : P ⊓ Q = ⊥) :
    rk P + rk Q ≤ rk R := by
  have h := rank_bound hp hq
  rw [hz] at h
  simpa [rk] using h

/-- Every two-dimensional space has a disjoint family member if no three points cover. -/
private theorem cut {F : Finset (Submodule K V)} (hn : ¬ HasCover F 3)
    (Y : Submodule K V) (hy : 2 ≤ rk Y) : ∃ A ∈ F, rk (Y ⊓ A) + 2 ≤ rk Y := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hy
  let T := Submodule.span K (Set.range f)
  let P := T.map Y.subtype
  have hpd : rk P = 2 := by
    unfold rk P
    rw [Submodule.finrank_map_subtype_eq]
    simpa [T] using finrank_span_eq_card hf
  have hpy : P ≤ Y := by
    intro x hx
    obtain ⟨u, _, rfl⟩ := hx
    exact u.property
  obtain ⟨A, a, h⟩ := avoid hn P hpd.le
  have hq : P ⊓ (Y ⊓ A) = ⊥ := by rw [← inf_assoc, inf_eq_left.mpr hpy, h]
  have hm := rank_bound_zero hpy inf_le_left hq
  rw [hpd, add_comm] at hm
  exact ⟨A, a, hm⟩

omit [FiniteDimensional K V] in
private theorem small_three (P Q R : Submodule K V)
    (p : rk P ≤ 2) (q : rk Q ≤ 2) (r : rk R ≤ 2)
    (t : rk P + rk Q + rk R ≤ 5) :
    (points P).card + (points Q).card + (points R).card ≤ 7 := by
  have hp := card_le_pow P p
  have hq := card_le_pow Q q
  have hr := card_le_pow R r
  have h : rk P ≤ 1 ∨ rk Q ≤ 1 ∨ rk R ≤ 1 := by omega
  rcases h with h|h|h
  · have := card_le_pow P h
    omega
  · have := card_le_pow Q h
    omega
  · have := card_le_pow R h
    omega

omit [Fintype V] in
private theorem sum_three_dims {P Q R D : Submodule K V}
    (p : P ≤ D) (q : Q ≤ D) (r : R ≤ D)
    (hpq : P ⊓ Q = ⊥) (hr : (P ⊔ Q) ⊓ R = ⊥) :
    rk P + rk Q + rk R ≤ rk D := by
  have hm : rk (P ⊔ Q) = rk P + rk Q := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq P Q
    rw [hpq] at h
    simpa [rk] using h
  rw [← hm]
  exact rank_bound_zero (sup_le p q) r hr

/-- Three triple intersections inside D form a direct sum; no choice of complements is needed. -/
private theorem triples_bound {A B C D : Submodule K V}
    (d : rk D = 5) (ab : rk (A ⊓ B) = 3)
    (ac : rk (A ⊓ C) = 3) (bc : rk (B ⊓ C) = 3)
    (abc : rk (A ⊓ B ⊓ C) = 1) (hz : A ⊓ B ⊓ C ⊓ D = ⊥) :
    (points (A ⊓ B ⊓ D)).card + (points (A ⊓ C ⊓ D)).card +
    (points (B ⊓ C ⊓ D)).card ≤ 7 := by
  let X := A ⊓ B ⊓ C
  let P := A ⊓ B ⊓ D
  let Q := A ⊓ C ⊓ D
  let R := B ⊓ C ⊓ D
  have xd : X ⊓ D = ⊥ := hz
  have x1 : rk X = 1 := abc
  have p : rk P ≤ 2 := by
    have t : X ⊓ P = ⊥ := by
      rw [← xd]
      ext; simp [X,P]; tauto
    have h := rank_bound_zero (show X ≤ A ⊓ B from inf_le_left) inf_le_left t
    dsimp [P]
    omega
  have q : rk Q ≤ 2 := by
    have t : X ⊓ Q = ⊥ := by
      rw [← xd]
      ext; simp [X,Q]; tauto
    have h := rank_bound_zero (show X ≤ A ⊓ C from
      inf_le_inf inf_le_left le_rfl) inf_le_left t
    dsimp [Q]
    omega
  have r : rk R ≤ 2 := by
    have t : X ⊓ R = ⊥ := by
      rw [← xd]
      ext; simp [X,R]; tauto
    have h := rank_bound_zero (show X ≤ B ⊓ C from
      inf_le_inf inf_le_right le_rfl) inf_le_left t
    dsimp [R]
    omega
  have hpq : P ⊓ Q = ⊥ := by
    rw [← xd]
    ext; simp [X,P,Q]; tauto
  have hpqr : (P ⊔ Q) ⊓ R = ⊥ := by
    have hpqa : P ⊔ Q ≤ A := sup_le
      (le_trans inf_le_left inf_le_left) (le_trans inf_le_left inf_le_left)
    have har : A ⊓ R = ⊥ := by
      rw [← xd]
      ext; simp [X,R]; tauto
    exact bot_unique ((inf_le_inf hpqa le_rfl).trans har.le)
  apply small_three P Q R p q r
  rw [← d]
  exact sum_three_dims inf_le_right inf_le_right inf_le_right hpq hpqr

omit [FiniteDimensional K V] in
private theorem pair_large {A B : Submodule K V} (h : 3 ≤ rk (A ⊓ B)) :
    7 ≤ (points A ∩ points B).card := by
  have hv := Nat.pow_le_pow_right (by decide : 0 < 2) h
  rw [← card_points, points_inf] at hv
  omega

private theorem pick {F : Finset (Submodule K V)} (hf : Admissible F)
    (hd : ∀ A ∈ F, rk A = 5) (hc : ∀ A ∈ F, (points A).card = 31)
    (hn : ¬ HasCover F 3) :
    ∃ A ∈ F, ∃ B ∈ F, ∃ C ∈ F, ∃ D ∈ F,
      rk (A ⊓ B) = 3 ∧ rk (A ⊓ C) = 3 ∧ rk (B ⊓ C) = 3 ∧
      rk (A ⊓ B ⊓ C) = 1 ∧ A ⊓ B ⊓ C ⊓ D = ⊥ := by
  obtain ⟨A, a, _⟩ := avoid hn ⊥ (by simp [rk])
  obtain ⟨B, b, hb⟩ := cut hn A (by rw [hd A a]; decide)
  have ha := hd A a
  have h₁ := pair_cover hf hc hn a b
  have ab : rk (A ⊓ B) = 3 := by omega
  obtain ⟨C, c, hcc⟩ := cut hn (A ⊓ B) (by omega)
  obtain ⟨x, hx, ht⟩ := triple hf hc a b c
  have hp : 1 ≤ (points (A ⊓ B ⊓ C)).card :=
    card_pos.mpr ⟨x, mem_points.mpr ⟨hx,ht⟩⟩
  have hz : 1 ≤ rk (A ⊓ B ⊓ C) := by
    by_contra! h
    have := card_le_pow (A ⊓ B ⊓ C) (show rk (A ⊓ B ⊓ C) ≤ 0 by omega)
    omega
  have abc : rk (A ⊓ B ⊓ C) = 1 := by omega
  obtain ⟨D, d, hD⟩ := avoid hn (A ⊓ B ⊓ C) (by omega)
  refine ⟨A,a,B,b,C,c,D,d,ab,?_,?_,abc,hD⟩
  · have h := rank_bound (show A ⊓ B ≤ A from inf_le_left)
      (show A ⊓ C ≤ A from inf_le_left)
    rw [show A ⊓ B ⊓ (A ⊓ C) = A ⊓ B ⊓ C by ext; simp; tauto] at h
    have := pair_cover hf hc hn a c
    omega
  · have h := rank_bound (show A ⊓ B ≤ B from inf_le_right)
      (show B ⊓ C ≤ B from inf_le_left)
    rw [show A ⊓ B ⊓ (B ⊓ C) = A ⊓ B ⊓ C by ext; simp; tauto] at h
    have := pair_cover hf hc hn b c
    have := hd B b
    omega

/-- Every admissible family of 5-dimensional binary subspaces is hit by at most three points. -/
theorem upper (F : Finset (Submodule K V)) (hd : ∀ A ∈ F, finrank K A = 5)
    (hf : Admissible F) : HasCover F 3 := by
  by_contra hn
  have hc (A) (a : A ∈ F) : (points A).card = 31 := by
    have h := card_points A
    rw [show rk A = 5 from hd A a] at h
    omega
  obtain ⟨A,a,B,b,C,c,D,d,ab,ac,bc,abc,hz⟩ := pick hf hd hc hn
  have hu : (({A, B, C, D} : Finset (Submodule K V)).biUnion points).card ≤ 90 := by
    have he := union_four_count (points A) (points B) (points C) (points D)
    rw [hc A a, hc B b, hc C c, hc D d] at he
    have h₁ := pair_large (pair_cover hf hc hn a b)
    have h₂ := pair_large (pair_cover hf hc hn a c)
    have h₃ := pair_large (pair_cover hf hc hn b c)
    have h₄ := pair_large (pair_cover hf hc hn a d)
    have h₅ := pair_large (pair_cover hf hc hn b d)
    have h₆ := pair_large (pair_cover hf hc hn c d)
    have h₇ := card_points (A ⊓ B ⊓ C)
    rw [abc] at h₇
    have h₈ := triples_bound (hd D d) ab ac bc abc hz
    simp only [points_inf] at h₇ h₈
    simp only [biUnion_insert, singleton_biUnion, ← union_assoc]
    omega
  obtain ⟨x, hx, he⟩ := hf {A,B,C,D} (by simp [Finset.insert_subset_iff, a,b,c,d]) (by simp) hu
  have hm : x ∈ A ⊓ B ⊓ C ⊓ D :=
    ⟨⟨⟨he A (by simp), he B (by simp)⟩, he C (by simp)⟩, he D (by simp)⟩
  rw [hz, Submodule.mem_bot] at hm
  exact hx hm

#print axioms upper

end Five
end Erdos616Projective

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A small-cut hyperplane without Fourier analysis
For a nonempty spanning S of size s < 2^(r-1), a maximum-intersection
hyperplane has fewer than s/2 points outside it. Count all functionals
annihilating one fixed y ∈ S, including the zero functional. Every other
point contributes to at most half the cut counts. A maximality argument
then proves that the retained points span the hyperplane.
-/

namespace Erdos616Projective.SmallCut

open Module Finset

local notation "F₂" => ZMod 2
local notation "rk" => Module.finrank (ZMod 2)
local notation "Dual₂" => Module.Dual (ZMod 2)

variable {V : Type*} [AddCommGroup V] [Module F₂ V] [FiniteDimensional F₂ V]

private theorem nat_card (V : Type*) [AddCommGroup V] [Module F₂ V]
    [FiniteDimensional F₂ V] : Nat.card V = 2 ^ rk V := by
  rw [Module.natCard_eq_pow_finrank (K := F₂), Nat.card_eq_fintype_card, ZMod.card]

private theorem finite_space (V : Type*) [AddCommGroup V] [Module F₂ V]
    [FiniteDimensional F₂ V] : Finite V := by
  apply Nat.finite_of_card_ne_zero
  rw [nat_card]
  exact Nat.ne_of_gt (Nat.pow_pos (by decide))

private theorem ker_le_one (f : Dual₂ V) : rk V ≤ rk (LinearMap.ker f) + 1 := by
  have h := f.finrank_range_add_finrank_ker
  have hr : rk (LinearMap.range f) ≤ 1 := by
    simpa using (LinearMap.range f).finrank_le
  omega

private theorem half [Fintype V] (f : Dual₂ V) :
    2 * (∑ v : V, if f v ≠ 0 then 1 else 0) ≤ Fintype.card V := by
  classical
  have e : (univ.filter fun x => f x = 0).card = 2 ^ rk (LinearMap.ker f) := by
    rw [← nat_card]
    change _ = Nat.card {x : V // f x = 0}
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have c : Fintype.card V ≤ 2 ^ rk (LinearMap.ker f) * 2 := by
    rw [← Nat.card_eq_fintype_card, nat_card, ← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (ker_le_one f)
  have p := Finset.card_filter_add_card_filter_not (s := (univ : Finset V))
    (fun x => f x = 0)
  rw [e, Finset.card_univ] at p
  rw [← Finset.card_filter]
  exact (show 2 * (univ.filter fun x => ¬ f x = 0).card ≤ Fintype.card V by omega)

def cut (S : Finset V) (f : Dual₂ V) : Nat :=
  (S.filter fun x => f x ≠ 0).card

/-- Strict half-bound by averaging inside the annihilator of one point. -/
theorem small_cut (S : Finset V) (hs : S.Nonempty) (hsz : S.card < 2 ^ (rk V - 1)) :
    ∃ f : Dual₂ V, f ≠ 0 ∧ 2 * cut S f < S.card := by
  classical
  obtain ⟨y, hy⟩ := hs
  let ev : Dual₂ (Dual₂ V) :=
    { toFun := fun f => f y
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let U := LinearMap.ker ev
  let := finite_space U
  let := Fintype.ofFinite U
  have hU : S.card < Fintype.card U := by
    rw [← Nat.card_eq_fintype_card, nat_card]
    apply Nat.lt_of_lt_of_le hsz
    apply Nat.pow_le_pow_right (by decide)
    have h := ker_le_one ev
    rw [Subspace.dual_finrank_eq] at h
    change rk V - 1 ≤ rk (LinearMap.ker ev)
    omega
  have val (f : U) : f.val y = 0 := f.property
  have line (f : U) : cut S f.val =
      ∑ x ∈ S.erase y, if f.val x ≠ 0 then 1 else 0 := by
    unfold cut
    rw [Finset.card_filter, ← Finset.add_sum_erase _ _ hy]
    simp [val f]
  have main : 2 * (∑ f : U, cut S f.val) ≤ (S.erase y).card * Fintype.card U := by
    simp_rw [line]
    rw [Finset.sum_comm, Finset.mul_sum]
    calc
      _ ≤ ∑ _x ∈ S.erase y, Fintype.card U := by
        apply Finset.sum_le_sum
        intro x _
        let t : Dual₂ U :=
          { toFun := fun f => f.val x
            map_add' := by intros; rfl
            map_smul' := by intros; rfl }
        exact half (V := U) t
      _ = (S.erase y).card * Fintype.card U := by simp
  by_contra h
  have hmin (f : U) (hf : f ∈ univ.erase (0 : U)) :
      S.card ≤ 2 * cut S f.val := by
    apply Nat.le_of_not_gt
    intro bad
    exact h ⟨f.val, fun he => (mem_erase.mp hf).1 (Subtype.ext he), bad⟩
  have hlow : (Fintype.card U - 1) * S.card ≤ 2 * (∑ f : U, cut S f.val) := by
    have h' := Finset.sum_le_sum hmin
    rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ← Finset.mul_sum] at h'
    apply le_trans h'
    apply Nat.mul_le_mul_left
    exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
  rw [Finset.card_erase_of_mem hy] at main
  have hbad := le_trans hlow main
  have pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨y, hy⟩
  have hu : 1 ≤ Fintype.card U := by omega
  have e1 : (Fintype.card U-1)*S.card + S.card = Fintype.card U * S.card := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hu]
  have e2 : (S.card-1)*Fintype.card U + Fintype.card U = Fintype.card U * S.card := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel pos, Nat.mul_comm]
  omega

/-- The selected points inside a maximum-intersection hyperplane span it,
and the cut size obeys both DP bounds. -/
theorem choose_hyperplane (S : Finset V) (hs : S.Nonempty)
    (hspan : Submodule.span F₂ (S : Set V) = ⊤)
    (hsz : S.card < 2 ^ (rk V - 1)) :
    ∃ f : Dual₂ V, f ≠ 0 ∧
      Submodule.span F₂ (↑(S.filter fun x => f x = 0) : Set V) = LinearMap.ker f ∧
      1 ≤ cut S f ∧ cut S f ≤ S.card - rk V + 1 ∧ 2 * cut S f < S.card := by
  classical
  obtain ⟨g, hg, hgl⟩ := small_cut S hs hsz
  let := finite_space (Dual₂ V)
  let := Fintype.ofFinite (Dual₂ V)
  obtain ⟨f, hf, hm⟩ := Finset.exists_min_image (univ.erase (0 : Dual₂ V))
    (cut S) ⟨g, mem_erase.mpr ⟨hg, mem_univ _⟩⟩
  have hne := (mem_erase.mp hf).1
  have hm' (u : Dual₂ V) (hu : u ≠ 0) : cut S f ≤ cut S u :=
    hm u (mem_erase.mpr ⟨hu, mem_univ _⟩)
  have hsmall : 2 * cut S f < S.card :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (hm' g hg)) hgl
  obtain ⟨x,hx,hxf⟩ : ∃ x ∈ S, f x ≠ 0 := by
    by_contra h
    have hl : Submodule.span F₂ (S : Set V) ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      intro x hx
      exact LinearMap.mem_ker.mpr (by by_contra hn; exact h ⟨x,hx,hn⟩)
    rw [hspan] at hl
    exact hne (LinearMap.ker_eq_top.mp (top_le_iff.mp hl))
  have hpos : 1 ≤ cut S f := Finset.card_pos.mpr ⟨x, mem_filter.mpr ⟨hx,hxf⟩⟩
  let T := S.filter fun x => f x = 0
  let L := Submodule.span F₂ (T : Set V)
  have hle : L ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    intro z hz
    exact LinearMap.mem_ker.mpr (mem_filter.mp hz).2
  have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hne
  have heq : L = LinearMap.ker f := by
    by_contra hn
    have hd' := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hn)
    have hx0 : x ≠ 0 := by intro e; rw [e, map_zero] at hxf; contradiction
    let P := Submodule.span F₂ (insert x (T : Set V))
    have hlt : P < ⊤ := by
      apply lt_of_le_of_ne le_top
      intro eq
      have hxy : P = (F₂ ∙ x) ⊔ L := Submodule.span_insert x (T : Set V)
      have co := Submodule.finrank_sup_add_finrank_inf_eq (F₂ ∙ x) L
      rw [← hxy, eq, finrank_top, finrank_span_singleton hx0] at co
      omega
    obtain ⟨u,hu,hle'⟩ := P.exists_le_ker_of_lt_top hlt
    have hv : (S.filter fun z => u z ≠ 0) ⊂ S.filter fun z => f z ≠ 0 := by
      refine ⟨?_, fun h => ?_⟩
      · intro z hz
        obtain ⟨hz, hnz⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨hz, fun he => hnz (LinearMap.mem_ker.mp
          (hle' (Submodule.subset_span (Set.mem_insert_of_mem x
            (show z ∈ (T : Set V) from mem_filter.mpr ⟨hz, he⟩)))))⟩
      · have hx' := (mem_filter.mp (h (mem_filter.mpr ⟨hx, hxf⟩))).2
        exact hx' (LinearMap.mem_ker.mp (hle' (Submodule.subset_span (Set.mem_insert x _))))
    exact Nat.not_lt.mpr (hm' u hu) (Finset.card_lt_card hv)
  refine ⟨f, hne, heq, hpos, ?_, hsmall⟩
  have dimT : rk L ≤ T.card := by
    simpa only [Set.ncard_coe_finset] using
      (finrank_span_le_ncard (R := F₂) (T : Set V) T.finite_toSet)
  have hsum : T.card + cut S f = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (fun z => f z = 0)
  rw [heq] at dimT
  omega

/-- Specialised cut selection for the DP range of the seven-space argument. -/
theorem dp_step (S : Finset V) (hs : S.Nonempty)
    (hspan : Submodule.span F₂ (S : Set V) = ⊤)
    (hr : 5 ≤ rk V) (ht : S.card ≤ 14) :
    ∃ f : Dual₂ V, f ≠ 0 ∧
      Submodule.span F₂ (↑(S.filter fun x => f x = 0) : Set V) = LinearMap.ker f ∧
      1 ≤ cut S f ∧ cut S f ≤ S.card - rk V + 1 ∧ 2 * cut S f < S.card := by
  have hh : 2^4 ≤ 2^(rk V - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact choose_hyperplane S hs hspan (by omega)

end Erdos616Projective.SmallCut

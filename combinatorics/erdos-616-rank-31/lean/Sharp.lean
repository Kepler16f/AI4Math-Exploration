import Lower
import Prelude31
/-!
# Both threshold parameters of the rank-31 witness are sharp

The 37-point example was explicitly given for general 5x+1 by Stone
(Erdos-616-rank-26/geometry.md, §1). The 19-point core with 18 private
vertices per edge uses the Erdős-Hajnal-Tuza construction.
No upper-bound theorem or computer certificate is used in this file.
-/

namespace Rank31Sharp
open Finset Rank31Lower
private theorem realize {n k p u : ℕ} (d : ℕ) (I : Finset (Finset (Fin n)))
    (hI : ∀ e ∈ I, e.card = k) (hp : I.card = p) (hp2 : 2 ≤ p)
    (hu : (I.biUnion id).card = u)
    (hno : ¬ ∃ x : Fin n, ∀ e ∈ I, x ∈ e) :
    ∃ S ⊆ family n k d, S.card = p ∧ (S.biUnion id).card = u + p*d ∧
      ¬ ∃ x, ∀ e ∈ S, x ∈ e := by
  let S := I.image (edge d)
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_image.mpr ⟨a, Finset.mem_powersetCard.mpr ⟨subset_univ _, hI a ha⟩, rfl⟩
  · exact (Finset.card_image_of_injective I edge_injective).trans hp
  · dsimp only [S]
    rw [union_eq, Finset.card_disjSum, hu, Finset.card_product, hp,
        Finset.card_univ, Fintype.card_fin]
  · rintro ⟨x, hx⟩
    have hx' : ∀ a ∈ I, x ∈ edge d a :=
      fun a ha => hx _ (Finset.mem_image_of_mem (edge d) ha)
    cases x with
    | inl a =>
      exact hno ⟨a, fun e he => Finset.inl_mem_disjSum.mp (hx' e he)⟩
    | inr b =>
      have h : ∀ a ∈ I, b.1 = a := by
        intro a ha
        exact Finset.mem_singleton.mp (Finset.mem_product.mp
          (Finset.inr_mem_disjSum.mp (hx' a ha))).1
      have hle : I.card ≤ 1 := Finset.card_le_one.mpr
        fun a ha c hc => (h a ha).symm.trans (h c hc)
      omega

private def row19 (i : Fin 4) : Finset (Fin 19) :=
  univ.filter fun x => x.val < 18 ∧
    (x.val < min (5*i.val) 13 ∨ x.val ≥ min (5*i.val) 13 + 5)
private def row37 (i : Fin 7) : Finset (Fin 37) :=
  univ.filter fun x => x.val < min (6*i.val) 31 ∨ x.val ≥ min (6*i.val) 31 + 6
private def blocks19 := univ.image row19
private def blocks37 := univ.image row37
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem four :
    ∃ S ⊆ family 19 13 18, S.card = 4 ∧ (S.biUnion id).card = 90 ∧
      ¬ ∃ x, ∀ e ∈ S, x ∈ e :=
  realize (k:=13) (u:=18) (p:=4) 18 blocks19
    (by simp only [blocks19, Finset.forall_mem_image, Finset.mem_univ, true_implies]; decide)
    (by decide) (by decide) (by decide)
    (by simp only [blocks19, Finset.forall_mem_image, Finset.mem_univ, true_implies]; decide)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem seven :
    ∃ S ⊆ family 37 31 0, S.card = 7 ∧ (S.biUnion id).card = 37 ∧
      ¬ ∃ x, ∀ e ∈ S, x ∈ e :=
  realize (k:=31) (u:=37) (p:=7) 0 blocks37
    (by simp only [blocks37, Finset.forall_mem_image, Finset.mem_univ, true_implies]; decide)
    (by decide) (by decide) (by decide)
    (by simp only [blocks37, Finset.forall_mem_image, Finset.mem_univ, true_implies]; decide)

/-- The same local test as Rank31.Local with variable bounds. -/
def Test {α : Type*} [DecidableEq α] (a b : ℕ) (F : Set (Finset α)) : Prop :=
  ∀ S : Finset (Finset α), (∀ E ∈ S, E ∈ F) → S.Nonempty →
    S.card ≤ a → (S.biUnion id).card ≤ b → ∃ x, ∀ E ∈ S, x ∈ E

theorem same_test {α : Type*} [DecidableEq α] (F : Set (Finset α)) :
    Test 7 90 F ↔ Rank31.Local F := Iff.rfl

private theorem no_test {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {p q : ℕ}
    (hp : 0 < p) (hp' : p ≤ 7) (hq : q ≤ 90)
    (bad : ∃ S ⊆ F, S.card = p ∧ (S.biUnion id).card = q ∧ ¬ ∃ x, ∀ e ∈ S, x ∈ e) :
    ¬ Rank31.Local (↑F : Set (Finset α)) := by
  obtain ⟨S,hsub,hp0,hq0,hx⟩ := bad
  intro h
  exact hx (h S (fun _ hE => hsub hE) (Finset.card_pos.mp (by omega))
    (by omega) (by omega))

/-- Uniform rank 31, transversal number exactly seven, passes the weakened
test but not the original one. -/
def Tight {α : Type*} [DecidableEq α] (a b : ℕ) (F : Set (Finset α)) : Prop :=
  Rank31.Uniform F ∧ Rank31.Avoids F ∧
  (∃ T : Finset α, T.card = 7 ∧ Rank31.Hits T F) ∧
  Test a b F ∧ ¬ Rank31.Local F

private theorem tight {n k d a b : ℕ}
    (hk : 0 < k) (hkn : k ≤ n) (hn : n - k + 1 = 7) (hr : k + d = 31)
    (ht : Test a b (↑(family n k d) : Set (Finset (Vertex n d))))
    (hf : ¬ Rank31.Local (↑(family n k d) : Set (Finset (Vertex n d)))) :
    Tight a b (↑(family n k d) : Set (Finset (Vertex n d))) := by
  obtain ⟨⟨T,hT,hts⟩,minT⟩ := Rank31Lower.tau (d:=d) hk hkn
  refine ⟨fun _ he => (Rank31Lower.uniform he).trans hr, ?_, ?_, ht, hf⟩
  · intro X hX
    by_contra! h
    have hc : Rank31Lower.Hits (family n k d) X := by
      intro e he
      exact Finset.not_disjoint_iff.mp (fun hd => h e he hd.symm)
    have := minT X hc
    omega
  · exact ⟨T,hT.trans hn, fun e he =>
      (by obtain ⟨x,hx,hxe⟩ := hts e he; exact ⟨x,mem_inter.mpr ⟨hx,hxe⟩⟩)⟩

/-- The seven-edge cutoff cannot be reduced even with no limit on vertices.
This is the x = 6 example in Stone's rank-26 geometry note, §1. -/
theorem membersSharp (b : ℕ) :
    Tight 6 b (↑(family 37 31 0) : Set (Finset (Vertex 37 0))) := by
  apply tight (by decide) (by decide) (by decide) (by decide)
  · intro S h hne hs _
    exact Rank31Lower.localSix S (fun _ he => h _ he) hne hs
  · exact no_test (by decide) (by decide) (by decide) seven

/-- The ninety-vertex cutoff cannot be reduced even with no limit on
members. This is an instance of the EHT private-padding construction. -/
theorem verticesSharp (a : ℕ) :
    Tight a 89 (↑(family 19 13 18) : Set (Finset (Vertex 19 18))) := by
  apply tight (by decide) (by decide) (by decide) (by decide)
  · intro S h hne _ hu
    exact Rank31Lower.local89 S (fun _ he => h _ he) hne hu
  · exact no_test (by decide) (by decide) (by decide) four


/-- The universal upper-bound question with two independent local budgets.
It suffices to use small types to witness failures. -/
def Valid (a b : ℕ) : Prop :=
  ∀ {α : Type} [DecidableEq α] {F : Set (Finset α)}, Rank31.Uniform F →
    Test a b F → ∃ T : Finset α, T.card ≤ 6 ∧ Rank31.Hits T F

private theorem test_mono {α : Type*} [DecidableEq α] {F : Set (Finset α)}
    {a b a' b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (h : Test a' b' F) :
    Test a b F :=
  fun S hS hne h₁ h₂ => h S hS hne (h₁.trans ha) (h₂.trans hb)

private theorem invalidate {α : Type} [DecidableEq α] {F : Set (Finset α)}
    {a b : ℕ} (hu : Rank31.Uniform F) (hav : Rank31.Avoids F) (h : Test a b F) :
    ¬ Valid a b := by
  intro hv
  obtain ⟨T,ht,hit⟩ := hv hu h
  obtain ⟨e,he,dis⟩ := hav T ht
  obtain ⟨x,hx⟩ := hit e he
  exact disjoint_left.mp dis (mem_inter.mp hx).2 (mem_inter.mp hx).1

/-- No smaller cutoff is possible, independently of the upper theorem. -/
theorem necessary {a b : ℕ} (h : Valid a b) : 7 ≤ a ∧ 90 ≤ b := by
  constructor
  · by_contra! ha
    obtain ⟨hu,hav,_,ht,_⟩ := membersSharp b
    exact invalidate hu hav (test_mono (by omega : a ≤ 6) le_rfl ht) h
  · by_contra! hb
    obtain ⟨hu,hav,_,ht,_⟩ := verticesSharp a
    exact invalidate hu hav (test_mono le_rfl (by omega : b ≤ 89) ht) h

/-- The entire two-parameter classification follows from the (7,90) upper
bound. The forward direction uses no such upper-bound hypothesis. -/
theorem parameter_iff (base : Valid 7 90) (a b : ℕ) :
    Valid a b ↔ 7 ≤ a ∧ 90 ≤ b := by
  refine ⟨necessary, ?_⟩
  rintro ⟨ha,hb⟩ α inst F hu hL
  exact base hu (test_mono ha hb hL)

end Rank31Sharp

#print axioms Rank31Sharp.four
#print axioms Rank31Sharp.seven
#print axioms Rank31Sharp.membersSharp
#print axioms Rank31Sharp.verticesSharp
#print axioms Rank31Sharp.necessary
#print axioms Rank31Sharp.parameter_iff


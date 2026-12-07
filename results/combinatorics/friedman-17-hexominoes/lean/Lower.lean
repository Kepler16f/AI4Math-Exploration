import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Relation
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum

/-!
# Area bounds for distinguishing frames

Cells form an arbitrary type `X`. A permitted motion is a permutation of the
cells satisfying `M`; thus images, disjointness and all cardinalities below
are actual finite sets. For the free polyomino problem, `M` consists of lattice
translations composed with dihedral symmetries and `admissible` consists of
nonempty edge-connected sets of cells.

The main lower bound accepts an admissible subshape `Q ⊆ P` with exactly
one fewer cell. The final section constructs such a connected deletion
directly from finite path connectivity for any symmetric adjacency relation,
then specializes to the square grid.
-/

namespace F17.Lower

open scoped BigOperators

variable {X : Type*} [DecidableEq X]

/-- Translated/rotated/reflected copies, for any specified motion relation. -/
def Congruent (M : Equiv.Perm X → Prop) (P Q : Finset X) : Prop :=
  ∃ g, M g ∧ P.map g.toEmbedding = Q

omit [DecidableEq X] in
theorem Congruent.card_eq {M : Equiv.Perm X → Prop} {P Q : Finset X}
    (h : Congruent M P Q) : P.card = Q.card := by
  rcases h with ⟨g, hg, rfl⟩
  simp

/-- A specified finite family of pairwise disjoint copies of `P` inside `F`. -/
structure Packing (M : Equiv.Perm X → Prop) (F P : Finset X) (t : ℕ) where
  motion : Fin t → Equiv.Perm X
  legal : ∀ i, M (motion i)
  inside : ∀ i, P.map (motion i).toEmbedding ⊆ F
  separated : Pairwise fun i j =>
    Disjoint (P.map (motion i).toEmbedding) (P.map (motion j).toEmbedding)

namespace Packing

variable {M : Equiv.Perm X → Prop} {F P Q : Finset X} {t : ℕ}

/-- The actual occupied cells of a packing. -/
def occupied (p : Packing M F P t) : Finset X :=
  Finset.univ.biUnion fun i => P.map (p.motion i).toEmbedding

theorem occupied_subset (p : Packing M F P t) :
    p.occupied ⊆ F := by
  intro x hx
  rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hx⟩
  exact p.inside i hx

theorem occupied_card (p : Packing M F P t) :
    p.occupied.card = t * P.card := by
  unfold occupied
  rw [Finset.card_biUnion]
  · simp
  · intro i _ j _ hij
    exact p.separated hij

theorem card_mul_le (p : Packing M F P t) : t * P.card ≤ F.card := by
  rw [← p.occupied_card]
  exact Finset.card_le_card p.occupied_subset

/-- Keeping only subshape cells in each copy preserves all disjointness. -/
def restrict (p : Packing M F P t) (h : Q ⊆ P) : Packing M F Q t where
  motion := p.motion
  legal := p.legal
  inside i := (Finset.map_subset_map.mpr h).trans (p.inside i)
  separated := by
    intro i j hij
    exact Disjoint.mono (Finset.map_subset_map.mpr h)
      (Finset.map_subset_map.mpr h) (p.separated hij)

end Packing

def Packs (M : Equiv.Perm X → Prop) (F P : Finset X) (t : ℕ) : Prop :=
  Nonempty (Packing M F P t)

/-- Exact packing number, expressed as both a witness and an upper bound. -/
def IsMaximum (M : Equiv.Perm X → Prop) (F P : Finset X) (t : ℕ) : Prop :=
  Packs M F P t ∧ ∀ u, Packs M F P u → u ≤ t

/-- Uniqueness of the positive packing number is only up to congruence. -/
structure Distinguishes (M : Equiv.Perm X → Prop) (admissible : Finset X → Prop)
    (F P : Finset X) (t : ℕ) : Prop where
  frame_admissible : admissible F
  target_admissible : admissible P
  positive : 0 < t
  max : IsMaximum M F P t
  only : ∀ Q, admissible Q → IsMaximum M F Q t → Congruent M Q P

variable {M : Equiv.Perm X → Prop} {F P Q : Finset X} {t : ℕ}
variable {admissible : Finset X → Prop}

omit [DecidableEq X] in
theorem packs_zero : Packs M F P 0 := by
  refine ⟨⟨fun i => Fin.elim0 i, ?_, ?_, ?_⟩⟩
  · intro i
    exact Fin.elim0 i
  · intro i
    exact Fin.elim0 i
  · intro i
    exact Fin.elim0 i

theorem packs_card_mul_le (h : Packs M F P t) : t * P.card ≤ F.card :=
  h.elim Packing.card_mul_le

omit [DecidableEq X] in
theorem packs_restrict (h : Packs M F P t) (hQ : Q ⊆ P) :
    Packs M F Q t :=
  h.elim fun p => ⟨p.restrict hQ⟩

/-- The maximum exists for every nonempty shape in a finite frame. -/
theorem exists_isMaximum (hp : 0 < P.card) : ∃ t, IsMaximum M F P t := by
  classical
  refine ⟨Nat.findGreatest (Packs M F P) F.card, ?_, ?_⟩
  · exact Nat.findGreatest_spec (Nat.zero_le _) packs_zero
  · intro u hu
    apply Nat.le_findGreatest _ hu
    have h₁ : u * 1 ≤ u * P.card := Nat.mul_le_mul_left _ (by omega)
    rw [mul_one] at h₁
    exact h₁.trans (packs_card_mul_le hu)

theorem self_isMaximum_one (hId : M (Equiv.refl X)) (hF : 0 < F.card) :
    IsMaximum M F F 1 := by
  constructor
  · refine ⟨⟨fun _ => Equiv.refl X, fun _ => hId, ?_, ?_⟩⟩
    · intro i
      simp
    · intro i j hij
      have heq : i = j := Subsingleton.elim _ _
      contradiction
  · intro u hu
    have h := packs_card_mul_le hu
    exact Nat.le_of_mul_le_mul_right (by simpa using h) hF

/-- One copy cannot distinguish a target of at least three cells. -/
theorem multiplicity_ge_two
    (hId : M (Equiv.refl X)) (h : Distinguishes M admissible F P t)
    (hk : 3 ≤ P.card) (hQ : Q ⊆ P) (hQa : admissible Q)
    (hQc : Q.card + 1 = P.card) : 2 ≤ t := by
  by_contra ht
  have ht1 : t = 1 := by have := h.positive; omega
  subst t
  have hF : 0 < F.card := by
    have hc := packs_card_mul_le h.max.1
    simp at hc
    omega
  have hFP : F.card = P.card :=
    (h.only F h.frame_admissible (self_isMaximum_one hId hF)).card_eq
  have hm : IsMaximum M F Q 1 := by
    refine ⟨packs_restrict h.max.1 hQ, ?_⟩
    intro u hu
    by_contra hh
    have h₂ : 2 * Q.card ≤ u * Q.card := Nat.mul_le_mul_right _ (by omega)
    have hqf := h₂.trans (packs_card_mul_le hu)
    omega
  have hc := (h.only Q hQa hm).card_eq
  omega

/-- The deletion must pack at least one more copy than the distinguished target. -/
theorem deletion_packs_more
    (h : Distinguishes M admissible F P t) (hQ : Q ⊆ P)
    (hQa : admissible Q) (hQc : Q.card + 1 = P.card) (hQp : 0 < Q.card) :
    ∃ u, t + 1 ≤ u ∧ IsMaximum M F Q u := by
  obtain ⟨u,hu⟩ := exists_isMaximum (M := M) (F := F) hQp
  have hle := hu.2 t (packs_restrict h.max.1 hQ)
  have hne : u ≠ t := by
    intro he
    have hc := (h.only Q hQa (he ▸ hu)).card_eq
    omega
  exact ⟨u, by omega, hu⟩

theorem target_area_bound (h : Distinguishes M admissible F P t) :
    t * P.card ≤ F.card :=
  packs_card_mul_le h.max.1

theorem deletion_area_bound
    (h : Distinguishes M admissible F P t) (hQ : Q ⊆ P)
    (hQa : admissible Q) (hQc : Q.card + 1 = P.card) (hQp : 0 < Q.card) :
    (t+1) * (P.card-1) ≤ F.card := by
  obtain ⟨u,htu,hu⟩ := deletion_packs_more h hQ hQa hQc hQp
  have hc : P.card-1 = Q.card := by omega
  rw [hc]
  exact (Nat.mul_le_mul_right _ htu).trans (packs_card_mul_le hu.1)

theorem area_bound
    (h : Distinguishes M admissible F P t) (hQ : Q ⊆ P)
    (hQa : admissible Q) (hQc : Q.card + 1 = P.card) (hQp : 0 < Q.card) :
    max (t * P.card) ((t+1) * (P.card-1)) ≤ F.card :=
  max_le (target_area_bound h) (deletion_area_bound h hQ hQa hQc hQp)

theorem three_times_deletion_area
    (hId : M (Equiv.refl X)) (h : Distinguishes M admissible F P t)
    (hk : 3 ≤ P.card) (hQ : Q ⊆ P) (hQa : admissible Q)
    (hQc : Q.card + 1 = P.card) :
    3 * (P.card-1) ≤ F.card := by
  have ht := multiplicity_ge_two hId h hk hQ hQa hQc
  exact (Nat.mul_le_mul_right _ (by omega : 3 ≤ t+1)).trans
    (deletion_area_bound h hQ hQa hQc (by omega))

/-- Equality frames really are tiled by three copies of the chosen deletion. -/
theorem deletion_tiles_at_equality
    (hId : M (Equiv.refl X)) (h : Distinguishes M admissible F P t)
    (hk : 3 ≤ P.card) (hQ : Q ⊆ P) (hQa : admissible Q)
    (hQc : Q.card + 1 = P.card) (hA : F.card = 3 * (P.card-1)) :
    ∃ p : Packing M F Q 3, p.occupied = F := by
  have ht := multiplicity_ge_two hId h hk hQ hQa hQc
  have hQp : 0 < Q.card := by omega
  obtain ⟨u, htu, hu⟩ := deletion_packs_more h hQ hQa hQc hQp
  have hcq : P.card-1 = Q.card := by omega
  have hmul := packs_card_mul_le hu.1
  rw [hA,hcq] at hmul
  have hu3 : u = 3 := by
    have hu_le : u ≤ 3 := Nat.le_of_mul_le_mul_right hmul hQp
    omega
  subst u
  obtain ⟨p⟩ := hu.1
  refine ⟨p, Finset.eq_of_subset_of_card_le p.occupied_subset ?_⟩
  rw [p.occupied_card,hA,hcq]

/-- Specialization: no hexomino is distinguished below area 15. -/
theorem hexomino_area_ge_fifteen
    (hId : M (Equiv.refl X)) (h : Distinguishes M admissible F P t)
    (hk : P.card = 6) (hQ : Q ⊆ P) (hQa : admissible Q)
    (hQc : Q.card = 5) : 15 ≤ F.card := by
  simpa [hk] using three_times_deletion_area hId h (by omega) hQ hQa (by omega)

/-- Specialization: at any area below 20 only multiplicity two can work. -/
theorem hexomino_multiplicity_below_twenty
    (hId : M (Equiv.refl X)) (h : Distinguishes M admissible F P t)
    (hk : P.card = 6) (hQ : Q ⊆ P) (hQa : admissible Q)
    (hQc : Q.card = 5) (hA : F.card < 20) : t = 2 := by
  have ht2 := multiplicity_ge_two hId h (by omega) hQ hQa (by omega)
  have hb := deletion_area_bound h hQ hQa (by omega) (by omega)
  rw [hk] at hb
  norm_num at hb
  omega

/-- Specialization useful at areas 20 and 21: only multiplicities two and
three can work. In fact the conclusion holds at every area below 25. -/
theorem hexomino_multiplicity_below_twentyfive
    (hId : M (Equiv.refl X)) (h : Distinguishes M admissible F P t)
    (hk : P.card = 6) (hQ : Q ⊆ P) (hQa : admissible Q)
    (hQc : Q.card = 5) (hA : F.card < 25) : t = 2 ∨ t = 3 := by
  have ht2 := multiplicity_ge_two hId h (by omega) hQ hQa (by omega)
  have hb := deletion_area_bound h hQ hQa (by omega) (by omega)
  rw [hk] at hb
  norm_num at hb
  omega


/-! ## Constructing a connected deletion -/

/-- Paths use only cells of the given finite shape. -/
def InternalEdge (adj : X → X → Prop) (S : Finset X) (a b : X) : Prop :=
  a ∈ S ∧ b ∈ S ∧ adj a b

def Connected (adj : X → X → Prop) (S : Finset X) : Prop :=
  S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (InternalEdge adj S) x y

omit [DecidableEq X] in
private theorem internalPath_stays {adj : X → X → Prop} {R S : Finset X} {a b : X}
    (h : Relation.ReflTransGen (InternalEdge adj R) a b) (ha : a ∈ S)
    (hstay : ∀ x y, x ∈ S → InternalEdge adj R x y → y ∈ S) : b ∈ S := by
  induction h with
  | refl => exact ha
  | tail _ hstep ih => exact hstay _ _ ih hstep

omit [DecidableEq X] in
private theorem edge_crosses {adj : X → X → Prop} {R S : Finset X}
    (hR : Connected adj R) (hSR : S ⊆ R) (hS : S.Nonempty)
    (hlt : S.card < R.card) :
    ∃ x ∈ S, ∃ y ∈ R, y ∉ S ∧ adj x y := by
  obtain ⟨x,hx⟩ := hS
  obtain ⟨y,hyR,hyS⟩ := Finset.exists_mem_not_mem_of_card_lt_card hlt
  by_contra h
  apply hyS
  refine internalPath_stays (hR.2 x (hSR hx) y hyR) hx ?_
  intro a b ha hb
  by_contra hn
  exact h ⟨a,ha,b,hb.2.1,hn,hb.2.2⟩

private theorem Connected.insert_of_adj {adj : X → X → Prop} {S : Finset X} {a b : X}
    (h : Connected adj S) (hsym : Symmetric adj) (ha : a ∈ S) (hab : adj a b) :
    Connected adj (insert b S) := by
  have hSA : ∀ {x}, x ∈ S → x ∈ insert b S :=
    fun hx => Finset.mem_insert_of_mem hx
  have haI : a ∈ insert b S := hSA ha
  have hbI : b ∈ insert b S := Finset.mem_insert_self _ _
  have hsEdge : Symmetric (InternalEdge adj (insert b S)) :=
    fun _ _ he => ⟨he.2.1,he.1,hsym he.2.2⟩
  have hreach : ∀ x ∈ insert b S, Relation.ReflTransGen (InternalEdge adj (insert b S)) x a := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Relation.ReflTransGen.single ⟨hbI,haI,hsym hab⟩
    · apply Relation.ReflTransGen.mono (r := InternalEdge adj S)
        (fun u v hu => ⟨hSA hu.1,hSA hu.2.1,hu.2.2⟩)
      exact h.2 x hx a ha
  refine ⟨⟨b,hbI⟩,?_⟩
  intro x hx y hy
  exact (hreach x hx).trans
    (Relation.ReflTransGen.symmetric hsEdge (hreach y hy))

/-- A connected finite set has connected subsets of every positive smaller
cardinality. The construction grows one vertex across a crossing edge. -/
theorem exists_connected_subset_card {adj : X → X → Prop} {R : Finset X}
    (hR : Connected adj R) (hsym : Symmetric adj) (n : ℕ) :
    0 < n → n ≤ R.card →
    ∃ S ⊆ R, S.card = n ∧ Connected adj S := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro hn hnR
    by_cases hz : n = 0
    · subst n
      obtain ⟨x,hx⟩ := hR.1
      refine ⟨{x},by simpa using hx,by simp,⟨⟨x,by simp⟩,?_⟩⟩
      intro a ha b hb
      obtain rfl := Finset.mem_singleton.mp ha
      obtain rfl := Finset.mem_singleton.mp hb
      exact Relation.ReflTransGen.refl
    · obtain ⟨S,hSR,hSc,hS⟩ := ih (by omega) (by omega)
      obtain ⟨a,ha,b,hbR,hbS,hab⟩ := edge_crosses hR hSR hS.1 (by omega)
      refine ⟨insert b S, ?_, ?_, hS.insert_of_adj hsym ha hab⟩
      · exact Finset.insert_subset hbR hSR
      · rw [Finset.card_insert_of_not_mem hbS, hSc]

theorem connected_deletion_exists {adj : X → X → Prop} {P : Finset X}
    (hp : Connected adj P) (hsym : Symmetric adj) (hn : 2 ≤ P.card) :
    ∃ x ∈ P, Connected adj (P.erase x) := by
  obtain ⟨S,hSP,hSc,hS⟩ :=
    exists_connected_subset_card hp hsym (P.card-1) (by omega) (by omega)
  obtain ⟨x,hxP,hxS⟩ := Finset.exists_mem_not_mem_of_card_lt_card
    (show S.card < P.card by omega)
  have hsub : S ⊆ P.erase x := by
    intro a ha
    exact Finset.mem_erase.mpr ⟨fun he => hxS (he ▸ ha),hSP ha⟩
  have heq : S = P.erase x := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_erase_of_mem hxP, hSc]
  exact ⟨x,hxP,heq ▸ hS⟩

/-- The lower bound with no hypothetical deletion: adjacency is symmetric and
admissible shapes are precisely the edge-connected finite sets. -/
theorem connected_frame_area_bound {adj : X → X → Prop}
    (hId : M (Equiv.refl X)) (hsym : Symmetric adj)
    (h : Distinguishes M (Connected adj) F P t) (hk : 3 ≤ P.card) :
    3 * (P.card-1) ≤ F.card := by
  obtain ⟨x,hx,hconn⟩ := connected_deletion_exists h.target_admissible hsym (by omega)
  apply three_times_deletion_area hId h hk (Finset.erase_subset _ _) hconn
  rw [Finset.card_erase_of_mem hx]
  omega


/-- Edge adjacency of square-grid cells. -/
def SquareAdj (p q : ℤ × ℤ) : Prop :=
  |p.1 - q.1| + |p.2 - q.2| = 1

theorem squareAdj_symmetric : Symmetric SquareAdj := by
  intro p q h
  unfold SquareAdj at *
  rw [abs_sub_comm q.1 p.1, abs_sub_comm q.2 p.2]
  exact h

/-- Grid specialization used to reduce the hexomino searches to the indicated
multiplicities. The legal motions `M` must include the identity; they can be
chosen to be the free lattice isometries. -/
theorem square_hexomino_search_bounds
    {M : Equiv.Perm (ℤ × ℤ) → Prop} {F P : Finset (ℤ × ℤ)} {t : ℕ}
    (hId : M (Equiv.refl (ℤ × ℤ)))
    (h : Distinguishes M (Connected SquareAdj) F P t) (hk : P.card = 6) :
    15 ≤ F.card ∧
      (F.card < 20 → t = 2) ∧
      (F.card < 25 → t = 2 ∨ t = 3) := by
  obtain ⟨x,hx,hconn⟩ :=
    connected_deletion_exists h.target_admissible squareAdj_symmetric (by omega)
  have hQc : (P.erase x).card = 5 := by
    rw [Finset.card_erase_of_mem hx, hk]
  have hsub := Finset.erase_subset x P
  exact ⟨hexomino_area_ge_fifteen hId h hk hsub hconn hQc,
    hexomino_multiplicity_below_twenty hId h hk hsub hconn hQc,
    hexomino_multiplicity_below_twentyfive hId h hk hsub hconn hQc⟩

/-- At area 15 every connected five-cell subshape of a hexomino tiles the
frame in three copies. -/
theorem square_hexomino_fifteen_tiles
    {M : Equiv.Perm (ℤ × ℤ) → Prop} {F P Q : Finset (ℤ × ℤ)} {t : ℕ}
    (hId : M (Equiv.refl (ℤ × ℤ)))
    (h : Distinguishes M (Connected SquareAdj) F P t) (hk : P.card = 6)
    (hA : F.card = 15) (hQ : Q ⊆ P) (hQconn : Connected SquareAdj Q) (hQc : Q.card = 5) :
    ∃ p : Packing M F Q 3, p.occupied = F :=
  deletion_tiles_at_equality hId h (by omega) hQ hQconn (by omega) (by omega)

end F17.Lower



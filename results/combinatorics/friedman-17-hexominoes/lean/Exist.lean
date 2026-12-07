import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Arithmetic and local seam lemmas for the reservoir existence construction.
The finite incidence inequalities are explicit hypotheses: these lemmas do not
build a plane tiling or claim that a given free polyomino admits one.
-/

namespace Friedman17.Exist

/-- Eventual strict upper comparison for a fixed-width box expansion. -/
theorem upper_window {U V c : ℕ} (hUV : U < V) :
    ∃ N : ℕ, c ≤ N ∧ U*(N+c)^2 < V*N^2 := by
  let N := 3*U*c+c+1
  have hNc : c ≤ N := by dsimp [N]; omega
  have hN : 0 < N := by dsimp [N]; omega
  have hN' : 3*U*c < N := by dsimp [N]; omega
  refine ⟨N,hNc,?_⟩
  have hcc := Nat.mul_le_mul_right c hNc
  have hW : (N+c)^2 ≤ N^2+3*N*c := by
    calc
      (N+c)^2 = N^2+2*N*c+c*c := by ring
      _ ≤ N^2+2*N*c+N*c := Nat.add_le_add_left hcc _
      _ = N^2+3*N*c := by ring
  calc
    U*(N+c)^2 ≤ U*(N^2+3*N*c) := Nat.mul_le_mul_left U hW
    _ = U*N^2+(3*U*c)*N := by ring
    _ < U*N^2+N*N := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hN' hN) _
    _ = (U+1)*N^2 := by ring
    _ ≤ V*N^2 := Nat.mul_le_mul_right _ hUV

/-- Eventual strict lower comparison for a fixed-width box contraction. -/
theorem lower_window {U V c : ℕ} (hUV : U < V) :
    ∃ N : ℕ, c ≤ N ∧ U*N^2 < V*(N-c)^2 := by
  let N := 2*V*c+c+1
  have hNc : c ≤ N := by dsimp [N]; omega
  have hN : 0 < N := by dsimp [N]; omega
  have hN' : 2*V*c < N := by dsimp [N]; omega
  refine ⟨N,hNc,?_⟩
  have hW : N^2 ≤ (N-c)^2+2*c*N := by
    calc
      N^2 = ((N-c)+c)^2 := congrArg (fun z : ℕ => z^2) (Nat.sub_add_cancel hNc).symm
      _ = (N-c)^2+2*c*(N-c)+c*c := by ring
      _ ≤ (N-c)^2+2*c*(N-c)+2*c*c := by nlinarith [Nat.zero_le (c*c)]
      _ = (N-c)^2+2*c*((N-c)+c) := by ring
      _ = (N-c)^2+2*c*N := by rw [Nat.sub_add_cancel hNc]
  have hL : V*N^2 ≤ V*(N-c)^2+(2*V*c)*N := by
    calc
      _ ≤ V*((N-c)^2+2*c*N) := Nat.mul_le_mul_left V hW
      _ = _ := by ring
  have hs : (2*V*c)*N < N^2 := by
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_right hN' hN
  have ht : U*N^2+N^2 ≤ V*N^2 := by
    calc
      _ = (U+1)*N^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hUV
  omega

open scoped BigOperators

/-- Abstract upper incidence average over arbitrary finite growing square windows.
The hypothesis is precisely the double-counting upper bound after multiplying
by the tile's area k. No periodicity of the count function is assumed. -/
theorem averaging_upper {k U c b : ℕ}
    (f : (N : ℕ) → Fin (N^2) → ℕ)
    (hgap : U < k*(b+1))
    (hinc : ∀ N, c ≤ N → k*(∑ a : Fin (N^2), f N a) ≤ U*(N+c)^2) :
    ∃ N, ∃ a : Fin (N^2), f N a ≤ b := by
  obtain ⟨N,hN,hbox⟩ := upper_window (c := c) hgap
  by_contra h
  push_neg at h
  have hsum : N^2*(b+1) ≤ ∑ a : Fin (N^2), f N a := by
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      (fun a (_ : a ∈ Finset.univ) => Nat.succ_le_of_lt (h N a)))
  have h' := Nat.mul_le_mul_left k hsum
  have hi := hinc N hN
  rw [show k*(N^2*(b+1)) = (k*(b+1))*N^2 by ring] at h'
  omega

/-- Abstract lower incidence average. An integer threshold b is exceeded at
some origin when the limiting rational average is strictly greater than b. -/
theorem averaging_lower {k U c b : ℕ}
    (f : (N : ℕ) → Fin (N^2) → ℕ)
    (hgap : k*b < U)
    (hinc : ∀ N, c ≤ N → U*(N-c)^2 ≤ k*(∑ a : Fin (N^2), f N a)) :
    ∃ N, ∃ a : Fin (N^2), b < f N a := by
  obtain ⟨N,hN,hbox⟩ := lower_window (c := c) hgap
  by_contra h
  push_neg at h
  have hsum : (∑ a : Fin (N^2), f N a) ≤ N^2*b := by
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      (fun a (_ : a ∈ Finset.univ) => h N a))
  have h' := Nat.mul_le_mul_left k hsum
  have hi := hinc N hN
  rw [show k*(N^2*b) = (k*b)*N^2 by ring] at h'
  omega

/-- The exact positive margin in the rational reservoir comparison. -/
theorem reservoir_cross_gap {d L : ℤ} (hd : 2 ≤ d) (hL : L = 2*d^2) :
    d*(L^2+d*L+d+1) < (d+1)*(L^2-(d-1)*L) := by
  have hEq : (d+1)*(L^2-(d-1)*L) - d*(L^2+d*L+d+1) = d*(d-1) := by
    rw [hL]
    ring
  have hp : 0 < d*(d-1) := mul_pos (by omega) (by omega)
  omega

/-- The smaller tile count r is strictly larger than the p+1 copies of the
target that can fill its chosen reservoir and the attached last tile. -/
theorem reservoir_counts_separated {k q L p r : ℕ}
    (hk : 3 ≤ k) (hq : q < k) (hL : L = 2*(k-1)^2)
    (hp : k*p ≤ L^2+(k-1)*L)
    (hr : L^2-(k-2)*L ≤ q*r) :
    p+1 < r := by
  have k₁ : (1 : ℕ) ≤ k := by omega
  have k₂ : (2 : ℕ) ≤ k := by omega
  have hkZ : (3 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  have hqZ : (q : ℤ) ≤ (k : ℤ)-1 := by
    have h : q ≤ k-1 := by omega
    exact_mod_cast h
  have hLZ : (L : ℤ) = 2*((k : ℤ)-1)^2 := by
    exact_mod_cast hL
  have hsmall : L^2 ≤ q*r+(k-2)*L := by omega
  have hsmallZ : (L : ℤ)^2 ≤ (q : ℤ)*(r : ℤ)+((k : ℤ)-2)*(L : ℤ) := by
    exact_mod_cast hsmall
  have hpZ : (k : ℤ)*(p : ℤ) ≤ (L : ℤ)^2+((k : ℤ)-1)*(L : ℤ) := by
    exact_mod_cast hp
  have hGap := reservoir_cross_gap (d := (k : ℤ)-1) (by omega) hLZ
  simp only [sub_add_cancel] at hGap
  by_contra hn
  push_neg at hn
  have hnZ : (r : ℤ) ≤ (p : ℤ)+1 := by exact_mod_cast hn
  have hQr := mul_le_mul_of_nonneg_right hqZ (by positivity : 0 ≤ (r : ℤ))
  have hRP := mul_le_mul_of_nonneg_left hnZ (by omega : 0 ≤ (k : ℤ)-1)
  have hUp : (k : ℤ)*((p : ℤ)+1) ≤
      (L : ℤ)^2+((k : ℤ)-1)*(L : ℤ)+(k : ℤ) := by nlinarith only [hpZ]
  have hLow : (L : ℤ)^2-((k : ℤ)-2)*(L : ℤ) ≤ ((k : ℤ)-1)*((p : ℤ)+1) := by
    omega
  have H₁ := mul_le_mul_of_nonneg_left hLow (by omega : 0 ≤ (k : ℤ))
  have H₂ := mul_le_mul_of_nonneg_left hUp (by omega : 0 ≤ (k : ℤ)-1)
  nlinarith only [hGap,H₁,H₂]

/-- The concrete count and area bounds relevant for the six-cell application. -/
theorem hexomino_reservoir_count {q p r : ℕ} (hq : q < 6)
    (hp : 6*p ≤ 2750) (hr : 2300 ≤ q*r) :
    p+1 ≤ 459 ∧ 460 ≤ r ∧ 6*(p+1) ≤ 2754 := by
  have h := Nat.mul_le_mul_right r (show q ≤ 5 by omega)
  omega



section Seam
variable {α : Type*} [DecidableEq α]

/-- A witness of edge connectivity formulated using walks with all vertices
in the indicated region. -/
def walkConnected (adj : α → α → Prop) (T : Finset α) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T,
    Relation.ReflTransGen (fun x y => x ∈ T ∧ y ∈ T ∧ adj x y) a b

private theorem first_cut_edge {adj : α → α → Prop} {T R : Finset α} {a b : α}
    (h : Relation.ReflTransGen (fun x y => x ∈ T ∧ y ∈ T ∧ adj x y) a b)
    (ha : a ∈ R) (hb : b ∉ R) :
    ∃ x ∈ T, ∃ y ∈ T, x ∈ R ∧ y ∉ R ∧ adj x y := by
  induction h with
  | refl => exact (hb ha).elim
  | @tail y z _ hstep ih =>
    by_cases hy : y ∈ R
    · exact ⟨y,hstep.1,z,hstep.2.1,hy,hb,hstep.2.2⟩
    · exact ih hy

/-- Every connected piece crossing a cut of one edge contains the distinguished
gate cell on the right side. -/
theorem crossing_contains_gate {adj : α → α → Prop} {T R P : Finset α} {gate : α}
    (hdis : Disjoint R P) (hsub : T ⊆ R ∪ P)
    (hconn : walkConnected adj T)
    (hgate : ∀ a ∈ R, ∀ b ∈ P, adj a b → b = gate)
    {a b : α} (ha : a ∈ T) (haR : a ∈ R) (hb : b ∈ T) (hbP : b ∈ P) :
    gate ∈ T := by
  have hn : b ∉ R := fun hR => (Finset.disjoint_left.mp hdis) hR hbP
  obtain ⟨x,hxT,y,hyT,hxR,hyR,haXY⟩ := first_cut_edge (hconn a ha b hb) haR hn
  have hyP : y ∈ P := (Finset.mem_union.mp (hsub hyT)).resolve_left hyR
  rwa [← hgate x hxR y hyP haXY]

/-- Pairwise disjoint tiles of the same area cover a frame if the area bound
is attained. -/
theorem saturated_pack_covers {F : Finset α} {tiles : Finset (Finset α)} {k : ℕ}
    (hsub : ∀ T ∈ tiles, T ⊆ F)
    (hcard : ∀ T ∈ tiles, T.card = k)
    (hdis : (↑tiles : Set (Finset α)).PairwiseDisjoint id)
    (harea : tiles.card*k = F.card) :
    tiles.biUnion id = F := by
  have hsmall : tiles.biUnion id ⊆ F := by
    intro a ha
    obtain ⟨T,hT,haT⟩ := Finset.mem_biUnion.mp ha
    exact hsub T hT haT
  apply Finset.eq_of_subset_of_card_le hsmall
  have hEq : (tiles.biUnion id).card = F.card := by
    rw [Finset.card_biUnion hdis]
    change ∑ T ∈ tiles, T.card = F.card
    rw [Finset.sum_congr rfl hcard]
    simp [harea]
  exact hEq.ge

/-- In a tiling with areas all equal to that of P, the right-hand region
separated by one gate must itself be one of the tiles. -/
theorem equal_area_tiling_contains_right {adj : α → α → Prop} {R P : Finset α}
    {gate : α} {tiles : Finset (Finset α)} (hgateP : gate ∈ P)
    (hcut : ∀ a ∈ R, ∀ b ∈ P, adj a b → b = gate)
    (hsep : Disjoint R P)
    (hcover : tiles.biUnion id = R ∪ P)
    (htile : ∀ T ∈ tiles, T ⊆ R ∪ P ∧ T.card = P.card ∧ walkConnected adj T)
    (hdis : ∀ U ∈ tiles, ∀ V ∈ tiles, U ≠ V → Disjoint U V) :
    P ∈ tiles := by
  have cover (a : α) (ha : a ∈ P) : ∃ T ∈ tiles, a ∈ T := by
    have h : a ∈ tiles.biUnion id := by
      rw [hcover]
      exact Finset.mem_union_right R ha
    exact Finset.mem_biUnion.mp h
  obtain ⟨U,hU,hUg⟩ := cover gate hgateP
  have hUdata := htile U hU
  by_cases hUP : U ⊆ P
  · have h := Finset.eq_of_subset_of_card_le hUP hUdata.2.1.ge
    exact h ▸ hU
  · have hPU : ¬ P ⊆ U := by
      intro hs
      have eq := Finset.eq_of_subset_of_card_le hs hUdata.2.1.le
      exact hUP (by rw [eq])
    obtain ⟨z,hzP,hzU⟩ := Finset.not_subset.mp hPU
    obtain ⟨V,hV,hzV⟩ := cover z hzP
    have hUV : U ≠ V := by
      intro h
      exact hzU (h.symm ▸ hzV)
    have hVdata := htile V hV
    have hVP : V ⊆ P := by
      intro x hxV
      by_contra hxP
      have hxR := (Finset.mem_union.mp (hVdata.1 hxV)).resolve_right hxP
      have hVg := crossing_contains_gate hsep hVdata.1 hVdata.2.2 hcut hxV hxR hzV hzP
      exact (Finset.disjoint_left.mp (hdis U hU V hV hUV)) hUg hVg
    have h := Finset.eq_of_subset_of_card_le hVP hVdata.2.1.ge
    exact h ▸ hV

end Seam

abbrev GridCell := ℤ × ℤ

def gridAdj (a b : GridCell) : Prop :=
  (a.2 = b.2 ∧ (a.1+1 = b.1 ∨ b.1+1 = a.1)) ∨
  (a.1 = b.1 ∧ (a.2+1 = b.2 ∨ b.2+1 = a.2))

/-- Align a topmost cell of the left frame's rightmost column with a bottommost
cell of the right piece's leftmost column: the sole possible seam is
from (0,0) to (1,0). -/
theorem grid_seam_unique {a b : GridCell}
    (ha : a.1 ≤ 0 ∧ (a.1 = 0 → a.2 ≤ 0))
    (hb : 1 ≤ b.1 ∧ (b.1 = 1 → 0 ≤ b.2))
    (hadj : gridAdj a b) :
    a = (0,0) ∧ b = (1,0) := by
  unfold gridAdj at hadj
  rcases hadj with ⟨hy,hx | hx⟩ | ⟨hx,_⟩
  · have hax : a.1 = 0 := by omega
    have hbx : b.1 = 1 := by omega
    have hay := ha.2 hax
    have hby := hb.2 hbx
    exact ⟨Prod.ext hax (by omega),Prod.ext hbx (by omega)⟩
  · omega
  · omega

/-- A saturated equal-size pack across a unique grid seam contains the
attached piece itself, independently of the global shape of the reservoir. -/
theorem saturated_grid_pack_contains_attachment {R P : Finset GridCell}
    {tiles : Finset (Finset GridCell)}
    (hleft : ∀ a ∈ R, a.1 ≤ 0 ∧ (a.1 = 0 → a.2 ≤ 0))
    (hright : ∀ b ∈ P, 1 ≤ b.1 ∧ (b.1 = 1 → 0 ≤ b.2))
    (hgate : (1,0) ∈ P)
    (hsub : ∀ T ∈ tiles, T ⊆ R ∪ P)
    (hcard : ∀ T ∈ tiles, T.card = P.card)
    (hconn : ∀ T ∈ tiles, walkConnected gridAdj T)
    (hdis : (↑tiles : Set (Finset GridCell)).PairwiseDisjoint id)
    (harea : tiles.card*P.card = (R ∪ P).card) :
    P ∈ tiles := by
  have hSep : Disjoint R P := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have Ha := (hleft a ha).1
    have Hb := (hright a hb).1
    omega
  obtain hCover := saturated_pack_covers hsub hcard hdis harea
  exact equal_area_tiling_contains_right hgate
    (fun a ha b hb hac => (grid_seam_unique (hleft a ha) (hright b hb) hac).2)
    hSep hCover (fun T hT => ⟨hsub T hT,hcard T hT,hconn T hT⟩)
    (fun U hU V hV h => hdis hU hV h)



section Incidence
variable {α β : Type*}

/-- Double count a finite incidence relation. -/
theorem incidence_double_count (A : Finset α) (B : Finset β) (I : α → β → Prop)
    [DecidableRel I] :
    (∑ a ∈ A, (B.filter (I a)).card) = ∑ b ∈ B, (A.filter (fun a => I a b)).card := by
  calc
    _ = ∑ a ∈ A, ∑ b ∈ B, if I a b then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_filter]
      simp
    _ = ∑ b ∈ B, ∑ a ∈ A, if I a b then (1 : ℕ) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      rw [← Finset.sum_filter]
      simp

/-- The finite upper double-counting input used in the window argument. -/
theorem upper_incidence_bound (A : Finset α) (B : Finset β) (I : α → β → Prop)
    [DecidableRel I] {k U area : ℕ}
    (htile : ∀ b ∈ B, (A.filter (fun a => I a b)).card ≤ U)
    (harea : k*B.card ≤ area) :
    k*(∑ a ∈ A, (B.filter (I a)).card) ≤ U*area := by
  rw [incidence_double_count A B I]
  have hsum : (∑ b ∈ B, (A.filter (fun a => I a b)).card) ≤ B.card*U := by
    simpa using (Finset.sum_le_sum htile)
  calc
    _ ≤ k*(B.card*U) := Nat.mul_le_mul_left k hsum
    _ = U*(k*B.card) := by ring
    _ ≤ U*area := Nat.mul_le_mul_left U harea

/-- The finite lower double-counting input used in the window argument. -/
theorem lower_incidence_bound (A : Finset α) (B : Finset β) (I : α → β → Prop)
    [DecidableRel I] {k U area : ℕ}
    (htile : ∀ b ∈ B, U ≤ (A.filter (fun a => I a b)).card)
    (harea : area ≤ k*B.card) :
    U*area ≤ k*(∑ a ∈ A, (B.filter (I a)).card) := by
  rw [incidence_double_count A B I]
  have hsum : B.card*U ≤ ∑ b ∈ B, (A.filter (fun a => I a b)).card := by
    simpa using (Finset.sum_le_sum htile)
  calc
    _ ≤ U*(k*B.card) := Nat.mul_le_mul_left U harea
    _ = k*(B.card*U) := by ring
    _ ≤ _ := Nat.mul_le_mul_left k hsum

end Incidence

/-- Possible one-coordinate square origins of side length L that cover x. -/
def originBand (L : ℕ) (x : ℤ) : Finset ℤ := Finset.Icc (x-(L:ℤ)+1) x

theorem originBand_card (L : ℕ) (x : ℤ) : (originBand L x).card = L := by
  rw [originBand,Int.card_Icc]
  have h : x+1-(x-(L:ℤ)+1) = (L:ℤ) := by ring
  rw [h]
  simp

def cellSquareOrigins (L : ℕ) (a : GridCell) : Finset GridCell :=
  (originBand L a.1) ×ˢ (originBand L a.2)

theorem cellSquareOrigins_card (L : ℕ) (a : GridCell) :
    (cellSquareOrigins L a).card = L^2 := by
  rw [cellSquareOrigins, Finset.card_product, originBand_card, originBand_card, pow_two]

private theorem adjacent_band_outside {L : ℕ} {x y v : ℤ}
    (hxy : x+1=y ∨ y+1=x) (hv : v ∈ originBand L y) (hn : v ∉ originBand L x) :
    v = if x < y then y else y-(L:ℤ)+1 := by
  unfold originBand at hv hn
  simp only [Finset.mem_Icc] at hv hn
  rcases hxy with h|h
  · have hlt : x < y := by omega
    simp only [if_pos hlt]
    omega
  · have hlt : ¬ x < y := by omega
    simp only [if_neg hlt]
    omega

/-- Translating a square one grid step introduces at most one stripe of
L new origins, in the indicated outgoing direction. -/
theorem adjacent_cell_origin_difference {L : ℕ} {a b : GridCell} (hadj : gridAdj a b) :
    (cellSquareOrigins L b \ cellSquareOrigins L a).card ≤ L := by
  rcases hadj with ⟨hy,hx⟩ | ⟨hx,hy⟩
  · let x := if a.1 < b.1 then b.1 else b.1-(L:ℤ)+1
    have H : cellSquareOrigins L b \ cellSquareOrigins L a ⊆
        ({x} : Finset ℤ) ×ˢ (originBand L b.2) := by
      intro p hp
      obtain ⟨hb,ha⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hpx,hpy⟩ := Finset.mem_product.mp hb
      have hn : p.1 ∉ originBand L a.1 := by
        intro Hx
        apply ha
        exact Finset.mem_product.mpr ⟨Hx,by rwa [hy]⟩
      exact Finset.mem_product.mpr
        ⟨Finset.mem_singleton.mpr (adjacent_band_outside hx hpx hn),hpy⟩
    calc
      _ ≤ (({x} : Finset ℤ) ×ˢ (originBand L b.2)).card := Finset.card_le_card H
      _ = L := by simp [Finset.card_product,originBand_card]
  · let y := if a.2 < b.2 then b.2 else b.2-(L:ℤ)+1
    have H : cellSquareOrigins L b \ cellSquareOrigins L a ⊆
        (originBand L b.1) ×ˢ ({y} : Finset ℤ) := by
      intro p hp
      obtain ⟨hb,ha⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hpx,hpy⟩ := Finset.mem_product.mp hb
      have hn : p.2 ∉ originBand L a.2 := by
        intro Hy
        apply ha
        exact Finset.mem_product.mpr ⟨by rwa [hx],Hy⟩
      exact Finset.mem_product.mpr
        ⟨hpx,Finset.mem_singleton.mpr (adjacent_band_outside hy hpy hn)⟩
    calc
      _ ≤ ((originBand L b.1) ×ˢ ({y} : Finset ℤ)).card := Finset.card_le_card H
      _ = L := by simp [Finset.card_product,originBand_card]

/-- A nonempty finite shape grown by adding edge-adjacent cells. -/
inductive EdgeGrown : Finset GridCell → Prop
  | single (a : GridCell) : EdgeGrown {a}
  | insert {S : Finset GridCell} {a b : GridCell}
      (hS : EdgeGrown S) (ha : a ∈ S) (hb : b ∉ S) (h : gridAdj a b) :
      EdgeGrown (insert b S)

theorem EdgeGrown.nonempty {S : Finset GridCell} (h : EdgeGrown S) : S.Nonempty := by
  cases h <;> simp

/-- A nonempty connected grid shape admits an edge-growth order. -/
theorem edgeGrown_of_walkConnected {P : Finset GridCell}
    (hP : P.Nonempty) (hConn : walkConnected gridAdj P) : EdgeGrown P := by
  classical
  let C := P.powerset.filter EdgeGrown
  obtain ⟨p,hp⟩ := hP
  have hC : C.Nonempty := ⟨{p},Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hp),EdgeGrown.single p⟩⟩
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image C Finset.card hC
  obtain ⟨hsP,hsGrow⟩ := Finset.mem_filter.mp hS
  have hsP : S ⊆ P := Finset.mem_powerset.mp hsP
  by_cases heq : S = P
  · exact heq ▸ hsGrow
  have hn : ¬ P ⊆ S := fun hs => heq (Finset.Subset.antisymm hsP hs)
  obtain ⟨x,hxS⟩ := hsGrow.nonempty
  obtain ⟨y,hyP,hyS⟩ := Finset.not_subset.mp hn
  obtain ⟨a,haP,b,hbP,haS,hbS,hab⟩ :=
    first_cut_edge (hConn x (hsP hxS) y hyP) hxS hyS
  have hNew : insert b S ∈ C := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hbP,hsP⟩),
      EdgeGrown.insert hsGrow haS hbS hab⟩
  have hLe := hmax _ hNew
  rw [Finset.card_insert_of_not_mem hbS] at hLe
  omega

/-- At most L²+(k−1)L origins of L-squares touch an edge-connected k-cell tile. -/
theorem touching_square_origins_card_le {P : Finset GridCell} (L : ℕ)
    (hP : P.Nonempty) (hConn : walkConnected gridAdj P) :
    (P.biUnion (cellSquareOrigins L)).card ≤ L^2+(P.card-1)*L := by
  classical
  have hGrow := edgeGrown_of_walkConnected hP hConn
  clear hP hConn
  induction hGrow with
  | single a => simp [cellSquareOrigins_card]
  | @insert S a b hS ha hb hab ih =>
    let U := S.biUnion (cellSquareOrigins L)
    let A := cellSquareOrigins L b
    have hsub : cellSquareOrigins L a ⊆ U := by
      intro z hz
      exact Finset.mem_biUnion.mpr ⟨a,ha,hz⟩
    have hsD : A \ U ⊆ A \ cellSquareOrigins L a := by
      intro z hz
      obtain ⟨hA,hU⟩ := Finset.mem_sdiff.mp hz
      exact Finset.mem_sdiff.mpr ⟨hA,fun h => hU (hsub h)⟩
    have hsDL : (A \ U).card ≤ L :=
      (Finset.card_le_card hsD).trans (adjacent_cell_origin_difference hab)
    have hUS : A ∪ U ⊆ (A \ U) ∪ U := by
      intro z hz
      by_cases hu : z ∈ U
      · exact Finset.mem_union_right _ hu
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨(Finset.mem_union.mp hz).resolve_right hu,hu⟩)
    have hA : (A ∪ U).card ≤ L+U.card := by
      calc
        _ ≤ ((A \ U) ∪ U).card := Finset.card_le_card hUS
        _ ≤ (A \ U).card+U.card := Finset.card_union_le _ _
        _ ≤ L+U.card := Nat.add_le_add_right hsDL _
    have hK : 1 ≤ S.card := Finset.card_pos.mpr ⟨a,ha⟩
    rw [Finset.biUnion_insert,Finset.card_insert_of_not_mem hb]
    change (A ∪ U).card ≤ L^2+(S.card+1-1)*L
    have hsplit : S.card = (S.card-1)+1 := (Nat.sub_add_cancel hK).symm
    calc
      _ ≤ L+U.card := hA
      _ ≤ L+(L^2+(S.card-1)*L) := Nat.add_le_add_left ih _
      _ = L^2+((S.card-1)+1)*L := by ring
      _ = _ := by rw [← hsplit,Nat.add_sub_cancel]



/-- Bounds the sum of the coordinate spans using an edge-growth order.
The bounding box need not be filled. -/
theorem bounding_spans_le_card_sub_one {P : Finset GridCell}
    (hP : P.Nonempty) (hConn : walkConnected gridAdj P) :
    ∃ lo : GridCell, ∃ w h : ℤ, 0 ≤ w ∧ 0 ≤ h ∧
      w+h ≤ (P.card : ℤ)-1 ∧
      ∀ a ∈ P, lo.1 ≤ a.1 ∧ a.1 ≤ lo.1+w ∧ lo.2 ≤ a.2 ∧ a.2 ≤ lo.2+h := by
  have hg := edgeGrown_of_walkConnected hP hConn
  clear hP hConn
  induction hg with
  | single a =>
    exact ⟨a,0,0,by simp,by simp,by simp,by simp⟩
  | @insert S a b hS ha hb hab ih =>
    obtain ⟨lo,w,h,hw,hh,hwc,hbox⟩ := ih
    have hBound := hbox a ha
    rw [Finset.card_insert_of_not_mem hb, Nat.cast_add, Nat.cast_one]
    have hbmem (f : GridCell → Prop) (hB : f b) (hS' : ∀ c ∈ S, f c) :
        ∀ c ∈ insert b S, f c := by
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl|hc
      · exact hB
      · exact hS' c hc
    rcases hab with ⟨hY,hX⟩ | ⟨hX,hY⟩
    · have step : a.1-1 ≤ b.1 ∧ b.1 ≤ a.1+1 := by omega
      by_cases hL : b.1 < lo.1
      · refine ⟨(lo.1-1,lo.2),w+1,h,by omega,hh,by omega,?_⟩
        apply hbmem
        · simp only [Prod.fst,Prod.snd]; omega
        · intro c hc
          have := hbox c hc
          simp only [Prod.fst,Prod.snd]; omega
      · by_cases hR : lo.1+w < b.1
        · refine ⟨lo,w+1,h,by omega,hh,by omega,?_⟩
          apply hbmem
          · omega
          · intro c hc
            have := hbox c hc
            omega
        · refine ⟨lo,w,h,hw,hh,by omega,?_⟩
          exact hbmem _ (by omega) hbox
    · have step : a.2-1 ≤ b.2 ∧ b.2 ≤ a.2+1 := by omega
      by_cases hL : b.2 < lo.2
      · refine ⟨(lo.1,lo.2-1),w,h+1,hw,by omega,by omega,?_⟩
        apply hbmem
        · simp only [Prod.fst,Prod.snd]; omega
        · intro c hc
          have := hbox c hc
          simp only [Prod.fst,Prod.snd]; omega
      · by_cases hR : lo.2+h < b.2
        · refine ⟨lo,w,h+1,hw,by omega,by omega,?_⟩
          apply hbmem
          · omega
          · intro c hc
            have := hbox c hc
            omega
        · refine ⟨lo,w,h,hw,hh,by omega,?_⟩
          exact hbmem _ (by omega) hbox

def gridSquare (L : ℕ) (o : GridCell) : Finset GridCell :=
  Finset.Icc o.1 (o.1+(L:ℤ)-1) ×ˢ Finset.Icc o.2 (o.2+(L:ℤ)-1)

/-- At least L²−(k−1)L grid-square origins completely contain any connected
k-cell tile, as soon as the square side is at least k. -/
theorem containment_origins_card_lower {P : Finset GridCell} (L : ℕ)
    (hP : P.Nonempty) (hConn : walkConnected gridAdj P) (hL : P.card ≤ L) :
    ∃ A : Finset GridCell, (∀ o ∈ A, P ⊆ gridSquare L o) ∧
      L^2-(P.card-1)*L ≤ A.card := by
  obtain ⟨lo,w,h,hw,hh,hs,hbox⟩ := bounding_spans_le_card_sub_one hP hConn
  let A : Finset GridCell :=
    Finset.Icc (lo.1+w-(L:ℤ)+1) lo.1 ×ˢ Finset.Icc (lo.2+h-(L:ℤ)+1) lo.2
  refine ⟨A,?_,?_⟩
  · intro o ho a ha
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp ho
    have h1 := Finset.mem_Icc.mp hx
    have h2 := Finset.mem_Icc.mp hy
    have h3 := hbox a ha
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_Icc.mpr (by omega),Finset.mem_Icc.mpr (by omega)⟩
  · have hLZ : (P.card : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL
    have hpos : 1 ≤ P.card := Finset.card_pos.mpr hP
    have hcard : (A.card : ℤ) = ((L : ℤ)-w)*((L : ℤ)-h) := by
      dsimp [A]
      rw [Finset.card_product, Int.card_Icc,Int.card_Icc,Int.natCast_mul]
      have h1 : lo.1+1-(lo.1+w-(L:ℤ)+1) = (L:ℤ)-w := by ring
      have h2 : lo.2+1-(lo.2+h-(L:ℤ)+1) = (L:ℤ)-h := by ring
      rw [h1,h2,Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)]
    have H := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (L : ℤ))
    have hW : (L : ℤ)^2 ≤ (A.card : ℤ)+((P.card : ℤ)-1)*(L : ℤ) := by
      rw [hcard]
      nlinarith only [H,mul_nonneg hw hh]
    have hN : L^2 ≤ A.card+(P.card-1)*L := by exact_mod_cast hW
    omega

end Friedman17.Exist

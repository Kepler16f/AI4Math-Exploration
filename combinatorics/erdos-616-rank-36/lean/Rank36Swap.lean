import Rank36Project
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Union

/-!
# Recentring and one-point exchange, rank 36

The estimates for repeated points below apply to arbitrary eight labelled
edges, even with repetitions. Only the strengthening from seven to eight
uses the explicit geometric hypothesis `ProjectionCap`.
-/

namespace Rank36
open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {F : Set (Finset α)}

def ProjectionCap (F : Set (Finset α)) : Prop :=
  ∀ {A B C D : Finset α}, A ∈ F → B ∈ F → C ∈ F → D ∈ F →
    (A ∩ B).card = 8 → (A ∩ B ∩ C).card = 1 → (A ∩ B ∩ D).card = 1 →
    Disjoint (A ∩ B ∩ C) (A ∩ B ∩ D) → (A ∩ C ∩ D).card ≤ 5

private theorem traceBound (hU : Uniform F) (hL : Local F) (hA : Avoids F)
    {D G R : Finset α} (dF : D ∈ F) (gF : G ∈ F) (rF : R ∈ F) :
    min 8 ((D ∩ G).card - 7) ≤ (D ∩ G ∩ R).card := by
  rw [inter_assoc]
  have lo := pair_ge hU hL hA dF rF
  have hi := small_triple hU hL hA dF gF rF
  omega

/-- Disjoint traces on a new intersection force eight singleton pivots. -/
theorem oppositeStar (hU : Uniform F) (hL : Local F) (hA : Avoids F)
    {D G : Finset α} {E : Fin 8 → Finset α}
    (dF : D ∈ F) (gF : G ∈ F) (eF : ∀ i, E i ∈ F)
    (hav : Disjoint G (RepeatOn D E)) :
    (D ∩ G).card = 8 ∧ Star F D G E := by
  let T (i : Fin 8) := D ∩ G ∩ E i
  have hd : ∀ i j, i ≠ j → Disjoint (T i) (T j) := by
    intro i j hij
    refine disjoint_left.mpr ?_
    intro x hi hj
    obtain ⟨hx, hxi⟩ := mem_inter.mp hi
    obtain ⟨hxD, hxG⟩ := mem_inter.mp hx
    have hxj := (mem_inter.mp hj).2
    exact disjoint_left.mp hav hxG (mem_filter.mpr ⟨hxD, i, j, hij, hxi, hxj⟩)
  have hdis : (↑(univ : Finset (Fin 8)) : Set (Fin 8)).PairwiseDisjoint T := by
    intro i _ j _ hij
    exact hd i j hij
  have hsub : univ.biUnion T ⊆ D ∩ G := biUnion_subset.mpr (fun _ _ => inter_subset_left)
  have hl : (∑ i, (T i).card) ≤ (D ∩ G).card := by
    rw [← card_biUnion hdis]
    exact card_le_card hsub
  have bound : ∀ i, min 8 ((D ∩ G).card - 7) ≤ (T i).card :=
    fun i => traceBound hU hL hA dF gF (eF i)
  have lower : 8 * min 8 ((D ∩ G).card - 7) ≤ ∑ i, (T i).card := by
    have h := sum_le_sum (s := univ) (fun i _ => bound i)
    simpa using h
  have lo := pair_ge hU hL hA dF gF
  have hi : (D ∩ G).card ≤ 36 := (card_le_card inter_subset_left).trans (hU D dF).le
  have eq : (D ∩ G).card = 8 := by omega
  have h1 : ∀ i, 1 ≤ (T i).card := by
    intro i
    have := bound i
    omega
  refine ⟨eq, eF, ?_, hd⟩
  intro i
  change (T i).card = 1
  by_contra bad
  have gt : 1 < (T i).card := by have := h1 i; omega
  have hh : (∑ _ : Fin 8, 1 : ℕ) < ∑ j, (T j).card :=
    sum_lt_sum (fun j _ => h1 j) ⟨i, mem_univ _, gt⟩
  simp at hh
  omega

/-- Uniform support bound; no cap or initial star is needed. -/
theorem repeat_seven (hU : Uniform F) (hL : Local F) (hA : Avoids F)
    {D : Finset α} {E : Fin 8 → Finset α} (dF : D ∈ F) (eF : ∀ i, E i ∈ F) :
    7 ≤ (RepeatOn D E).card := by
  by_contra! bad
  obtain ⟨H,hF,ha⟩ := hA (RepeatOn D E) (by omega)
  obtain ⟨x,hx⟩ := common₃ hU hL hF (eF 0) (eF 1)
  obtain ⟨xh,xe⟩ := mem_inter.mp hx
  obtain ⟨x0,x1⟩ := mem_inter.mp xe
  have nd : x ∉ D := fun xd => disjoint_left.mp ha xh
    (mem_filter.mpr ⟨xd,0,1,by decide,x0,x1⟩)
  have hs := card_insert_le x (RepeatOn D E)
  obtain ⟨G,gF,ga⟩ := hA (insert x (RepeatOn D E)) (by omega)
  have av : Disjoint G (RepeatOn D E) := disjoint_left.mpr
    (fun y yg yr => disjoint_left.mp ga yg (mem_insert.mpr (.inr yr)))
  obtain ⟨m,s⟩ := oppositeStar hU hL hA dF gF eF av
  have xdg := star_no_exterior hU hL hA dF gF m s 0 1 (by decide) xe
  exact disjoint_left.mp ga ((mem_union.mp xdg).resolve_left nd) (mem_insert_self _ _)

private def shore (A B D : Finset α) : Finset α :=
  ((A ∩ D) ∪ (B ∩ D)) \ (A ∩ B ∩ D)

private theorem shore_card (A B D : Finset α) :
    (shore A B D).card + 2 * (A ∩ B ∩ D).card = (A ∩ D).card + (B ∩ D).card := by
  have he : (A ∩ D) ∩ (B ∩ D) = A ∩ B ∩ D := by ext; simp
  have s := card_union_add_card_inter (A ∩ D) (B ∩ D)
  rw [he] at s
  have sub : A ∩ B ∩ D ⊆ (A ∩ D) ∪ (B ∩ D) := by
    rw [← he]
    exact Subset.trans inter_subset_left subset_union_left
  have h := card_sdiff_add_card_eq_card sub
  unfold shore
  omega

private theorem repeat_subset_shore (hU : Uniform F) (hL : Local F) (hA : Avoids F)
    {A B D : Finset α} {E : Fin 8 → Finset α}
    (aF : A ∈ F) (bF : B ∈ F) (hm : (A ∩ B).card = 8) (s : Star F A B E) :
    RepeatOn D E ⊆ shore A B D := by
  intro x hx
  obtain ⟨xd,i,j,ne,xi,xj⟩ := mem_filter.mp hx
  have xab := star_no_exterior hU hL hA aF bF hm s i j ne (mem_inter.mpr ⟨xi,xj⟩)
  unfold shore
  rw [← union_inter_distrib_right]
  refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨xab,xd⟩, ?_⟩
  intro h
  have ab := (mem_inter.mp h).1
  exact disjoint_left.mp (s.2.2 i j ne) (mem_inter.mpr ⟨ab,xi⟩) (mem_inter.mpr ⟨ab,xj⟩)

theorem spread_seven (hU : Uniform F) (hL : Local F) (hA : Avoids F)
    {A B D : Finset α} (aF : A ∈ F) (bF : B ∈ F) (dF : D ∈ F)
    (hm : (A ∩ B).card = 8) :
    7 + 2 * (A ∩ B ∩ D).card ≤ (A ∩ D).card + (B ∩ D).card := by
  obtain ⟨E,s⟩ := exists_star hU hL hA aF bF hm
  have h := (repeat_seven hU hL hA dF s.1).trans
    (card_le_card (repeat_subset_shore hU hL hA aF bF hm s))
  have := shore_card A B D
  omega

/-- At exact spread seven, avoiding the seven shore points transfers
every given star, not just a star chosen after the new pair. -/
theorem saturationTransfer (hU : Uniform F) (hL : Local F) (hA : Avoids F)
    {A B D G : Finset α} {E : Fin 8 → Finset α}
    (aF : A ∈ F) (bF : B ∈ F) (dF : D ∈ F) (gF : G ∈ F)
    (hm : (A ∩ B).card = 8) (s : Star F A B E)
    (eq : 7 + 2 * (A ∩ B ∩ D).card = (A ∩ D).card + (B ∩ D).card)
    (av : Disjoint G (((A ∩ D) ∪ (B ∩ D)) \ (A ∩ B ∩ D))) :
    (D ∩ G).card = 8 ∧ Star F D G E ∧ (RepeatOn D E).card = 7 := by
  have sub := repeat_subset_shore (D := D) hU hL hA aF bF hm s
  have av' : Disjoint G (RepeatOn D E) := disjoint_left.mpr
    (fun _ yg yr => disjoint_left.mp av yg (sub yr))
  obtain ⟨m,t⟩ := oppositeStar hU hL hA dF gF s.1 av'
  refine ⟨m,t, ?_⟩
  have := card_le_card sub
  have := repeat_seven hU hL hA dF s.1
  have := shore_card A B D
  omega

/-- If only d can repeat and one row misses it, the intersection is
minimum. Its seven points other than d cannot supply all eight rows. -/
theorem exchangePacking (S : Finset α) (T : Fin 8 → Finset α) (d : α)
    (lo : 8 ≤ S.card) (hi : S.card ≤ 36)
    (ds : d ∈ S) (sub : ∀ i, T i ⊆ S)
    (dis : ∀ i j, i ≠ j → Disjoint ((T i).erase d) ((T j).erase d))
    (miss : ∃ i, d ∉ T i)
    (bound : ∀ i, min 8 (S.card - 7) ≤ (T i).card) :
    S.card = 8 ∧ ∃ i, T i = {d} := by
  let V (i : Fin 8) := (T i).erase d
  have hd : (↑(univ : Finset (Fin 8)) : Set (Fin 8)).PairwiseDisjoint V := by
    intro i _ j _ ne
    exact dis i j ne
  have hsub : univ.biUnion V ⊆ S.erase d := by
    apply biUnion_subset.mpr
    intro i _ x hx
    obtain ⟨ne,xt⟩ := mem_erase.mp hx
    exact mem_erase.mpr ⟨ne,sub i xt⟩
  have upper : (∑ i, (V i).card) ≤ S.card - 1 := by
    rw [← card_biUnion hd, ← card_erase_of_mem ds]
    exact card_le_card hsub
  have lower : ∀ i, min 8 (S.card - 7) - 1 ≤ (V i).card := by
    intro i
    have h := bound i
    dsimp [V]
    by_cases di : d ∈ T i
    · rw [card_erase_of_mem di]
      omega
    · rw [erase_eq_of_notMem di]
      omega
  obtain ⟨j, dj⟩ := miss
  have strict : min 8 (S.card - 7) - 1 < (V j).card := by
    dsimp [V]
    rw [erase_eq_of_notMem dj]
    have h := bound j
    omega
  have lt : (∑ _ : Fin 8, (min 8 (S.card - 7) - 1)) < ∑ i, (V i).card :=
    sum_lt_sum (fun i _ => lower i) ⟨j, mem_univ _, strict⟩
  simp at lt
  have eq : S.card = 8 := by omega
  refine ⟨eq, ?_⟩
  by_contra! bad
  have vpos : ∀ i, 1 ≤ (V i).card := by
    intro i
    by_contra! hn
    have tsub : T i ⊆ {d} := by
      intro x hx
      apply mem_singleton.mpr
      by_contra ne
      have v : 0 < (V i).card := card_pos.mpr ⟨x, mem_erase.mpr ⟨ne,hx⟩⟩
      omega
    have h := bound i
    exact bad i (eq_of_subset_of_card_le tsub (by rw [card_singleton]; omega))
  have h : (∑ _ : Fin 8, 1 : ℕ) ≤ ∑ i, (V i).card := sum_le_sum (fun i _ => vpos i)
  simp at h
  omega

/-- One-point exchange. The selected row has trace exactly {d}, so
its pivot against the avoiding edge is automatically different. -/
theorem repeat_eight (hU : Uniform F) (hL : Local F) (hA : Avoids F)
    (cap : ProjectionCap F)
    {D : Finset α} {E : Fin 8 → Finset α} (dF : D ∈ F) (eF : ∀ i, E i ∈ F) :
    8 ≤ (RepeatOn D E).card := by
  by_contra! bad
  have seven := repeat_seven hU hL hA dF eF
  have exact7 : (RepeatOn D E).card = 7 := by omega
  obtain ⟨H,hF,av⟩ := hA _ exact7.le
  obtain ⟨m,s⟩ := oppositeStar hU hL hA dF hF eF av
  have dex : ∃ d ∈ RepeatOn D E, ∃ i, d ∉ E i := by
    by_contra! no
    have sub : RepeatOn D E ⊆ D ∩ E 0 ∩ E 1 := by
      intro x hx
      exact mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_filter.mp hx).1, no x hx 0⟩, no x hx 1⟩
    have h := cap dF hF (eF 0) (eF 1) m (s.2.1 0) (s.2.1 1) (s.2.2 0 1 (by decide))
    have := card_le_card sub
    omega
  obtain ⟨d,dr,k,dk⟩ := dex
  have dd := (mem_filter.mp dr).1
  have dh : d ∉ H := fun h => disjoint_left.mp av h dr
  obtain ⟨f,hf⟩ := common₃ hU hL hF (eF 0) (eF 1)
  obtain ⟨fh,fe⟩ := mem_inter.mp hf
  obtain ⟨f0,f1⟩ := mem_inter.mp fe
  have fd : f ∉ D := fun h => disjoint_left.mp av fh
    (mem_filter.mpr ⟨h,0,1,by decide,f0,f1⟩)
  have small : (insert f ((RepeatOn D E).erase d)).card ≤ 7 := by
    have := card_insert_le f ((RepeatOn D E).erase d)
    rw [card_erase_of_mem dr] at this
    omega
  obtain ⟨G,gF,ga⟩ := hA _ small
  have only : ∀ x, x ∈ G → x ∈ RepeatOn D E → x = d := by
    intro x xg xr
    by_contra ne
    exact disjoint_left.mp ga xg (mem_insert.mpr (.inr (mem_erase.mpr ⟨ne,xr⟩)))
  have dg : d ∈ G := by
    by_contra ng
    have dis : Disjoint G (RepeatOn D E) :=
      disjoint_left.mpr (fun x xg xr => ng ((only x xg xr) ▸ xg))
    obtain ⟨n,t⟩ := oppositeStar hU hL hA dF gF eF dis
    have fdg := star_no_exterior hU hL hA dF gF n t 0 1 (by decide) fe
    exact disjoint_left.mp ga ((mem_union.mp fdg).resolve_left fd) (mem_insert_self _ _)
  let T (i : Fin 8) := D ∩ G ∩ E i
  have dis : ∀ i j, i ≠ j → Disjoint ((T i).erase d) ((T j).erase d) := by
    intro i j ne
    refine disjoint_left.mpr ?_
    intro x xi xj
    obtain ⟨xdn,xt⟩ := mem_erase.mp xi
    obtain ⟨xdg,xei⟩ := mem_inter.mp xt
    obtain ⟨xd,xg⟩ := mem_inter.mp xdg
    have xej := (mem_inter.mp (mem_erase.mp xj).2).2
    exact xdn (only x xg (mem_filter.mpr ⟨xd,i,j,ne,xei,xej⟩))
  have miss : ∃ i, d ∉ T i := ⟨k, fun h => dk (mem_inter.mp h).2⟩
  have hi : (D ∩ G).card ≤ 36 := (card_le_card inter_subset_left).trans (hU D dF).le
  obtain ⟨_,i,ti⟩ := exchangePacking (D ∩ G) T d (pair_ge hU hL hA dF gF) hi
    (mem_inter.mpr ⟨dd,dg⟩) (fun _ => inter_subset_left) dis miss
    (fun j => traceBound hU hL hA dF gF (eF j))
  have mi : (E i ∩ D).card = 8 := by
    rw [inter_comm]
    exact (companion_size hU hL hA dF hF (eF i) (s.2.1 i)).1
  have hp : (E i ∩ D ∩ H).card = 1 := by
    rw [inter_assoc, inter_comm (E i)]
    exact s.2.1 i
  have gtrace : E i ∩ D ∩ G = {d} := by
    rw [inter_assoc, inter_comm (E i)]
    exact ti
  have gp : (E i ∩ D ∩ G).card = 1 := by rw [gtrace,card_singleton]
  have diff : Disjoint (E i ∩ D ∩ H) (E i ∩ D ∩ G) := by
    rw [gtrace]
    refine disjoint_left.mpr ?_
    intro x xh xd
    have eq := mem_singleton.mp xd
    exact dh (eq ▸ (mem_inter.mp xh).2)
  have bound := cap (eF i) dF hF gF mi hp gp diff
  have outer := no_exterior hU hL hA (eF i) dF hF gF mi hp gp diff
  have finalsub : RepeatOn G E ⊆ insert d (E i ∩ H ∩ G) := by
    intro x hx
    obtain ⟨xg,j,l,ne,xj,xl⟩ := mem_filter.mp hx
    by_cases xd : x ∈ D
    · exact mem_insert.mpr (.inl (only x xg (mem_filter.mpr ⟨xd,j,l,ne,xj,xl⟩)))
    have xdh := star_no_exterior hU hL hA dF hF m s j l ne (mem_inter.mpr ⟨xj,xl⟩)
    have xh := (mem_union.mp xdh).resolve_left xd
    have xi := (mem_union.mp (outer (mem_inter.mpr ⟨xh,xg⟩))).resolve_right xd
    exact mem_insert.mpr (.inr (mem_inter.mpr ⟨mem_inter.mpr ⟨xi,xh⟩,xg⟩))
  have sevenG := repeat_seven hU hL hA gF eF
  have last := card_le_card finalsub
  have := card_insert_le d (E i ∩ H ∩ G)
  omega

theorem spread_eight (hU : Uniform F) (hL : Local F) (hA : Avoids F)
    (cap : ProjectionCap F) {A B D : Finset α} (aF : A ∈ F) (bF : B ∈ F)
    (dF : D ∈ F) (hm : (A ∩ B).card = 8) :
    8 + 2 * (A ∩ B ∩ D).card ≤ (A ∩ D).card + (B ∩ D).card := by
  obtain ⟨E,s⟩ := exists_star hU hL hA aF bF hm
  have h := (repeat_eight hU hL hA cap dF s.1).trans
    (card_le_card (repeat_subset_shore hU hL hA aF bF hm s))
  have := shore_card A B D
  omega


end Rank36
#print axioms Rank36.spread_seven
#print axioms Rank36.saturationTransfer
#print axioms Rank36.exchangePacking
#print axioms Rank36.repeat_eight
#print axioms Rank36.spread_eight

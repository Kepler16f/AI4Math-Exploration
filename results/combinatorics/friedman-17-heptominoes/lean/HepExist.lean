import Exist

/-!
From an actual partition of the infinite grid by connected equal-area tiles to
the finite reservoir and contained packing bounds. There is no periodicity
hypothesis and no external computation in these proofs.
-/

namespace Friedman17.HepExist
open Friedman17.Exist
open scoped BigOperators

/-- A genuine tiling of the entire grid. A cell labels its unique tile; two
labels in the same tile give the same finite cell set. -/
structure PlaneTiling (k : ℕ) where
  tile : GridCell → Finset GridCell
  self_mem : ∀ a, a ∈ tile a
  coherent : ∀ a b, b ∈ tile a → tile b = tile a
  card_eq : ∀ a, (tile a).card = k
  connected : ∀ a, walkConnected gridAdj (tile a)

namespace PlaneTiling

/-- The finite collection of all distinct tiles intersecting W. -/
def tilesOn {k : ℕ} (t : PlaneTiling k) (W : Finset GridCell) :
    Finset (Finset GridCell) := W.image t.tile

theorem mem_tilesOn {k : ℕ} (t : PlaneTiling k) {W T} :
    T ∈ t.tilesOn W ↔ ∃ a ∈ W, a ∈ T ∧ t.tile a = T := by
  unfold tilesOn
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    exact ⟨a,ha,t.self_mem a,rfl⟩
  · rintro ⟨a,ha,_,hT⟩
    exact Finset.mem_image.mpr ⟨a,ha,hT⟩

theorem tilesOn_card_eq {k : ℕ} (t : PlaneTiling k) {W T}
    (h : T ∈ t.tilesOn W) : T.card = k := by
  obtain ⟨a,ha,hm,rfl⟩ := t.mem_tilesOn.mp h
  exact t.card_eq a

theorem tilesOn_connected {k : ℕ} (t : PlaneTiling k) {W T}
    (h : T ∈ t.tilesOn W) : walkConnected gridAdj T := by
  obtain ⟨a,ha,hm,rfl⟩ := t.mem_tilesOn.mp h
  exact t.connected a

theorem tilesOn_pairwiseDisjoint {k : ℕ} (t : PlaneTiling k) (W) :
    (↑(t.tilesOn W) : Set (Finset GridCell)).PairwiseDisjoint id := by
  intro T hT U hU hne
  obtain ⟨a,ha,hma,rfl⟩ := t.mem_tilesOn.mp hT
  obtain ⟨b,hb,hmb,rfl⟩ := t.mem_tilesOn.mp hU
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact hne ((t.coherent a x hx).symm.trans (t.coherent b x hy))

theorem card_union_tilesOn {k : ℕ} (t : PlaneTiling k) (W) :
    ((t.tilesOn W).biUnion id).card = k*(t.tilesOn W).card := by
  classical
  rw [Finset.card_biUnion (t.tilesOn_pairwiseDisjoint W)]
  change ∑ T ∈ t.tilesOn W, T.card = _
  rw [Finset.sum_congr rfl (fun T hT => t.tilesOn_card_eq hT)]
  simp [Nat.mul_comm]

theorem subset_union_tilesOn {k : ℕ} (t : PlaneTiling k) (W) :
    W ⊆ (t.tilesOn W).biUnion id := by
  intro a ha
  exact Finset.mem_biUnion.mpr ⟨t.tile a,
    t.mem_tilesOn.mpr ⟨a,ha,t.self_mem a,rfl⟩,t.self_mem a⟩

theorem tilesOn_mono {k : ℕ} (t : PlaneTiling k) {W V}
    (h : W ⊆ V) : t.tilesOn W ⊆ t.tilesOn V := by
  intro T hT
  obtain ⟨a,ha,hb,heq⟩ := t.mem_tilesOn.mp hT
  exact t.mem_tilesOn.mpr ⟨a,h ha,hb,heq⟩

end PlaneTiling

theorem gridSquare_card (L : ℕ) (o : GridCell) : (gridSquare L o).card = L^2 := by
  rw [gridSquare,Finset.card_product,Int.card_Icc,Int.card_Icc]
  have hi (z : ℤ) : (z+(L:ℤ)-1+1-z).toNat = L := by
    have h : z+(L:ℤ)-1+1-z = L := by ring
    rw [h]
    simp
  rw [hi,hi,pow_two]

theorem mem_gridSquare {L : ℕ} {o x : GridCell} :
    x ∈ gridSquare L o ↔
      o.1 ≤ x.1 ∧ x.1 ≤ o.1+(L:ℤ)-1 ∧ o.2 ≤ x.2 ∧ x.2 ≤ o.2+(L:ℤ)-1 := by
  simp [gridSquare,Finset.mem_Icc,and_assoc]

theorem mem_cellSquareOrigins {L : ℕ} {a o : GridCell} :
    o ∈ cellSquareOrigins L a ↔ a ∈ gridSquare L o := by
  rw [mem_gridSquare]
  simp only [cellSquareOrigins,originBand,Finset.mem_product,Finset.mem_Icc]
  omega

theorem mem_touching_origins {L : ℕ} {T : Finset GridCell} {o : GridCell} :
    o ∈ T.biUnion (cellSquareOrigins L) ↔ ∃ x ∈ T, x ∈ gridSquare L o := by
  simp only [Finset.mem_biUnion,mem_cellSquareOrigins]

/-- The union of all L-squares whose origins lie in the nonnegative N-window
is contained in the slightly enlarged nonnegative window. -/
theorem square_of_origin_subset_window {L N : ℕ} {o : GridCell}
    (ho : o ∈ gridSquare N (0,0)) :
    gridSquare L o ⊆ gridSquare (N+L) (0,0) := by
  intro x hx
  simp only [mem_gridSquare,Int.natCast_add,Prod.fst,Prod.snd] at *
  omega

/-- Two cells of a k-tile differ by at most k in each coordinate. -/
theorem tile_coordinate_bound {k : ℕ} (t : PlaneTiling k) {a b : GridCell}
    (hb : b ∈ t.tile a) :
    a.1-(k:ℤ) ≤ b.1 ∧ b.1 ≤ a.1+k ∧ a.2-(k:ℤ) ≤ b.2 ∧ b.2 ≤ a.2+k := by
  obtain ⟨lo,w,h,hw,hh,hs,hbox⟩ := bounding_spans_le_card_sub_one
      ⟨a,t.self_mem a⟩ (t.connected a)
  have h0 := hbox a (t.self_mem a)
  have h1 := hbox b hb
  rw [t.card_eq] at hs
  omega

theorem union_tilesOn_outer_window_subset {k : ℕ} (t : PlaneTiling k) (L N : ℕ) :
    (t.tilesOn (gridSquare (N+L) (0,0))).biUnion id ⊆
      gridSquare (N+(L+2*k)) (-(k:ℤ),-(k:ℤ)) := by
  intro b hb
  obtain ⟨T,hT,hbT⟩ := Finset.mem_biUnion.mp hb
  obtain ⟨a,ha,haT,rfl⟩ := t.mem_tilesOn.mp hT
  have h := tile_coordinate_bound t hbT
  simp only [mem_gridSquare,Int.natCast_add,Int.natCast_mul,Int.cast_ofNat,
    Prod.fst,Prod.snd] at *
  omega

/-- If a cell is far enough inside the origin window, every L-square origin
that covers it lies in the origin window. -/
theorem origins_of_inner_cell_subset {L N : ℕ} (hN : 2*L ≤ N) {a : GridCell}
    (ha : a ∈ gridSquare (N-2*L) ((L:ℤ),(L:ℤ))) :
    cellSquareOrigins L a ⊆ gridSquare N (0,0) := by
  intro o ho
  rw [mem_cellSquareOrigins] at ho
  have hNZ : (2 : ℤ)*(L:ℤ) ≤ (N:ℤ) := by exact_mod_cast hN
  simp only [mem_gridSquare,Int.ofNat_sub hN,Int.natCast_mul,
    Int.cast_ofNat,Prod.fst,Prod.snd] at *
  omega

/-- Finite upper incidence bound from actual tiles of the plane. -/
theorem plane_upper_incidence {k : ℕ} (t : PlaneTiling k) (L N : ℕ) :
    k*(∑ o ∈ gridSquare N (0,0), (t.tilesOn (gridSquare L o)).card) ≤
      (L^2+(k-1)*L)*(N+(L+2*k))^2 := by
  classical
  let A := gridSquare N (0,0)
  let B := t.tilesOn (gridSquare (N+L) (0,0))
  let I := fun (o : GridCell) (T : Finset GridCell) => o ∈ T.biUnion (cellSquareOrigins L)
  have hfilter (o : GridCell) (ho : o ∈ A) :
      B.filter (I o) = t.tilesOn (gridSquare L o) := by
    ext T
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hT,hI⟩
      obtain ⟨a,haT,ha⟩ := mem_touching_origins.mp hI
      obtain ⟨b,hb,hbT,heq⟩ := t.mem_tilesOn.mp hT
      have hc := t.coherent b a (heq.symm ▸ haT)
      exact t.mem_tilesOn.mpr ⟨a,ha,haT,hc.trans heq⟩
    · intro hT
      obtain ⟨a,ha,haT,_⟩ := t.mem_tilesOn.mp hT
      exact ⟨t.tilesOn_mono (square_of_origin_subset_window ho) hT,
        mem_touching_origins.mpr ⟨a,haT,ha⟩⟩
  have hsum : (∑ o ∈ A, (t.tilesOn (gridSquare L o)).card) =
      ∑ o ∈ A, (B.filter (I o)).card := by
    apply Finset.sum_congr rfl
    intro i hi; rw [hfilter i hi]
  change k*(∑ o ∈ A, (t.tilesOn (gridSquare L o)).card) ≤ _
  rw [hsum]
  apply upper_incidence_bound A B I
  · intro T hT
    have hbs : (A.filter (fun o => I o T)) ⊆ T.biUnion (cellSquareOrigins L) :=
      fun _ hx => (Finset.mem_filter.mp hx).2
    obtain ⟨a,ha,haT,_⟩ := t.mem_tilesOn.mp hT
    have h := touching_square_origins_card_le L ⟨a,haT⟩ (t.tilesOn_connected hT)
    rw [t.tilesOn_card_eq hT] at h
    exact (Finset.card_le_card hbs).trans h
  · rw [← t.card_union_tilesOn]
    have h := Finset.card_le_card (union_tilesOn_outer_window_subset t L N)
    rwa [gridSquare_card] at h

/-- The family of tiles completely contained in a given L-square. -/
def containedTiles {k : ℕ} (t : PlaneTiling k) (L : ℕ) (o : GridCell) :
    Finset (Finset GridCell) :=
  (t.tilesOn (gridSquare L o)).filter (fun T => T ⊆ gridSquare L o)

/-- Finite lower incidence bound from actual tiles of the plane. -/
theorem plane_lower_incidence {k : ℕ} (t : PlaneTiling k) {L N : ℕ}
    (hkL : k ≤ L) (hN : 2*L ≤ N) :
    (L^2-(k-1)*L)*(N-2*L)^2 ≤
      k*(∑ o ∈ gridSquare N (0,0), (containedTiles t L o).card) := by
  classical
  let A := gridSquare N (0,0)
  let W := gridSquare (N-2*L) ((L:ℤ),(L:ℤ))
  let B := t.tilesOn W
  let I := fun (o : GridCell) (T : Finset GridCell) => T ⊆ gridSquare L o
  have hfilter (o : GridCell) :
      B.filter (I o) ⊆ containedTiles t L o := by
    intro T hT
    obtain ⟨hBT,hSub⟩ := Finset.mem_filter.mp hT
    obtain ⟨a,ha,haT,hEq⟩ := t.mem_tilesOn.mp hBT
    exact Finset.mem_filter.mpr ⟨t.mem_tilesOn.mpr ⟨a,hSub haT,haT,hEq⟩,hSub⟩
  have hSum : (∑ o ∈ A, (B.filter (I o)).card) ≤
      ∑ o ∈ A, (containedTiles t L o).card :=
    Finset.sum_le_sum (fun o _ => Finset.card_le_card (hfilter o))
  refine (lower_incidence_bound A B I ?_ ?_).trans (Nat.mul_le_mul_left k hSum)
  · intro T hT
    obtain ⟨a,ha,haT,_⟩ := t.mem_tilesOn.mp hT
    have hcard := t.tilesOn_card_eq hT
    obtain ⟨C,hC,hCcard⟩ := containment_origins_card_lower L ⟨a,haT⟩
      (t.tilesOn_connected hT) (by rwa [hcard])
    have hsub : C ⊆ A.filter (fun o => I o T) := by
      intro o ho
      have hx : o ∈ cellSquareOrigins L a := mem_cellSquareOrigins.mpr (hC o ho haT)
      exact Finset.mem_filter.mpr ⟨origins_of_inner_cell_subset hN ha hx,hC o ho⟩
    rw [hcard] at hCcard
    exact hCcard.trans (Finset.card_le_card hsub)
  · rw [← t.card_union_tilesOn]
    have h := Finset.card_le_card (t.subset_union_tilesOn W)
    rwa [gridSquare_card] at h

/-- A nonperiodic plane tiling admits a window meeting at most the exact
rational mean bound, rounded down. -/
theorem plane_tiling_reservoir {k : ℕ} (t : PlaneTiling k) (L : ℕ)
    (hk : 0 < k) :
    ∃ o : GridCell,
      k*(t.tilesOn (gridSquare L o)).card ≤ L^2+(k-1)*L := by
  classical
  let U := L^2+(k-1)*L
  let b := U/k
  have hb : k*b ≤ U := by
    dsimp [b]
    simpa [Nat.mul_comm] using Nat.div_mul_le_self U k
  have hgap : U < k*(b+1) := by
    dsimp [b]
    simpa [Nat.mul_comm] using (Nat.lt_div_mul_add (a := U) hk)
  obtain ⟨N,_,hbox⟩ := upper_window (c := L+2*k) hgap
  by_contra! bad
  have hsum : (gridSquare N (0,0)).card*(b+1) ≤
      ∑ o ∈ gridSquare N (0,0), (t.tilesOn (gridSquare L o)).card := by
    calc
      _ = ∑ _o ∈ gridSquare N (0,0), (b+1) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro o _
        by_contra! h
        exact (not_le_of_gt (bad o)) ((Nat.mul_le_mul_left k (by omega : _ ≤ b)).trans hb)
  rw [gridSquare_card] at hsum
  have h' := Nat.mul_le_mul_left k hsum
  rw [show k*(N^2*(b+1)) = (k*(b+1))*N^2 by ring] at h'
  have hi := plane_upper_incidence t L N
  change k*(∑ o ∈ gridSquare N (0,0), (t.tilesOn (gridSquare L o)).card) ≤
    U*(N+(L+2*k))^2 at hi
  omega

/-- A nonperiodic plane tiling admits a window containing at least the exact
rational mean bound, rounded up. -/
theorem plane_tiling_inner_pack {k : ℕ} (t : PlaneTiling k) {L : ℕ}
    (hkL : k ≤ L) :
    ∃ o : GridCell, L^2-(k-1)*L ≤ k*(containedTiles t L o).card := by
  classical
  let U := L^2-(k-1)*L
  by_contra! bad
  have hpos : 0 < k := Finset.card_pos.mpr ⟨(0,0),t.self_mem (0,0)⟩ |>.trans_le
    (t.card_eq (0,0)).le
  have hU : 0 < U := (Nat.zero_le _).trans_lt (bad (0,0))
  let b := (U-1)/k
  have hgap : k*b < U := by
    have h := Nat.div_mul_le_self (U-1) k
    rw [Nat.mul_comm] at h
    change k*b ≤ U-1 at h
    omega
  obtain ⟨N,hN,hbox⟩ := lower_window (c := 2*L) hgap
  have hsum : (∑ o ∈ gridSquare N (0,0), (containedTiles t L o).card) ≤
      (gridSquare N (0,0)).card*b := by
    calc
      _ ≤ ∑ _o ∈ gridSquare N (0,0), b := by
        apply Finset.sum_le_sum
        intro o _
        apply (Nat.le_div_iff_mul_le hpos).mpr
        rw [Nat.mul_comm]
        have h := bad o
        change k*(containedTiles t L o).card < U at h
        omega
      _ = _ := by simp
  rw [gridSquare_card] at hsum
  have h' := Nat.mul_le_mul_left k hsum
  rw [show k*(N^2*b) = (k*b)*N^2 by ring] at h'
  have hi := plane_lower_incidence t hkL hN
  change U*(N-2*L)^2 ≤ k*(∑ o ∈ gridSquare N (0,0), (containedTiles t L o).card) at hi
  omega


/-- Unit grid adjacency is symmetric. -/
theorem gridAdj_symmetric : Symmetric gridAdj := by
  intro x y h
  unfold gridAdj at *
  aesop

private theorem int_interval_walk {α : Type*} {r : α → α → Prop}
    (hs : Symmetric r) (f : ℤ → α) {a b lo hi : ℤ}
    (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi)
    (hstep : ∀ z : ℤ, lo ≤ z → z < hi → r (f z) (f (z+1))) :
    Relation.ReflTransGen r (f a) (f b) := by
  have forward (x y : ℤ) (hx : lo ≤ x) (hy : y ≤ hi) (hxy : x ≤ y) :
      Relation.ReflTransGen r (f x) (f y) := by
    let d := (y-x).toNat
    have hd : x+(d:ℤ) = y := by
      dsimp [d]
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    have rise (n : ℕ) (hn : n ≤ d) :
        Relation.ReflTransGen r (f x) (f (x+(n:ℤ))) := by
      induction n with
      | zero => simpa using (Relation.ReflTransGen.refl (r := r) (a := f x))
      | succ n ih =>
        have hn' : n ≤ d := by omega
        apply (ih hn').tail
        rw [Nat.cast_succ,← add_assoc]
        apply hstep <;> omega
    rw [← hd]
    exact rise d le_rfl
  rcases le_total a b with hab|hba
  · exact forward a b ha.1 hb.2 hab
  · exact (Relation.ReflTransGen.symmetric hs) (forward b a hb.1 ha.2 hba)

theorem gridSquare_nonempty {L : ℕ} (hL : 0 < L) (o : GridCell) :
    (gridSquare L o).Nonempty := by
  refine ⟨o,mem_gridSquare.mpr ?_⟩
  omega

/-- Every pair of cells in a square is joined by a path inside that square. -/
theorem walkConnected_gridSquare (L : ℕ) (o : GridCell) :
    walkConnected gridAdj (gridSquare L o) := by
  intro a ha b hb
  let R := fun x y => x ∈ gridSquare L o ∧ y ∈ gridSquare L o ∧ gridAdj x y
  have hR : Symmetric R := by
    rintro x y ⟨h₁,h₂,h₃⟩
    exact ⟨h₂,h₁,gridAdj_symmetric h₃⟩
  obtain ⟨ha₁,ha₂,ha₃,ha₄⟩ := mem_gridSquare.mp ha
  obtain ⟨hb₁,hb₂,hb₃,hb₄⟩ := mem_gridSquare.mp hb
  have hx : Relation.ReflTransGen R a (b.1,a.2) := by
    exact int_interval_walk hR (fun x => (x,a.2)) ⟨ha₁,ha₂⟩ ⟨hb₁,hb₂⟩
      (fun z h₁ h₂ => by
        change R (z,a.2) (z+1,a.2)
        refine ⟨mem_gridSquare.mpr ?_,mem_gridSquare.mpr ?_,Or.inl ⟨rfl,Or.inl rfl⟩⟩
        · exact ⟨h₁,by simpa only [Prod.fst] using h₂.le,ha₃,ha₄⟩
        · simp only [Prod.fst,Prod.snd]
          exact ⟨by omega,by omega,ha₃,ha₄⟩)
  have hy : Relation.ReflTransGen R (b.1,a.2) b := by
    exact int_interval_walk hR (fun y => (b.1,y)) ⟨ha₃,ha₄⟩ ⟨hb₃,hb₄⟩
      (fun z h₁ h₂ => by
        change R (b.1,z) (b.1,z+1)
        refine ⟨mem_gridSquare.mpr ?_,mem_gridSquare.mpr ?_,Or.inr ⟨rfl,Or.inl rfl⟩⟩
        · exact ⟨hb₁,hb₂,h₁,by simpa only [Prod.snd] using h₂.le⟩
        · simp only [Prod.fst,Prod.snd]
          exact ⟨hb₁,hb₂,by omega,by omega⟩)
  exact hx.trans hy

/-- A path inside a subregion is also a path inside a containing region. -/
theorem path_mono {α : Type*} [DecidableEq α] {adj : α → α → Prop}
    {R S : Finset α} (h : R ⊆ S) {x y : α}
    (p : Relation.ReflTransGen (fun a b => a ∈ R ∧ b ∈ R ∧ adj a b) x y) :
    Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ adj a b) x y :=
  Relation.ReflTransGen.mono (fun _ _ e => ⟨h e.1,h e.2.1,e.2.2⟩) p

/-- The union of all tiles meeting a connected cell set is connected. -/
theorem PlaneTiling.connected_union_tilesOn {k : ℕ} (t : PlaneTiling k)
    {W : Finset GridCell} (hW : walkConnected gridAdj W) :
    walkConnected gridAdj ((t.tilesOn W).biUnion id) := by
  intro x hx y hy
  obtain ⟨T,hT,hxT⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨U,hU,hyU⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨a,haW,haT,_⟩ := t.mem_tilesOn.mp hT
  obtain ⟨b,hbW,hbU,_⟩ := t.mem_tilesOn.mp hU
  have hTsub : T ⊆ (t.tilesOn W).biUnion id :=
    fun _ h => Finset.mem_biUnion.mpr ⟨T,hT,h⟩
  have hUsub : U ⊆ (t.tilesOn W).biUnion id :=
    fun _ h => Finset.mem_biUnion.mpr ⟨U,hU,h⟩
  exact ((path_mono hTsub (t.tilesOn_connected hT x hxT a haT)).trans
    (path_mono (t.subset_union_tilesOn W) (hW a haW b hbW))).trans
    (path_mono hUsub (t.tilesOn_connected hU b hbU y hyU))

/-- The finite contained tiles form an honest disjoint packing of the window. -/
theorem containedTiles_spec {k : ℕ} (t : PlaneTiling k) (L : ℕ) (o : GridCell) :
    (∀ T ∈ containedTiles t L o, T ⊆ gridSquare L o ∧ T.card = k ∧
      walkConnected gridAdj T) ∧
      (↑(containedTiles t L o) : Set (Finset GridCell)).PairwiseDisjoint id := by
  constructor
  · intro T hT
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hT
    exact ⟨h₂,t.tilesOn_card_eq h₁,t.tilesOn_connected h₁⟩
  · intro T hT U hU hne
    exact t.tilesOn_pairwiseDisjoint _ (Finset.mem_filter.mp hT).1 (Finset.mem_filter.mp hU).1 hne


/-- Concrete upper bound for the seven-cell construction. The final attached
seven-cell tile would bring the total area to at most 5621. -/
theorem heptomino_reservoir (t : PlaneTiling 7) :
    ∃ o : GridCell, (t.tilesOn (gridSquare 72 o)).card ≤ 802 ∧
      ((t.tilesOn (gridSquare 72 o)).biUnion id).card ≤ 5614 := by
  obtain ⟨o,h⟩ := plane_tiling_reservoir t 72 (by decide)
  refine ⟨o,?_,?_⟩
  · norm_num at h
    omega
  · rw [t.card_union_tilesOn]
    norm_num at h
    omega

/-- Any smaller planar-tiling shape has at least 804 disjoint copies in some
72-square, strictly more than the 803 target copies allowed by the reservoir. -/
theorem heptomino_smaller_pack {q : ℕ} (t : PlaneTiling q) (hq : q < 7) :
    ∃ o : GridCell, 804 ≤ (containedTiles t 72 o).card := by
  obtain ⟨o,h⟩ := plane_tiling_inner_pack t (L := 72) (by omega)
  refine ⟨o,?_⟩
  have h₁ := Nat.mul_le_mul_right (containedTiles t 72 o).card
    (show q ≤ 6 by omega)
  have h₂ := Nat.mul_le_mul_right 72 (show q-1 ≤ 5 by omega)
  norm_num at h h₂
  omega


/-- Create the cell-labelled tiling from any indexed partition into finite
connected equal-area pieces, for example from a periodic finite quotient. -/
noncomputable def PlaneTiling.ofUnique {ι : Type*} {k : ℕ}
    (pieces : ι → Finset GridCell) (hcover : ∀ a, ∃! i, a ∈ pieces i)
    (hcard : ∀ i, (pieces i).card = k)
    (hconn : ∀ i, walkConnected gridAdj (pieces i)) : PlaneTiling k := by
  classical
  let index : GridCell → ι := fun a => Classical.choose (hcover a)
  have hIndex (a : GridCell) : a ∈ pieces (index a) ∧
      ∀ i, a ∈ pieces i → i = index a := Classical.choose_spec (hcover a)
  refine ⟨fun a => pieces (index a),fun a => (hIndex a).1,?_,
    fun a => hcard (index a),fun a => hconn (index a)⟩
  intro a b hb
  change pieces (index b) = pieces (index a)
  rw [← (hIndex b).2 (index a) hb]

/-- Every cell-labelled tile in the induced tiling is one of the original
indexed pieces. -/
theorem PlaneTiling.ofUnique_tile_range {ι : Type*} {k : ℕ}
    (pieces : ι → Finset GridCell) (hcover : ∀ a, ∃! i, a ∈ pieces i)
    (hcard : ∀ i, (pieces i).card = k)
    (hconn : ∀ i, walkConnected gridAdj (pieces i)) (a : GridCell) :
    ∃ i, (PlaneTiling.ofUnique pieces hcover hcard hconn).tile a = pieces i :=
  ⟨Classical.choose (hcover a),rfl⟩

#print axioms plane_upper_incidence
#print axioms plane_lower_incidence
#print axioms plane_tiling_reservoir
#print axioms plane_tiling_inner_pack
#print axioms PlaneTiling.connected_union_tilesOn
#print axioms heptomino_reservoir
#print axioms heptomino_smaller_pack
#print axioms PlaneTiling.ofUnique_tile_range

end Friedman17.HepExist

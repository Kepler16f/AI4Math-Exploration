import Lean

/-!
# WOWII #367: arithmetic proof kernel and concrete examples
Requires Lean 4.19.0, with no Mathlib dependency.

The abstract inputs are identified in the comments. In particular, this file does not
prove the correspondence from an arbitrary graph-theoretic tree to these input counts,
or the classification of the 20 tree isomorphism classes at order 12.
-/
namespace WOWII367

/-- The minimum sum of k integers increasing strictly from a lower bound lo. -/
def stairs (lo : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => lo + stairs (lo + 1) k

theorem stairs_shift (lo k : Nat) : stairs (lo + 1) k = stairs lo k + k := by
  induction k generalizing lo with
  | zero => simp [stairs]
  | succ k ih =>
    simp only [stairs]
    rw [ih (lo + 1)]
    omega

def triangle (r : Nat) : Nat := stairs 1 r

theorem triangle_succ (r : Nat) : triangle (r + 1) = triangle r + r + 1 := by
  unfold triangle
  rw [stairs, stairs_shift 1 r]
  omega

/-- A list of distinct positive branching excesses, in increasing order. -/
def AscendingFrom (lo : Nat) : List Nat → Prop
  | [] => True
  | a :: as => lo ≤ a ∧ AscendingFrom (a + 1) as

theorem stairs_mono (k lo hi : Nat) (h : lo ≤ hi) :
    stairs lo k ≤ stairs hi k := by
  induction k generalizing lo hi with
  | zero => simp [stairs]
  | succ k ih =>
    simp only [stairs]
    have hs := ih (lo + 1) (hi + 1) (by omega)
    omega

theorem min_sum_of_branching_excesses (lo : Nat) (xs : List Nat)
    (h : AscendingFrom lo xs) : stairs lo xs.length ≤ xs.sum := by
  induction xs generalizing lo with
  | nil => simp [stairs]
  | cons a as ih =>
    change lo ≤ a ∧ AscendingFrom (a + 1) as at h
    simp only [List.length_cons, List.sum_cons, stairs]
    have ha := ih (a + 1) h.2
    have hm := stairs_mono as.length (lo + 1) (a + 1) (by omega)
    omega

/--
Paper Lemma 3 at the edge-count level.
a: vertices outside D; t: size of D; p: components in T[D].
cross: crossing edges; outside: edges in the complement of D.
outInternal/inInternal: the numbers of nonleaves outside/inside D.
The hypotheses are the edge partition, domination and degree counting statements.
-/
theorem parity_bound_from_counts
    (a t p cross outside outInternal inInternal : Nat)
    (hpartition : cross + outside + 1 = a + p)
    (hdom : a ≤ cross) (hcomponents : 2 * p ≤ t)
    (hout : outInternal + a ≤ cross + 2 * outside)
    (hin : inInternal ≤ t) :
    outInternal + inInternal + 2 ≤ t + 2 * (t / 2) := by omega

private theorem triangle_linear (r : Nat) (hr : 3 ≤ r) :
    8 * (r + 2) ≤ 3 * (5 + r + triangle r) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h : 3 ≤ r
    · have hi := ih h
      rw [triangle_succ]
      omega
    · have he : r = 2 := by omega
      subst r
      decide

private theorem triangle_linear_weak (r : Nat) (hr : 4 ≤ r) :
    8 * (r + 2) ≤ 3 * (4 + r + triangle r) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h : 4 ≤ r
    · have hi := ih h
      rw [triangle_succ]
      omega
    · have he : r = 3 := by omega
      subst r
      decide

/-- The main inequality, with the denominator cleared, from the tree counts. -/
theorem strict_mode_from_counts (r b n2 leaves t : Nat)
    (hb : r ≤ b) (hl : 2 + triangle r ≤ leaves)
    (hstrict : leaves < n2)
    (hparity : n2 + b + 2 ≤ t + 2 * (t / 2)) :
    4 * (r + 2) ≤ 3 * t := by
  by_cases h : 3 ≤ r
  · have hi := triangle_linear r h
    omega
  · have hs : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hs with h0 | h1 | h2
    · subst r
      have htri : triangle 0 = 0 := by decide
      omega
    · subst r
      have htri : triangle 1 = 1 := by decide
      omega
    · subst r
      have htri : triangle 2 = 3 := by decide
      omega

/--
Under tied modes, a failed inequality forces one of the two degree profiles.
In the second branch, the degree-sum identity then forces the branching degrees 3 and 4.
This theorem does not count the nonisomorphic trees.
-/
theorem weak_mode_failure_profiles (r b n2 leaves t : Nat)
    (hb : r ≤ b) (hl : 2 + triangle r ≤ leaves)
    (hmode : leaves ≤ n2)
    (hparity : n2 + b + 2 ≤ t + 2 * (t / 2))
    (hfail : 3 * t < 4 * (r + 2)) :
    (r = 0 ∧ b = 0 ∧ n2 = 2 ∧ leaves = 2 ∧ t = 2) ∨
    (r = 2 ∧ b = 2 ∧ n2 = 5 ∧ leaves = 5 ∧ t = 5) := by
  by_cases h : 4 ≤ r
  · have hi := triangle_linear_weak r h
    omega
  · have hs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hs with h0 | h1 | h2 | h3
    · subst r
      have htri : triangle 0 = 0 := by decide
      omega
    · subst r
      have htri : triangle 1 = 1 := by decide
      omega
    · subst r
      have htri : triangle 2 = 3 := by decide
      omega
    · subst r
      have htri : triangle 3 = 6 := by decide
      omega

/-- With two branching vertices, the degree-sum excesses must be 1 and 2. -/
theorem branching_degrees (d e : Nat) (hd : 3 ≤ d) (he : d < e)
    (hs : 2 + (d - 2) + (e - 2) = 5) : d = 3 ∧ e = 4 := by omega

structure EdgeTree where
  order : Nat
  edges : List (Nat × Nat)

def EdgeTree.adj (G : EdgeTree) (u v : Nat) : Bool :=
  G.edges.any fun (x, y) => (x == u && y == v) || (x == v && y == u)

def EdgeTree.degree (G : EdgeTree) (u : Nat) : Nat :=
  ((List.range G.order).filter (G.adj u)).length

def EdgeTree.frequency (G : EdgeTree) (d : Nat) : Nat :=
  ((List.range G.order).filter fun u => G.degree u == d).length

def EdgeTree.distinctDegreeCount (G : EdgeTree) : Nat :=
  ((List.range G.order).filter fun d => G.frequency d > 0).length

def EdgeTree.totalDominates (G : EdgeTree) (D : List Nat) : Bool :=
  (List.range G.order).all fun u => D.any (G.adj u)

def pathEdges (n : Nat) : List (Nat × Nat) :=
  (List.range (n - 1)).map fun k => (k, k + 1)

def path4 : EdgeTree := ⟨4, pathEdges 4⟩
def sharp8 : EdgeTree := ⟨8, pathEdges 7 ++ [(1,7)]⟩
def tied12 : EdgeTree := ⟨12, pathEdges 7 ++ [(0,7),(0,8),(6,9),(6,10),(6,11)]⟩

theorem path4_witness :
    path4.frequency 1 = 2 ∧ path4.frequency 2 = 2 ∧
    path4.distinctDegreeCount = 2 ∧ path4.totalDominates [1,2] = true ∧
    3 * ([1,2] : List Nat).length < 4 * path4.distinctDegreeCount := by decide

theorem sharp8_witness :
    sharp8.frequency 1 = 3 ∧ sharp8.frequency 2 = 4 ∧
    sharp8.frequency 3 = 1 ∧ sharp8.distinctDegreeCount = 3 ∧
    sharp8.totalDominates [1,2,4,5] = true ∧
    3 * ([1,2,4,5] : List Nat).length = 4 * sharp8.distinctDegreeCount := by decide

theorem tied12_witness :
    tied12.frequency 1 = 5 ∧ tied12.frequency 2 = 5 ∧
    tied12.frequency 3 = 1 ∧ tied12.frequency 4 = 1 ∧
    tied12.distinctDegreeCount = 4 ∧ tied12.totalDominates [0,1,2,5,6] = true ∧
    3 * ([0,1,2,5,6] : List Nat).length < 4 * tied12.distinctDegreeCount := by decide


/-- Composition of the edge-parity and distinct-excess arguments. -/
theorem strict_mode_from_edge_data
    (xs : List Nat) (b n2 leaves t p a cross outside outInternal inInternal : Nat)
    (hxs : AscendingFrom 1 xs) (hb : xs.length ≤ b)
    (hl : 2 + xs.sum ≤ leaves) (hmode : leaves < n2)
    (hjoin : outInternal + inInternal = n2 + b)
    (hpartition : cross + outside + 1 = a + p)
    (hdom : a ≤ cross) (hcomponents : 2 * p ≤ t)
    (hout : outInternal + a ≤ cross + 2 * outside) (hin : inInternal ≤ t) :
    4 * (xs.length + 2) ≤ 3 * t := by
  have hmin := min_sum_of_branching_excesses 1 xs hxs
  change triangle xs.length ≤ xs.sum at hmin
  have hp := parity_bound_from_counts a t p cross outside outInternal inInternal
    hpartition hdom hcomponents hout hin
  rw [hjoin] at hp
  exact strict_mode_from_counts xs.length b n2 leaves t hb (by omega) hmode hp

/-- Numerical equalities behind the twelve-vertex core argument. -/
theorem twelve_tight_counts
    (a p cross outside outInternal inInternal : Nat)
    (hpartition : cross + outside + 1 = a + p)
    (hdom : a ≤ cross) (hcomponents : 2 * p ≤ 5)
    (hout : outInternal + a ≤ cross + 2 * outside)
    (hin : inInternal ≤ 5) (hinternal : outInternal + inInternal = 7) :
    p = 2 ∧ cross = a ∧ outside = 1 ∧ outInternal = 2 ∧ inInternal = 5 := by
  omega

/-- Enumerate subsets of exactly k elements, by picking or omitting the head. -/
def chooseK {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (chooseK k xs).map (x :: ·) ++ chooseK (k + 1) xs

theorem mem_chooseK_of_sublist {α : Type} {xs ys : List α} (h : xs.Sublist ys) :
    xs ∈ chooseK xs.length ys := by
  induction h with
  | slnil => simp [chooseK]
  | cons x h ih =>
    rename_i xs ys
    cases xs with
    | nil => simp [chooseK]
    | cons w ws =>
      exact List.mem_append_right _ ih
  | cons₂ x h ih =>
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, ih, rfl⟩)

def EdgeTree.hasTotalDominatorOfSize (G : EdgeTree) (k : Nat) : Bool :=
  (chooseK k (List.range G.order)).any G.totalDominates

/-- Every subset represented as a sublist occurs in the finite search. -/
theorem EdgeTree.noDominatorOfSize {G : EdgeTree} {D : List Nat}
    (h : D.Sublist (List.range G.order))
    (hno : G.hasTotalDominatorOfSize D.length = false) :
    G.totalDominates D = false := by
  cases ht : G.totalDominates D
  · rfl
  · have hm := mem_chooseK_of_sublist h
    have hy : G.hasTotalDominatorOfSize D.length = true :=
      List.any_eq_true.mpr ⟨D, hm, ht⟩
    simp [hy] at hno

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem concrete_minima_search :
    ((List.range 2).all fun k => !path4.hasTotalDominatorOfSize k) = true ∧
    ((List.range 4).all fun k => !sharp8.hasTotalDominatorOfSize k) = true ∧
    ((List.range 5).all fun k => !tied12.hasTotalDominatorOfSize k) = true := by
  decide

/--
The 7-vertex path skeleton: the two marked positions C can be {2,3} or {3,4},
with indexing starting at zero. Degree labels 3 and 4 distinguish the two marked
branching positions. Keep only the lexicographically first placement under reversal.
-/
def pathCorePlacements : List (Nat × Nat) :=
  ((List.range 7).flatMap fun i => (List.range 7).map fun j => (i,j)).filter
    fun (i,j) => i != j && (i < 3 || i == 3 && j < 3) &&
      ((i != 2 && i != 3 && j != 2 && j != 3) ||
       (i != 3 && i != 4 && j != 3 && j != 4))

/-- For the three-arm skeleton: center has label 3 or 4; three possible
positions for the other label are short tip, long tip and its predecessor. -/
def forkCorePlacements : List (Nat × Nat) :=
  [3,4].flatMap fun center => [0,1,2].map fun other => (center, other)

theorem labeled_core_counts :
    pathCorePlacements.length = 14 ∧ forkCorePlacements.length = 6 := by decide


/-- Leaf and branch statistics of a list of positive vertex degrees. -/
def degreeLeafCount : List Nat → Nat
  | [] => 0
  | d :: ds => (if d = 1 then 1 else 0) + degreeLeafCount ds

def degreeExcess : List Nat → Nat
  | [] => 0
  | d :: ds => (d - 2) + degreeExcess ds

theorem degree_balance (ds : List Nat) (hp : ∀ d ∈ ds, 1 ≤ d) :
    ds.sum + degreeLeafCount ds = 2 * ds.length + degreeExcess ds := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    have hd : 1 ≤ d := hp d (by simp)
    have htail : ∀ e ∈ ds, 1 ≤ e := by
      intro e he
      exact hp e (List.mem_cons_of_mem d he)
    have ht := ih htail
    simp only [List.length_cons, List.sum_cons, degreeLeafCount, degreeExcess]
    by_cases h : d = 1 <;> simp [h] <;> omega

/-- The tree degree identity once the degree sum is known to be 2(n−1). -/
theorem tree_leaf_identity (ds : List Nat) (hp : ∀ d ∈ ds, 1 ≤ d)
    (hhandshake : ds.sum + 2 = 2 * ds.length) :
    degreeLeafCount ds = 2 + degreeExcess ds := by
  have hb := degree_balance ds hp
  omega

/-- The counterexample minima for subsets, represented canonically as sublists. -/
theorem concrete_minima_no_smaller
    (D : List Nat) :
    (D.Sublist (List.range path4.order) → D.length < 2 →
      path4.totalDominates D = false) ∧
    (D.Sublist (List.range sharp8.order) → D.length < 4 →
      sharp8.totalDominates D = false) ∧
    (D.Sublist (List.range tied12.order) → D.length < 5 →
      tied12.totalDominates D = false) := by
  have mk {G : EdgeTree} {k : Nat}
      (hh : ((List.range k).all fun j => !G.hasTotalDominatorOfSize j) = true)
      (hs : D.Sublist (List.range G.order)) (hl : D.length < k) :
      G.totalDominates D = false := by
    have hmem : D.length ∈ List.range k := List.mem_range.mpr hl
    have hb := List.all_eq_true.mp hh D.length hmem
    exact G.noDominatorOfSize hs (by simpa using hb)
  exact ⟨mk concrete_minima_search.1, mk concrete_minima_search.2.1,
    mk concrete_minima_search.2.2⟩

#print axioms tree_leaf_identity
#print axioms concrete_minima_no_smaller
#print axioms strict_mode_from_edge_data
#print axioms twelve_tight_counts
#print axioms concrete_minima_search
#print axioms labeled_core_counts
#print axioms min_sum_of_branching_excesses
#print axioms parity_bound_from_counts
#print axioms strict_mode_from_counts
#print axioms weak_mode_failure_profiles
#print axioms path4_witness
#print axioms sharp8_witness
#print axioms tied12_witness

end WOWII367

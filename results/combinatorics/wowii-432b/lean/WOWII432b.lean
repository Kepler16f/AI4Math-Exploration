import Lean

/-! WOWII #432b. A finite simple graph is represented by a nodup vertex list
and a symmetric irreflexive relation. No Mathlib dependency. -/
namespace WOWII432b

universe u
structure Graph (V : Type u) where
  vertices : List V
  complete : ∀ v : V, v ∈ vertices
  nodup : vertices.Nodup
  adj : V → V → Prop
  symm : ∀ {v w}, adj v w → adj w v
  loopless : ∀ v, ¬ adj v v

namespace Graph
variable {V : Type u} (G : Graph V)

inductive Walk (G : Graph V) : V → V → Nat → Prop
  | nil (v) : Walk G v v 0
  | cons {v w z k} : G.adj v w → Walk G w z k → Walk G v z (k+1)

def Connected : Prop := ∀ v w, ∃ k, Walk G v w k

def Leaf (v : V) : Prop :=
  ∃ w, G.adj v w ∧ ∀ z, G.adj v z → z = w

def Support (v : V) : Prop :=
  ∃ w, G.Leaf w ∧ G.adj v w

def Independent (I : List V) : Prop :=
  ∀ v ∈ I, ∀ w ∈ I, ¬ G.adj v w

def Dominates (I : List V) : Prop :=
  ∀ v, v ∈ I ∨ ∃ w ∈ I, G.adj v w

noncomputable def select (p : V → Prop) : List V := by
  classical
  exact G.vertices.filter (fun v => decide (p v))

@[simp] theorem mem_select (p : V → Prop) (v : V) :
    v ∈ G.select p ↔ p v := by
  classical
  simp [select, G.complete]

theorem select_nodup (p : V → Prop) : (G.select p).Nodup := by
  classical
  exact List.filter_sublist.nodup G.nodup

noncomputable def SupportsCount : Nat := (G.select G.Support).length

private theorem length_le_subset {α : Type u} {xs ys : List α}
    (hn : xs.Nodup) (h : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hnot, hnd⟩ := List.nodup_cons.mp hn
    have hx := h x (by simp)
    have hh : ∀ z ∈ xs, z ∈ ys.erase x := by
      intro z hz
      have hne : z ≠ x := by intro e; subst z; exact hnot hz
      exact (List.mem_erase_of_ne hne).2 (h z (by simp [hz]))
    have hs := ih hnd hh
    rw [List.length_erase_of_mem hx] at hs
    have hpos : ys ≠ [] := by intro e; simp [e] at hx
    cases ys with
    | nil => contradiction
    | cons y ys => simp at hs ⊢; omega

private theorem split_len (p : V → Prop) :
    (G.select p).length + (G.select (fun v => ¬ p v)).length = G.vertices.length := by
  classical
  unfold select
  generalize G.vertices = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : p x <;> simp [h] at * <;> omega

private theorem map_nodup_of_injOn {α β : Type u} {xs : List α} {f : α → β}
    (h : xs.Nodup) (hf : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      obtain ⟨z,hz,he⟩ := List.mem_map.mp hm
      have hz' : z = x := hf z (by simp [hz]) x (by simp) he
      subst z
      exact hx hz
    · exact ih hxs (fun a ha b hb => hf a (by simp [ha]) b (by simp [hb]))

private theorem walk_stays_pair {v w : V}
    (hv : ∀ x, G.adj v x → x = w) (hw : ∀ x, G.adj w x → x = v)
    {x y : V} {k : Nat} (h : Walk G x y k) (hx : x = v ∨ x = w) :
    y = v ∨ y = w := by
  induction h with
  | nil _ => exact hx
  | @cons x z y k hadj _ ih =>
    apply ih
    rcases hx with q | q
    · subst x
      exact Or.inr (hv z hadj)
    · subst x
      exact Or.inl (hw z hadj)

theorem leaves_nonadjacent (hc : G.Connected) (hn : 2 < G.vertices.length)
    {v w : V} (hv : G.Leaf v) (hw : G.Leaf w) : ¬ G.adj v w := by
  intro he
  obtain ⟨_,_,h1⟩ := hv
  obtain ⟨_,_,h2⟩ := hw
  have hvw : ∀ x, G.adj v x → x = w := fun x hx => (h1 x hx).trans (h1 w he).symm
  have hwv : ∀ x, G.adj w x → x = v := fun x hx => (h2 x hx).trans (h2 v (G.symm he)).symm
  have hs : ∀ x ∈ G.vertices, x ∈ [v,w] := by
    intro x _
    obtain ⟨k,hk⟩ := hc v x
    have hp := G.walk_stays_pair hvw hwv hk (Or.inl rfl)
    simpa using hp
  have hlen := length_le_subset G.nodup hs
  simp at hlen
  omega

theorem leaf_not_support (hc : G.Connected) (hn : 2 < G.vertices.length)
    {v : V} (h : G.Leaf v) : ¬ G.Support v := by
  intro hs
  obtain ⟨w,hw,he⟩ := hs
  exact G.leaves_nonadjacent hc hn h hw he

private theorem extend_aux (todo I : List V) (hnd : I.Nodup) (hind : G.Independent I) :
    ∃ J : List V, J.Nodup ∧ G.Independent J ∧
      (∀ v ∈ I, v ∈ J) ∧ (∀ v ∈ todo, v ∈ J ∨ ∃ w ∈ J, G.adj v w) := by
  classical
  induction todo generalizing I with
  | nil => exact ⟨I,hnd,hind,fun _ h => h,by simp⟩
  | cons x xs ih =>
    by_cases hx : x ∈ I ∨ ∃ w ∈ I, G.adj x w
    · obtain ⟨J,hn,hj,hi,hd⟩ := ih I hnd hind
      refine ⟨J,hn,hj,hi,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with e | hm
      · subst v
        rcases hx with h | ⟨w,hw,ha⟩
        · exact Or.inl (hi _ h)
        · exact Or.inr ⟨w,hi _ hw,ha⟩
      · exact hd _ hm
    · have hn : x ∉ I := fun h => hx (Or.inl h)
      have ha : ∀ v ∈ I, ¬ G.adj x v := fun v hv h => hx (Or.inr ⟨v,hv,h⟩)
      have hj : G.Independent (x :: I) := by
        intro v hv w hw he
        rcases List.mem_cons.mp hv with ev | hv
        · rcases List.mem_cons.mp hw with ew | hw
          · rw [ev,ew] at he
            exact G.loopless x he
          · exact ha w hw (ev ▸ he)
        · rcases List.mem_cons.mp hw with ew | hw
          · exact ha v hv (G.symm (ew ▸ he))
          · exact hind _ hv _ hw he
      obtain ⟨J,hJ,hiJ,hin,hd⟩ := ih (x::I) (List.nodup_cons.mpr ⟨hn,hnd⟩) hj
      refine ⟨J,hJ,hiJ,fun v hv => hin v (by simp [hv]),?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact Or.inl (hin _ (by simp))
      · exact hd _ hv

theorem nonparity_bound (hc : G.Connected) (hn : 2 < G.vertices.length) :
    ∃ J : List V, J.Nodup ∧ G.Independent J ∧ G.Dominates J ∧
      J.length + G.SupportsCount ≤ G.vertices.length := by
  have hI : G.Independent (G.select G.Leaf) := by
    intro v hv w hw
    exact G.leaves_nonadjacent hc hn ((G.mem_select _ _).1 hv) ((G.mem_select _ _).1 hw)
  obtain ⟨J,hnd,hi,hs,hd⟩ := G.extend_aux G.vertices _ (G.select_nodup G.Leaf) hI
  refine ⟨J,hnd,hi,fun v => hd v (G.complete v),?_⟩
  have hsub : ∀ v ∈ J, v ∈ G.select (fun x => ¬ G.Support x) := by
    intro v hv
    apply (G.mem_select _ _).2
    intro h
    obtain ⟨w,hw,ha⟩ := h
    exact hi v hv w (hs w ((G.mem_select _ _).2 hw)) ha
  have hlen := length_le_subset hnd hsub
  have hsplit := G.split_len G.Support
  unfold SupportsCount
  omega

/-- A proper coloring with two Boolean colors. -/
def Proper (c : V → Bool) : Prop := ∀ v w, G.adj v w → c v ≠ c w

noncomputable def representative (v : V) : V := by
  classical
  exact if h : G.Support v then Classical.choose h else v

theorem representative_spec {v : V} (h : G.Support v) :
    G.Leaf (G.representative v) ∧ G.adj v (G.representative v) := by
  classical
  simpa [representative, h] using Classical.choose_spec h

noncomputable def toPart (c : V → Bool) (b : Bool) (v : V) : V := by
  classical
  exact if c v = b then v else G.representative v

theorem support_count_le_part (hc : G.Connected) (hn : 2 < G.vertices.length)
    (c : V → Bool) (hcol : G.Proper c) (b : Bool) :
    G.SupportsCount ≤ (G.select (fun v => c v = b)).length := by
  classical
  let f := G.toPart c b
  have hs {x : V} (hx : x ∈ G.select G.Support) := (G.mem_select _ _).1 hx
  have hf (x : V) (hx : G.Support x) : c (f x) = b := by
    by_cases h : c x = b
    · simp [f, toPart, h]
    · have hne := hcol x (G.representative x) (G.representative_spec hx).2
      simp [f, toPart, h]
      cases ec : c x <;> cases ed : c (G.representative x) <;> cases b <;>
        simp_all
  have hinj : ∀ x ∈ G.select G.Support, ∀ y ∈ G.select G.Support, f x = f y → x = y := by
    intro x hx y hy h
    have hx' := hs hx
    have hy' := hs hy
    by_cases ex : c x = b <;> by_cases ey : c y = b
    · simpa [f,toPart,ex,ey] using h
    · have he : x = G.representative y := by simpa [f,toPart,ex,ey] using h
      exact False.elim (G.leaf_not_support hc hn (he ▸ (G.representative_spec hy').1) hx')
    · have he : G.representative x = y := by simpa [f,toPart,ex,ey] using h
      exact False.elim (G.leaf_not_support hc hn (he ▸ (G.representative_spec hx').1) hy')
    · have he : G.representative x = G.representative y := by simpa [f,toPart,ex,ey] using h
      obtain ⟨w,_,hw⟩ := (G.representative_spec hx').1
      have ha := G.symm (G.representative_spec hx').2
      have hb := G.symm (G.representative_spec hy').2
      rw [← he] at hb
      exact (hw _ ha).trans (hw _ hb).symm
  have hnd := map_nodup_of_injOn (G.select_nodup G.Support) hinj
  have hm : ∀ v ∈ (G.select G.Support).map f, v ∈ G.select (fun v => c v = b) := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    exact (G.mem_select _ _).2 (hf w (hs hw))
  simpa [SupportsCount] using length_le_subset hnd hm


theorem has_neighbor (hc : G.Connected) (hn : 2 < G.vertices.length) (v : V) :
    ∃ w, G.adj v w := by
  classical
  by_cases h : ∃ w, G.adj v w
  · exact h
  · have hall : ∀ w ∈ G.vertices, w ∈ [v] := by
      intro w hw
      obtain ⟨k,hk⟩ := hc v w
      cases hk with
      | nil => simp
      | cons he _ => exact False.elim (h ⟨_,he⟩)
    have hl := length_le_subset G.nodup hall
    simp at hl
    omega

theorem part_independent_dominating (hc : G.Connected) (hn : 2 < G.vertices.length)
    (c : V → Bool) (hcol : G.Proper c) (b : Bool) :
    G.Independent (G.select (fun v => c v = b)) ∧
    G.Dominates (G.select (fun v => c v = b)) := by
  constructor
  · intro v hv w hw he
    exact hcol v w he (((G.mem_select _ _).1 hv).trans ((G.mem_select _ _).1 hw).symm)
  · intro v
    by_cases h : c v = b
    · exact Or.inl ((G.mem_select _ _).2 h)
    · obtain ⟨w,he⟩ := G.has_neighbor hc hn v
      have hh := hcol v w he
      have heq : c w = b := by
        cases b <;> cases hv : c v <;> cases hw : c w <;> simp_all
      exact Or.inr ⟨w,(G.mem_select _ _).2 heq,he⟩

theorem walk_even_iff_color (c : V → Bool) (hcol : G.Proper c)
    {v w : V} {k : Nat} (h : Walk G v w k) : k % 2 = 0 ↔ c w = c v := by
  induction h with
  | nil => simp
  | @cons x y z k he _ ih =>
    have hn := hcol x y he
    cases hx : c x <;> cases hy : c y <;> cases hz : c z <;>
      simp_all <;> omega

/-- Any shortest-path metric has this stronger-than-needed path witness.
For bipartite graphs the parity is the same for every walk between two vertices. -/
def Witnesses (d : V → V → Nat) : Prop := ∀ v w, Walk G v w (d v w)

noncomputable def imbalance (d : V → V → Nat) (v : V) : Int :=
  ((G.select fun w => d v w % 2 = 0).length : Int) -
  ((G.select fun w => d v w % 2 ≠ 0).length : Int)

def minFrom (f : V → Int) (z : Int) : List V → Int
  | [] => z
  | x :: xs => min (f x) (minFrom f z xs)

private theorem le_minFrom (f : V → Int) (z lo : Int) (xs : List V)
    (hz : lo ≤ z) (h : ∀ x ∈ xs, lo ≤ f x) : lo ≤ minFrom f z xs := by
  induction xs with
  | nil => exact hz
  | cons x xs ih =>
    exact Int.le_min.mpr ⟨h x (by simp), (ih (fun y hy => h y (by simp [hy])) )⟩

private theorem minFrom_le_at (f : V → Int) (z : Int) {xs : List V}
    {x : V} (hx : x ∈ xs) : minFrom f z xs ≤ f x := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hy
    · exact Int.min_le_left _ _
    · exact Int.le_trans (Int.min_le_right _ _) (ih hy)

/-- Initial seed n is at least every imbalance, so on nonempty graphs
this is exactly the minimum over vertices. -/
noncomputable def minImbalance (d : V → V → Nat) : Int :=
  minFrom (G.imbalance d) G.vertices.length G.vertices

theorem minImbalance_spec (d : V → V → Nat) (z : Int) (hne : G.vertices ≠ []) :
    z ≤ G.minImbalance d ↔ ∀ v, z ≤ G.imbalance d v := by
  constructor
  · intro h v
    exact Int.le_trans h (minFrom_le_at _ _ (G.complete v))
  · intro h
    cases he : G.vertices with
    | nil => exact False.elim (hne he)
    | cons v vs =>
      have hb := h v
      have heven : (G.select fun w => d v w % 2 = 0).length ≤ G.vertices.length := by
        classical
        exact List.length_filter_le _ _
      unfold imbalance at hb
      have hz : z ≤ (G.vertices.length : Int) := by omega
      exact le_minFrom _ _ _ _ hz (fun v _ => h v)

theorem imbalance_in_part (d : V → V → Nat) (hd : G.Witnesses d)
    (c : V → Bool) (hc : G.Proper c) (v : V) :
    G.imbalance d v =
      ((G.select fun w => c w = c v).length : Int) -
      ((G.select fun w => c w ≠ c v).length : Int) := by
  classical
  have he : G.select (fun w => d v w % 2 = 0) = G.select (fun w => c w = c v) := by
    unfold select
    apply List.filter_congr
    intro w _
    simp [G.walk_even_iff_color c hc (hd v w)]
  have ho : G.select (fun w => d v w % 2 ≠ 0) = G.select (fun w => c w ≠ c v) := by
    unfold select
    apply List.filter_congr
    intro w _
    simp [G.walk_even_iff_color c hc (hd v w)]
  simp [imbalance,he,ho]

theorem part_lower_bound_on_imbalance (d : V → V → Nat) (hd : G.Witnesses d)
    (c : V → Bool) (hc : G.Proper c) (b : Bool)
    (hsmall : (G.select fun w => c w = b).length ≤
      (G.select fun w => c w ≠ b).length) :
    ((G.select fun w => c w = b).length : Int) -
      ((G.select fun w => c w ≠ b).length : Int) ≤ G.minImbalance d := by
  apply le_minFrom
  · have ha := G.split_len (fun w => c w = b)
    omega
  · intro v _
    rw [G.imbalance_in_part d hd c hc]
    by_cases h : c v = b
    · simp [h]
    · have e1 : (fun w => c w = c v) = (fun w => c w ≠ b) := by
        funext w
        apply propext
        cases hv : c v <;> cases hw : c w <;> cases b <;> simp_all
      have e2 : (fun w => c w ≠ c v) = (fun w => c w = b) := by
        funext w
        apply propext
        cases hv : c v <;> cases hw : c w <;> cases b <;> simp_all
      rw [e1,e2]
      omega

theorem smaller_color (c : V → Bool) :
    ∃ b : Bool, (G.select fun w => c w = b).length ≤
      (G.select fun w => c w ≠ b).length := by
  have ef : (fun w => c w ≠ false) = (fun w => c w = true) := by
    funext w
    apply propext
    cases c w <;> decide
  have et : (fun w => c w ≠ true) = (fun w => c w = false) := by
    funext w
    apply propext
    cases c w <;> decide
  by_cases hh : (G.select fun w => c w = false).length ≤ (G.select fun w => c w = true).length
  · exact ⟨false,by rw [ef]; exact hh⟩
  · exact ⟨true,by rw [et]; omega⟩

def Bipartite : Prop := ∃ c, G.Proper c

noncomputable def correction (d : V → V → Nat) : Int := by
  classical
  exact if G.Bipartite then G.minImbalance d else 0

/-- WOWII #432b, in existence form. The integer inequality is rearranged by
adding |S| on both sides; existence of D implies the same bound for i(G). -/
theorem wowii432b (hc : G.Connected) (hn : 2 < G.vertices.length)
    (d : V → V → Nat) (hd : G.Witnesses d) :
    ∃ J : List V, J.Nodup ∧ G.Independent J ∧ G.Dominates J ∧
      (J.length : Int) + (G.SupportsCount : Int) ≤
        (G.vertices.length : Int) + G.correction d := by
  classical
  by_cases hb : G.Bipartite
  · obtain ⟨c,hcol⟩ := hb
    obtain ⟨b,hsmall⟩ := G.smaller_color c
    obtain ⟨hi,hdom⟩ := G.part_independent_dominating hc hn c hcol b
    have hs := G.support_count_le_part hc hn c hcol b
    have hmin := G.part_lower_bound_on_imbalance d hd c hcol b hsmall
    have hsplit := G.split_len (fun w => c w = b)
    change (G.select (fun w => c w = b)).length + (G.select (fun w => c w ≠ b)).length = G.vertices.length at hsplit
    refine ⟨G.select (fun w => c w = b),G.select_nodup _,hi,hdom,?_⟩
    have hbp : G.Bipartite := ⟨c,hcol⟩
    simp only [correction, if_pos hbp]
    omega
  · obtain ⟨J,hnd,hi,hdom,hlen⟩ := G.nonparity_bound hc hn
    refine ⟨J,hnd,hi,hdom,?_⟩
    simp only [correction, if_neg hb]
    omega

#print axioms leaves_nonadjacent
#print axioms nonparity_bound
#print axioms support_count_le_part
#print axioms walk_even_iff_color
#print axioms wowii432b

private theorem leastNat (p : Nat → Prop) (hp : ∃ k, p k) :
    ∃ k, p k ∧ ∀ l, p l → k ≤ l := by
  classical
  have aux (n : Nat) (h : ∃ k, k ≤ n ∧ p k) :
      ∃ k, p k ∧ ∀ l, p l → k ≤ l := by
    induction n with
    | zero =>
      obtain ⟨k,hkn,hk⟩ := h
      have he : k = 0 := by omega
      subst k
      exact ⟨0,hk,fun l _ => Nat.zero_le l⟩
    | succ n ih =>
      by_cases hh : ∃ k, k ≤ n ∧ p k
      · exact ih hh
      · obtain ⟨k,hkn,hk⟩ := h
        exact ⟨k,hk,fun l hl => by
          by_cases hle : k ≤ l
          · exact hle
          · exact False.elim (hh ⟨l,by omega,hl⟩)⟩
  obtain ⟨k,hk⟩ := hp
  exact aux k ⟨k,Nat.le_refl k,hk⟩

private theorem shortestExists (hc : G.Connected) (v w : V) :
    ∃ k, Walk G v w k ∧ ∀ l, Walk G v w l → k ≤ l :=
  leastNat _ (hc v w)

/-- The length of a shortest path, defined as the least length of any walk. -/
noncomputable def distance (hc : G.Connected) (v w : V) : Nat :=
  Classical.choose (G.shortestExists hc v w)

theorem distance_spec (hc : G.Connected) (v w : V) :
    Walk G v w (G.distance hc v w) ∧ ∀ k, Walk G v w k → G.distance hc v w ≤ k :=
  Classical.choose_spec (G.shortestExists hc v w)

theorem distance_self (hc : G.Connected) (v : V) : G.distance hc v v = 0 := by
  have h := (G.distance_spec hc v v).2 0 (Walk.nil v)
  omega

def HasIndDomSize (k : Nat) : Prop :=
  ∃ D : List V, D.Nodup ∧ G.Independent D ∧ G.Dominates D ∧ D.length = k

private theorem indDomExists (hc : G.Connected) (hn : 2 < G.vertices.length) :
    ∃ k, G.HasIndDomSize k ∧ ∀ l, G.HasIndDomSize l → k ≤ l := by
  obtain ⟨D,hnd,hi,hdom,_⟩ := G.nonparity_bound hc hn
  exact leastNat _ ⟨D.length,D,hnd,hi,hdom,rfl⟩

/-- i(G), the minimum size of an independent dominating set. -/
noncomputable def indDomNumber (hc : G.Connected) (hn : 2 < G.vertices.length) : Nat :=
  Classical.choose (G.indDomExists hc hn)

theorem indDomNumber_spec (hc : G.Connected) (hn : 2 < G.vertices.length) :
    G.HasIndDomSize (G.indDomNumber hc hn) ∧
      ∀ k, G.HasIndDomSize k → G.indDomNumber hc hn ≤ k :=
  Classical.choose_spec (G.indDomExists hc hn)

/-- The conjecture with the intrinsic shortest distance and independent domination
number, for all finite connected simple graphs of order at least three. -/
theorem conjecture432b (hc : G.Connected) (hn : 2 < G.vertices.length) :
    (G.indDomNumber hc hn : Int) ≤
      (G.vertices.length : Int) - (G.SupportsCount : Int) +
        G.correction (G.distance hc) := by
  have hw : G.Witnesses (G.distance hc) := fun v w => (G.distance_spec hc v w).1
  obtain ⟨J,hnd,hi,hdom,hineq⟩ := G.wowii432b hc hn _ hw
  have hle := (G.indDomNumber_spec hc hn).2 J.length ⟨J,hnd,hi,hdom,rfl⟩
  omega

#print axioms conjecture432b

theorem lower_bound_supports (hc : G.Connected) (hn : 2 < G.vertices.length)
    (D : List V) (hd : G.Dominates D) :
    G.SupportsCount ≤ D.length := by
  classical
  let f (v : V) := if v ∈ D then v else G.representative v
  have hinj : ∀ x ∈ G.select G.Support, ∀ y ∈ G.select G.Support, f x = f y → x = y := by
    intro x hx y hy h
    have hx' := (G.mem_select _ _).1 hx
    have hy' := (G.mem_select _ _).1 hy
    by_cases ex : x ∈ D <;> by_cases ey : y ∈ D
    · simpa [f,ex,ey] using h
    · have he : x = G.representative y := by simpa [f,ex,ey] using h
      exact False.elim (G.leaf_not_support hc hn (he ▸ (G.representative_spec hy').1) hx')
    · have he : G.representative x = y := by simpa [f,ex,ey] using h
      exact False.elim (G.leaf_not_support hc hn (he ▸ (G.representative_spec hx').1) hy')
    · have he : G.representative x = G.representative y := by simpa [f,ex,ey] using h
      obtain ⟨w,_,hw⟩ := (G.representative_spec hx').1
      have ha := G.symm (G.representative_spec hx').2
      have hb := G.symm (G.representative_spec hy').2
      rw [← he] at hb
      exact (hw _ ha).trans (hw _ hb).symm
  have hm : ∀ v ∈ (G.select G.Support).map f, v ∈ D := by
    intro v hm
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    have hs := G.representative_spec ((G.mem_select _ _).1 hx)
    by_cases he : x ∈ D
    · simp [f,he]
    · obtain ⟨z,_,hz⟩ := hs.1
      have hdom := hd (G.representative x)
      rcases hdom with ht | ⟨y,hy,ha⟩
      · simpa [f,he] using ht
      · have eq : y = x := (hz _ ha).trans (hz _ (G.symm hs.2)).symm
        exact False.elim (he (eq ▸ hy))
  simpa [SupportsCount] using length_le_subset
    (map_nodup_of_injOn (G.select_nodup G.Support) hinj) hm

theorem minImbalance_eq_small_diff (hc : G.Connected) (hn : 2 < G.vertices.length)
    (d : V → V → Nat) (hd : G.Witnesses d) (c : V → Bool) (hcol : G.Proper c) (b : Bool)
    (hsmall : (G.select fun w => c w = b).length ≤
      (G.select fun w => c w ≠ b).length) :
    G.minImbalance d =
      ((G.select fun w => c w = b).length : Int) -
      ((G.select fun w => c w ≠ b).length : Int) := by
  have hlo := G.part_lower_bound_on_imbalance d hd c hcol b hsmall
  have heq : ∃ v, c v = b := by
    cases h : G.vertices with
    | nil => simp [h] at hn
    | cons v vs =>
      by_cases e : c v = b
      · exact ⟨v,e⟩
      · obtain ⟨w,hew⟩ := G.has_neighbor hc hn v
        have hh := hcol v w hew
        refine ⟨w,?_⟩
        cases b <;> cases hv : c v <;> cases hw : c w <;> simp_all
  obtain ⟨v,hv⟩ := heq
  have hi := minFrom_le_at (G.imbalance d) G.vertices.length (G.complete v)
  change G.minImbalance d ≤ G.imbalance d v at hi
  rw [G.imbalance_in_part d hd c hcol v,hv] at hi
  omega

theorem equality_bipartite (hc : G.Connected) (hn : 2 < G.vertices.length)
    (c : V → Bool) (hcol : G.Proper c) (b : Bool)
    (hsmall : (G.select fun w => c w = b).length ≤
      (G.select fun w => c w ≠ b).length) :
    (G.indDomNumber hc hn : Int) =
      (G.vertices.length : Int) - (G.SupportsCount : Int) + G.correction (G.distance hc)
    ↔ G.SupportsCount = (G.select fun w => c w = b).length := by
  have hbp : G.Bipartite := ⟨c,hcol⟩
  have hw : G.Witnesses (G.distance hc) := fun v w => (G.distance_spec hc v w).1
  have hmin := G.minImbalance_eq_small_diff hc hn _ hw c hcol b hsmall
  have hcount := G.split_len (fun w => c w = b)
  change (G.select (fun w => c w = b)).length + (G.select (fun w => c w ≠ b)).length = G.vertices.length at hcount
  obtain ⟨hi,hdom⟩ := G.part_independent_dominating hc hn c hcol b
  have hu := (G.indDomNumber_spec hc hn).2 _
    ⟨G.select (fun w => c w = b),G.select_nodup _,hi,hdom,rfl⟩
  obtain ⟨D,_,_,hd,he⟩ := (G.indDomNumber_spec hc hn).1
  have hl := G.lower_bound_supports hc hn D hd
  have hs := G.support_count_le_part hc hn c hcol b
  simp only [correction,if_pos hbp,hmin]
  omega

#print axioms equality_bipartite

/-- A graph is a corona here if it consists of a support-vertex core, with
each support adjacent to exactly one outside vertex, and every outside
vertex a leaf. Connectedness of the core then follows from connectedness of G. -/
def Corona : Prop :=
  (∀ v, ¬ G.Support v → G.Leaf v) ∧
  (∀ v, G.Support v → ∃ w, G.Leaf w ∧ G.adj v w ∧
    ∀ z, G.Leaf z → G.adj v z → z = w)

private theorem length_lt_omits {α : Type u} {xs ys : List α}
    (hn : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys)
    {x : α} (hy : x ∈ ys) (hx : x ∉ xs) : xs.length < ys.length := by
  classical
  have hh : ∀ z ∈ xs, z ∈ ys.erase x := by
    intro z hz
    have he : z ≠ x := fun e => hx (e ▸ hz)
    exact (List.mem_erase_of_ne he).2 (hsub z hz)
  have hl := length_le_subset hn hh
  rw [List.length_erase_of_mem hy] at hl
  have hpos : ys ≠ [] := by intro e; simp [e] at hy
  cases ys with
  | nil => contradiction
  | cons y ys => simp at hl ⊢; omega

theorem independent_domination_eq_complement_supports_iff_corona
    (hc : G.Connected) (hn : 2 < G.vertices.length) :
    G.indDomNumber hc hn + G.SupportsCount = G.vertices.length ↔ G.Corona := by
  classical
  let U := G.select (fun v => ¬ G.Support v)
  have hU : ∀ v, v ∈ U ↔ ¬ G.Support v := fun v => G.mem_select _ v
  have hU_nd : U.Nodup := G.select_nodup _
  have sumU : U.length + G.SupportsCount = G.vertices.length := by
    have h := G.split_len G.Support
    change G.SupportsCount + U.length = G.vertices.length at h
    omega
  constructor
  · intro eq
    have heq : G.indDomNumber hc hn = U.length := by omega
    have hI : G.Independent (G.select G.Leaf) := by
      intro v hv w hw
      exact G.leaves_nonadjacent hc hn ((G.mem_select _ _).1 hv) ((G.mem_select _ _).1 hw)
    obtain ⟨J,hJnd,hJi,hPJ,hJd⟩ := G.extend_aux G.vertices _ (G.select_nodup G.Leaf) hI
    have hdom : G.Dominates J := fun v => hJd v (G.complete v)
    have hjSub : ∀ v ∈ J, v ∈ U := by
      intro v hv
      apply (hU v).2
      intro h
      obtain ⟨w,hw,he⟩ := h
      exact hJi v hv w (hPJ _ ((G.mem_select _ _).2 hw)) he
    have minJ := (G.indDomNumber_spec hc hn).2 J.length ⟨J,hJnd,hJi,hdom,rfl⟩
    have hback : ∀ v ∈ U, v ∈ J := by
      intro v hv
      by_cases h : v ∈ J
      · exact h
      · have hl := length_lt_omits hJnd hjSub hv h
        omega
    have hInd : G.Independent U := fun v hv w hw => hJi v (hback v hv) w (hback w hw)
    have uniqueU : ∀ s, G.Support s → ∀ x ∈ U, ∀ y ∈ U,
        G.adj s x → G.adj s y → x = y := by
      intro s hs x hx y hy hax hay
      by_cases hxy : x = y
      · exact hxy
      · let R := G.select (fun v => ¬ G.Support v ∧ ¬ G.adj s v)
        have hR : ∀ v, v ∈ R ↔ ¬ G.Support v ∧ ¬ G.adj s v := fun v => G.mem_select _ v
        have hR_nd : R.Nodup := G.select_nodup _
        let W := s :: R
        have hnd : W.Nodup := List.nodup_cons.mpr
          ⟨fun h => ((hR _).1 h).1 hs,hR_nd⟩
        have hind : G.Independent W := by
          intro v hv w hw he
          rcases List.mem_cons.mp hv with ev | hv
          · rcases List.mem_cons.mp hw with ew | hw
            · rw [ev,ew] at he
              exact G.loopless s he
            · exact ((hR _).1 hw).2 (ev ▸ he)
          · rcases List.mem_cons.mp hw with ew | hw
            · exact ((hR _).1 hv).2 (G.symm (ew ▸ he))
            · exact hInd _ ((hU _).2 ((hR _).1 hv).1) _
                ((hU _).2 ((hR _).1 hw).1) he
        have hdomW : G.Dominates W := by
          intro v
          by_cases ev : v = s
          · exact Or.inl (List.mem_cons.mpr (Or.inl ev))
          · by_cases es : G.Support v
            · obtain ⟨w,hw,he⟩ := es
              have h1 := G.leaf_not_support hc hn hw
              obtain ⟨z,_,hu⟩ := hw
              have h2 : ¬ G.adj s w := by
                intro h
                exact ev ((hu _ (G.symm he)).trans (hu _ (G.symm h)).symm)
              exact Or.inr ⟨w,List.mem_cons.mpr (Or.inr ((hR _).2 ⟨h1,h2⟩)),he⟩
            · by_cases ea : G.adj s v
              · exact Or.inr ⟨s,by simp [W],G.symm ea⟩
              · exact Or.inl (List.mem_cons.mpr (Or.inr ((hR _).2 ⟨es,ea⟩)))
        have hxR : x ∉ R := fun h => ((hR _).1 h).2 hax
        have hyR : y ∉ R := fun h => ((hR _).1 h).2 hay
        have hrSub : ∀ z ∈ R, z ∈ U.erase x := by
          intro z hz
          have hne : z ≠ x := fun e => hxR (e ▸ hz)
          exact (List.mem_erase_of_ne hne).2 ((hU _).2 ((hR _).1 hz).1)
        have hly : y ∈ U.erase x := (List.mem_erase_of_ne (Ne.symm hxy)).2 hy
        have hl := length_lt_omits hR_nd hrSub hly hyR
        rw [List.length_erase_of_mem hx] at hl
        have hmin := (G.indDomNumber_spec hc hn).2 W.length ⟨W,hnd,hind,hdomW,rfl⟩
        change G.indDomNumber hc hn ≤ R.length + 1 at hmin
        omega
    refine ⟨?_,?_⟩
    · intro v hv
      obtain ⟨s,he⟩ := G.has_neighbor hc hn v
      have hs : G.Support s := by
        by_cases h : G.Support s
        · exact h
        · exact False.elim (hInd v ((hU _).2 hv) s ((hU _).2 h) he)
      obtain ⟨w,hw,how⟩ := hs
      have ep := uniqueU s ⟨w,hw,how⟩ v ((hU _).2 hv) w
        ((hU _).2 (G.leaf_not_support hc hn hw)) (G.symm he) how
      exact ep ▸ hw
    · intro s hs
      obtain ⟨w,hw,he⟩ := hs
      refine ⟨w,hw,he,?_⟩
      intro z hz hzadj
      exact uniqueU s ⟨w,hw,he⟩ z ((hU _).2 (G.leaf_not_support hc hn hz))
        w ((hU _).2 (G.leaf_not_support hc hn hw)) hzadj he
  · intro h
    have hsub : ∀ v ∈ U, v ∈ (G.select G.Support).map G.representative := by
      intro v hv
      obtain ⟨s,he,hs⟩ := h.1 v ((hU _).1 hv)
      have hsup : G.Support s := ⟨v,⟨s,he,hs⟩,G.symm he⟩
      obtain ⟨w,_,_,hu⟩ := h.2 s hsup
      have hrep := G.representative_spec hsup
      have e1 := hu _ hrep.1 hrep.2
      have e2 := hu v ⟨s,he,hs⟩ (G.symm he)
      exact List.mem_map.mpr ⟨s,(G.mem_select _ _).2 hsup,e1.trans e2.symm⟩
    have hu := length_le_subset hU_nd hsub
    rw [List.length_map] at hu
    change U.length ≤ G.SupportsCount at hu
    obtain ⟨D,_,_,hd,he⟩ := (G.indDomNumber_spec hc hn).1
    have hlo := G.lower_bound_supports hc hn D hd
    obtain ⟨J,hnd,hi,hdom,hsize⟩ := G.nonparity_bound hc hn
    have hu2 := (G.indDomNumber_spec hc hn).2 J.length ⟨J,hnd,hi,hdom,rfl⟩
    omega

theorem equality_nonbipartite (hc : G.Connected) (hn : 2 < G.vertices.length)
    (hb : ¬ G.Bipartite) :
    (G.indDomNumber hc hn : Int) =
      (G.vertices.length : Int) - (G.SupportsCount : Int) + G.correction (G.distance hc)
    ↔ G.Corona := by
  classical
  simp only [correction,if_neg hb,Int.add_zero]
  rw [← G.independent_domination_eq_complement_supports_iff_corona hc hn]
  omega

#print axioms equality_nonbipartite

end Graph
end WOWII432b

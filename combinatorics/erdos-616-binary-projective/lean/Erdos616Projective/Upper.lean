import Std

/-!
General binary projective transversal upper bound (after Yi Yu).
No cardinality or dimension theorems from a library are assumed. A finite
binary subspace of dimension m is represented as a duplicate-free list of
2^m vectors, containing zero and closed under the operation of an elementary
abelian 2-group. Binary projective points are its nonzero vectors.

Admissibility is stated using covers by lists, possibly with repetitions.
A finite union has size at most L exactly when a list of length at most L
covers it. The family may even have an arbitrary index type.
-/
namespace Erdos616Projective.Upper

structure Binary (V : Type) where
  zero : V
  op : V → V → V
  comm : ∀ x y, op x y = op y x
  assoc : ∀ x y z, op (op x y) z = op x (op y z)
  op_self : ∀ x, op x x = zero
  op_zero : ∀ x, op x zero = x

variable {V I : Type} (B : Binary V)

structure Flat (U : List V) : Prop where
  nodup : U.Nodup
  zero : B.zero ∈ U
  closed : ∀ {x y}, x ∈ U → y ∈ U → B.op x y ∈ U

theorem cancel (x y : V) : B.op x (B.op x y) = y := by
  rw [← B.assoc, B.op_self, B.comm, B.op_zero]

theorem cancelRight {x y z : V} (h : B.op x z = B.op y z) : x = y := by
  rw [B.comm x z, B.comm y z] at h
  simpa only [cancel] using congrArg (B.op z) h

theorem exchange (x y z : V) : B.op x (B.op y z) = B.op y (B.op x z) := by
  rw [← B.assoc, B.comm x y, B.assoc]

theorem add_both (x y z : V) : B.op (B.op x z) (B.op y z) = B.op x y := by
  rw [B.assoc, B.comm y z, cancel]

theorem shift_nodup {U : List V} (h : U.Nodup) (z : V) :
    (U.map (fun x => B.op x z)).Nodup :=
  List.Pairwise.map _ (fun _ _ ne e => ne (cancelRight B e)) h

theorem extend {U : List V} (h : Flat B U) (z : V) (hz : z ∉ U) :
    Flat B (U ++ U.map (fun x => B.op x z)) := by
  refine ⟨List.nodup_append.mpr ⟨h.nodup, shift_nodup B h.nodup z, ?_⟩,
    List.mem_append.mpr (Or.inl h.zero), ?_⟩
  · intro x hx y hy e
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
    apply hz
    rw [← cancel B w z, ← e]
    exact h.closed hw hx
  · intro x y hx hy
    rcases List.mem_append.mp hx with hx | hx <;>
      rcases List.mem_append.mp hy with hy | hy
    · exact List.mem_append.mpr (Or.inl (h.closed hx hy))
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
        ⟨B.op x w, h.closed hx hw, B.assoc x w z⟩))
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      rw [B.comm]
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
        ⟨B.op y w, h.closed hy hw, B.assoc y w z⟩))
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
      rw [add_both]
      exact List.mem_append.mpr (Or.inl (h.closed hw hu))

theorem small_flat {U : List V} (h : Flat B U) (j : Nat) (hj : 2^j ≤ U.length) :
    ∃ W : List V, Flat B W ∧ W ⊆ U ∧ W.length = 2^j := by
  induction j with
  | zero =>
    refine ⟨[B.zero], ⟨by simp, by simp, ?_⟩, ?_, by simp⟩
    · intro x y hx hy
      simp at hx hy
      simp [hx, hy, B.op_self]
    · intro x hx
      simpa [List.mem_singleton.mp hx] using h.zero
  | succ j ih =>
    have hlt := Nat.pow_lt_pow_right (a := 2) (by decide) (Nat.lt_succ_self j)
    obtain ⟨W, hw, sub, sz⟩ := ih (Nat.le_trans (Nat.le_of_lt hlt) hj)
    have witness : ∃ z, z ∈ U ∧ z ∉ W := by
      apply Classical.byContradiction
      intro hn
      have rev : U ⊆ W := by
        intro x hx
        exact Classical.byContradiction (fun hs => hn ⟨x, hx, hs⟩)
      have := h.nodup.length_le_of_subset rev
      omega
    obtain ⟨z,hz,hout⟩ := witness
    refine ⟨_, extend B hw z hout, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hu | hu
      · exact sub hu
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hu
        exact h.closed (sub hy) hz
    · simp only [List.length_append, List.length_map, sz, Nat.pow_succ, Nat.mul_two]


variable [DecidableEq V]

def pts (U : List V) : List V := U.erase B.zero

theorem mem_pts {U : List V} (h : Flat B U) {x : V} :
    x ∈ pts B U ↔ x ∈ U ∧ x ≠ B.zero := by
  constructor
  · intro hx
    refine ⟨List.mem_of_mem_erase hx, ?_⟩
    rintro rfl
    exact h.nodup.not_mem_erase hx
  · rintro ⟨hx, ne⟩
    exact (List.mem_erase_of_ne ne).mpr hx

theorem length_pts {U : List V} (h : Flat B U) :
    (pts B U).length = U.length - 1 := List.length_erase_of_mem h.zero

def Admissible (F : I → List V) (r : Nat) : Prop :=
  ∀ (P : I → Prop) (z : List V), (∃ i, P i) → z.length ≤ 3*r-3 →
    (∀ i, P i → pts B (F i) ⊆ z) → ∃ x, ∀ i, P i → x ∈ pts B (F i)

def Covers (F : I → List V) (z : List V) : Prop :=
  ∀ i, ∃ x, x ∈ z ∧ x ∈ pts B (F i)

variable {F : I → List V} {r : Nat}

theorem pair_common (ad : Admissible B F r) (hr : 3 ≤ r)
    (sz : ∀ i, (pts B (F i)).length = r) (i j : I) :
    ∃ x, x ∈ pts B (F i) ∧ x ∈ pts B (F j) := by
  have hc := ad (fun k => k = i ∨ k = j) (pts B (F i) ++ pts B (F j))
    ⟨i, Or.inl rfl⟩ (by rw [List.length_append, sz, sz]; omega)
  have hsub : ∀ k, (k = i ∨ k = j) → pts B (F k) ⊆ pts B (F i) ++ pts B (F j) := by
    rintro k (rfl|rfl) x hx
    · exact List.mem_append.mpr (.inl hx)
    · exact List.mem_append.mpr (.inr hx)
  obtain ⟨x,hx⟩ := hc hsub
  exact ⟨x, hx i (.inl rfl), hx j (.inr rfl)⟩

theorem triple_common (ad : Admissible B F r) (hr : 3 ≤ r)
    (sz : ∀ i, (pts B (F i)).length = r) (i j k : I) :
    ∃ x, x ∈ pts B (F i) ∧ x ∈ pts B (F j) ∧ x ∈ pts B (F k) := by
  obtain ⟨p, pi, pj⟩ := pair_common B ad hr sz i j
  obtain ⟨q, qj, qk⟩ := pair_common B ad hr sz j k
  obtain ⟨s, sk, si⟩ := pair_common B ad hr sz k i
  by_cases pq : p = q
  · exact ⟨p, pi, pj, pq.symm ▸ qk⟩
  by_cases qs : q = s
  · exact ⟨q, qs.symm ▸ si, qj, qk⟩
  by_cases sp : s = p
  · exact ⟨s, si, sp.symm ▸ pj, sk⟩
  let z := (pts B (F i)).erase p ++ (pts B (F j)).erase q ++ (pts B (F k)).erase s
  have len : z.length ≤ 3*r-3 := by
    simp only [z, List.length_append, List.length_erase_of_mem pi,
      List.length_erase_of_mem qj, List.length_erase_of_mem sk, sz]
    omega
  have sub : ∀ a, (a = i ∨ a = j ∨ a = k) → pts B (F a) ⊆ z := by
    intro a ha x hx
    simp only [z, List.mem_append]
    rcases ha with rfl|rfl|rfl
    · by_cases h : x = p
      · subst x
        exact .inl (.inr ((List.mem_erase_of_ne pq).mpr pj))
      · exact .inl (.inl ((List.mem_erase_of_ne h).mpr hx))
    · by_cases h : x = q
      · subst x
        exact .inr ((List.mem_erase_of_ne qs).mpr qk)
      · exact .inl (.inr ((List.mem_erase_of_ne h).mpr hx))
    · by_cases h : x = s
      · subst x
        exact .inl (.inl ((List.mem_erase_of_ne sp).mpr si))
      · exact .inr ((List.mem_erase_of_ne h).mpr hx)
  obtain ⟨x,hx⟩ := ad (fun a => a = i ∨ a = j ∨ a = k) z ⟨i, .inl rfl⟩ len sub
  exact ⟨x, hx i (.inl rfl), hx j (.inr (.inl rfl)), hx k (.inr (.inr rfl))⟩

omit [DecidableEq V] in
/-- The elementary dimension inequality, proved by the injection
    of pairwise sums into the ambient flat. -/
theorem direct_size {U W H : List V} (hu : Flat B U) (hw : Flat B W)
    (hh : Flat B H) (sw : W ⊆ U) (sh : H ⊆ U)
    (triv : ∀ x, x ∈ W → x ∈ H → x = B.zero) :
    H.length * W.length ≤ U.length := by
  let f := fun u => W.map (fun w => B.op w u)
  have mul : ∀ L : List V, (L.flatMap f).length = L.length * W.length := by
    intro L
    induction L with
    | nil => simp
    | cons u l ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.succ_mul]
      simp [f, Nat.add_comm]
  have nd : (H.flatMap f).Nodup := by
    refine List.pairwise_flatMap.mpr ⟨fun u _ => shift_nodup B hw.nodup u, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ hh.nodup
    intro u v hu' hv' ne x hx y hy e
    obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hx
    obtain ⟨z, hz', rfl⟩ := List.mem_map.mp hy
    have eq : B.op w z = B.op v u := by
      calc
        _ = B.op (B.op w u) (B.op z u) := (add_both B w z u).symm
        _ = B.op (B.op v z) (B.op u z) := by rw [e, B.comm z v, B.comm z u]
        _ = _ := add_both B v u z
    have zero := triv (B.op w z) (hw.closed hw' hz') (by rw [eq]; exact hh.closed hv' hu')
    rw [eq] at zero
    exact ne (cancelRight B ((B.op_self u).trans zero.symm))
  rw [← mul]
  apply nd.length_le_of_subset
  intro x hx
  obtain ⟨u,hu',hy⟩ := List.mem_flatMap.mp hx
  obtain ⟨w,hw',rfl⟩ := List.mem_map.mp hy
  exact hu.closed (sw hw') (sh hu')

def meet (U T : List V) : List V :=
  U.filter (fun x => decide (x ∈ T))

theorem mem_meet {U T : List V} {x : V} : x ∈ meet U T ↔ x ∈ U ∧ x ∈ T := by
  simp [meet]

theorem flat_meet {U T : List V} (hu : Flat B U) (ht : Flat B T) :
    Flat B (meet U T) := by
  refine ⟨List.Pairwise.filter _ hu.nodup, mem_meet.mpr ⟨hu.zero, ht.zero⟩, ?_⟩
  intro x y hx hy
  obtain ⟨xu,xt⟩ := mem_meet.mp hx
  obtain ⟨yu,yt⟩ := mem_meet.mp hy
  exact mem_meet.mpr ⟨hu.closed xu yu, ht.closed xt yt⟩

/-- Either a prescribed subflat suffices, or a *pair intersection* suffices
    and its size times that of the prescribed subflat is at most 2^m. -/
theorem transversal_dichotomy (hf : ∀ i, Flat B (F i)) (ad : Admissible B F r)
    (hr : 3 ≤ r) (sz : ∀ i, (pts B (F i)).length = r)
    (i : I) {W : List V} (hw : Flat B W) (sw : W ⊆ F i) :
    Covers B F (pts B W) ∨
      ∃ j, Covers B F (pts B (meet (F i) (F j))) ∧
        (meet (F i) (F j)).length * W.length ≤ (F i).length := by
  by_cases h : Covers B F (pts B W)
  · exact .inl h
  have hj : ∃ j, ¬ ∃ x, x ∈ pts B W ∧ x ∈ pts B (F j) := by
    apply Classical.byContradiction
    intro hn
    exact h (fun j => Classical.byContradiction (fun nx => hn ⟨j,nx⟩))
  obtain ⟨j,nj⟩ := hj
  have hh := flat_meet B (hf i) (hf j)
  refine .inr ⟨j, ?_, direct_size B (hf i) hw hh sw (fun _ hx => (mem_meet.mp hx).1) ?_⟩
  · intro k
    obtain ⟨x, xi, xj, xk⟩ := triple_common B ad hr sz i j k
    obtain ⟨xi',xn⟩ := (mem_pts B (hf i)).mp xi
    exact ⟨x, (mem_pts B hh).mpr ⟨mem_meet.mpr
      ⟨xi', ((mem_pts B (hf j)).mp xj).1⟩, xn⟩, xk⟩
  · intro x xw xh
    apply Classical.byContradiction
    intro ne
    exact nj ⟨x, (mem_pts B hw).mpr ⟨xw,ne⟩,
      (mem_pts B (hf j)).mpr ⟨(mem_meet.mp xh).2,ne⟩⟩

/-- For every m ≥ 2, an admissible family of binary m-spaces has a
    transversal of size at most 2^ceil(m/2) − 1. -/
theorem binary_upper (m : Nat) (hm : 2 ≤ m) (hf : ∀ i, Flat B (F i))
    (sz : ∀ i, (F i).length = 2^m) (ad : Admissible B F (2^m-1)) :
    ∃ z : List V, z.Nodup ∧ Covers B F z ∧ z.length ≤ 2^((m+1)/2)-1 := by
  by_cases h : ∃ i : I, True
  · obtain ⟨i,_⟩ := h
    let d := (m+1)/2
    have hmin : 3 ≤ 2^m-1 := by
      have hpow := Nat.pow_le_pow_right (n := 2) (by decide) hm
      omega
    have ps : ∀ i, (pts B (F i)).length = 2^m-1 := by
      intro j
      rw [length_pts B (hf j), sz]
    obtain ⟨W,hw,sw,lw⟩ := small_flat B (hf i) d
      (by rw [sz]; exact Nat.pow_le_pow_right (by decide) (by omega))
    rcases transversal_dichotomy B hf ad hmin ps i hw sw with hc|⟨j,hc,prod⟩
    · exact ⟨pts B W, hw.nodup.erase _, hc, by rw [length_pts B hw, lw]; exact Nat.le_refl _⟩
    · have hh := flat_meet B (hf i) (hf j)
      rw [lw,sz i] at prod
      have hpow : 2^m ≤ 2^d * 2^d := by
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have bound := Nat.le_of_mul_le_mul_right (Nat.le_trans prod hpow)
        (Nat.pow_pos (by decide))
      refine ⟨pts B _, hh.nodup.erase _, hc, ?_⟩
      rw [length_pts B hh]
      exact Nat.sub_le_sub_right bound 1
  · exact ⟨[], by simp, fun i => False.elim (h ⟨i, trivial⟩), Nat.zero_le _⟩

theorem upper7 (hf : ∀ i, Flat B (F i)) (sz : ∀ i, (F i).length = 128)
    (ad : Admissible B F 127) :
    ∃ z : List V, z.Nodup ∧ Covers B F z ∧ z.length ≤ 15 :=
  binary_upper B 7 (by decide) hf sz ad

theorem upper9 (hf : ∀ i, Flat B (F i)) (sz : ∀ i, (F i).length = 512)
    (ad : Admissible B F 511) :
    ∃ z : List V, z.Nodup ∧ Covers B F z ∧ z.length ≤ 31 :=
  binary_upper B 9 (by decide) hf sz ad

end Erdos616Projective.Upper

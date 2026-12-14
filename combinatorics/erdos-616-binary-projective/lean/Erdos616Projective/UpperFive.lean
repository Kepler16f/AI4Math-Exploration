import Erdos616Projective.UnionFive

/-! Binary five-space upper bound. In an assumed counterexample, find
    three members whose mutual pair intersections have size eight each,
    while the triple intersection has size two. A fourth member missing
    the common point then yields a forbidden small union. All sizes in
    the intermediate lemmas count vector zero. -/

namespace Erdos616Projective.Upper

variable {V I : Type} (B : Binary V)

/-- In a binary flat the size cannot fall strictly between consecutive powers of 2. -/
theorem size_jump {U : List V} (h : Flat B U) (d : Nat)
    (hlt : 2^d < U.length) : 2^d * 2 ≤ U.length := by
  obtain ⟨W,hw,sub,sz⟩ := small_flat B h d (Nat.le_of_lt hlt)
  have outside : ∃ x, x ∈ U ∧ x ∉ W := by
    apply Classical.byContradiction
    intro hn
    have rev : U ⊆ W := by
      intro x hx
      exact Classical.byContradiction (fun nx => hn ⟨x,hx,nx⟩)
    have := h.nodup.length_le_of_subset rev
    omega
  obtain ⟨x,hx,nx⟩ := outside
  have he := extend B hw x nx
  have es : W ++ W.map (fun w => B.op w x) ⊆ U := by
    intro a ha
    rcases List.mem_append.mp ha with h'|h'
    · exact sub h'
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h'
      exact h.closed (sub hy) hx
  simpa only [List.length_append, List.length_map, sz, Nat.mul_two] using
    he.nodup.length_le_of_subset es

/-- Direct sum as a duplicate-free list, including its exact cardinality. -/
theorem sum_flat {U W : List V} (hu : Flat B U) (hw : Flat B W)
    (triv : ∀ x, x ∈ W → x ∈ U → x = B.zero) :
    ∃ S : List V, Flat B S ∧ S.length = U.length * W.length ∧
      ∀ x, x ∈ S ↔ ∃ u ∈ U, ∃ w ∈ W, B.op w u = x := by
  let f := fun u => W.map (fun w => B.op w u)
  let S := U.flatMap f
  have sm : ∀ x, x ∈ S ↔ ∃ u ∈ U, ∃ w ∈ W, B.op w u = x := by
    intro x
    simp [S,f]
  have mul : ∀ L : List V, (L.flatMap f).length = L.length * W.length := by
    intro L
    induction L with
    | nil => simp
    | cons u l ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.succ_mul]
      simp [f, Nat.add_comm]
  refine ⟨S, ⟨?_, (sm _).mpr ⟨_,hu.zero,_,hw.zero,B.op_self _⟩, ?_⟩, mul U, sm⟩
  · refine List.pairwise_flatMap.mpr ⟨fun u _ => shift_nodup B hw.nodup u, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ hu.nodup
    intro u v hu' hv' ne x hx y hy e
    obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hx
    obtain ⟨z, hz', rfl⟩ := List.mem_map.mp hy
    have eq : B.op w z = B.op v u := by
      calc
        _ = B.op (B.op w u) (B.op z u) := (add_both B w z u).symm
        _ = B.op (B.op v z) (B.op u z) := by rw [e, B.comm z v, B.comm z u]
        _ = _ := add_both B v u z
    have zero := triv (B.op w z) (hw.closed hw' hz') (by rw [eq]; exact hu.closed hv' hu')
    rw [eq] at zero
    exact ne (cancelRight B ((B.op_self u).trans zero.symm))
  · intro x y hx hy
    obtain ⟨u,hu',w,hw',rfl⟩ := (sm _).mp hx
    obtain ⟨v,hv',z,hz',rfl⟩ := (sm _).mp hy
    apply (sm _).mpr
    refine ⟨_, hu.closed hu' hv', _, hw.closed hw' hz', ?_⟩
    rw [B.assoc, exchange B z u v, ← B.assoc]

variable [DecidableEq V]

theorem triple_product {A C E D : List V}
    (ha : Flat B A) (hc : Flat B C) (he : Flat B E) (hd : Flat B D)
    (hzero : ∀ x, x ∈ A → x ∈ C → x ∈ E → x ∈ D → x = B.zero) :
    (meet D (meet A C)).length * (meet D (meet A E)).length *
      (meet D (meet C E)).length ≤ D.length := by
  have hp := flat_meet B hd (flat_meet B ha hc)
  have hq := flat_meet B hd (flat_meet B ha he)
  have hr := flat_meet B hd (flat_meet B hc he)
  have pq : ∀ x, x ∈ meet D (meet A E) → x ∈ meet D (meet A C) → x = B.zero := by
    intro x hx hy
    simp only [mem_meet] at hx hy
    exact hzero _ hx.2.1 hy.2.2 hx.2.2 hx.1
  obtain ⟨S, hs, ls, sm⟩ := sum_flat B hp hq pq
  have sub : ∀ x, x ∈ S → x ∈ D ∧ x ∈ A := by
    intro x hx
    obtain ⟨p,ph,q,qh,rfl⟩ := (sm _).mp hx
    simp only [mem_meet] at ph qh
    exact ⟨hd.closed qh.1 ph.1, ha.closed qh.2.1 ph.2.1⟩
  rw [← ls]
  refine direct_size B hd hr hs (fun _ hx => (mem_meet.mp hx).1)
    (fun x hx => (sub x hx).1) ?_
  intro x hx hxs
  simp only [mem_meet] at hx
  exact hzero x (sub x hxs).2 hx.2.1 hx.2.2 hx.1

theorem half_bound {Y D : List V} (hy : Flat B Y) (hd : Flat B D) (sz : Y.length ≤ 8)
    {x : V} (hx : x ∈ Y) (nx : x ∉ D) : (meet D Y).length ≤ 4 := by
  have hf := flat_meet B hd hy
  have he := extend B hf x (fun h => nx (mem_meet.mp h).1)
  have sub : meet D Y ++ (meet D Y).map (fun w => B.op w x) ⊆ Y := by
    intro a ha
    rcases List.mem_append.mp ha with h' | h'
    · exact (mem_meet.mp h').2
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h'
      exact hy.closed (mem_meet.mp hw).2 hx
  have := he.nodup.length_le_of_subset sub
  rw [List.length_append, List.length_map] at this
  omega

omit [DecidableEq V] in
theorem small4 {Y : List V} (hy : Flat B Y) (h : Y.length ≤ 4) :
    Y.length ≤ 2 ∨ Y.length = 4 := by
  by_cases s : Y.length ≤ 2
  · exact .inl s
  · have l := size_jump B hy 1 (by omega)
    exact .inr (by omega)

theorem triple_sum {A C E D : List V}
    (ha : Flat B A) (hc : Flat B C) (he : Flat B E) (hd : Flat B D) (sz : D.length = 32)
    (pac : (meet A C).length ≤ 8) (pae : (meet A E).length ≤ 8) (pce : (meet C E).length ≤ 8)
    {x : V} (xa : x ∈ A) (xc : x ∈ C) (xe : x ∈ E) (nd : x ∉ D)
    (hzero : ∀ y, y ∈ A → y ∈ C → y ∈ E → y ∈ D → y = B.zero) :
    (meet D (meet A C)).length + (meet D (meet A E)).length +
      (meet D (meet C E)).length ≤ 10 := by
  have hp := half_bound B (flat_meet B ha hc) hd pac (mem_meet.mpr ⟨xa, xc⟩) nd
  have hq := half_bound B (flat_meet B ha he) hd pae (mem_meet.mpr ⟨xa, xe⟩) nd
  have hr := half_bound B (flat_meet B hc he) hd pce (mem_meet.mpr ⟨xc, xe⟩) nd
  have prod := triple_product B ha hc he hd hzero
  rcases small4 B (flat_meet B hd (flat_meet B ha hc)) hp with lh|p
  · omega
  rcases small4 B (flat_meet B hd (flat_meet B ha he)) hq with lh|q
  · omega
  rcases small4 B (flat_meet B hd (flat_meet B hc he)) hr with lh|r
  · omega
  rw [p,q,r,sz] at prod
  omega

variable {F : I → List V}

/-- A hypothetical failure of the target transversal bound. -/
def Bad5 (F : I → List V) : Prop :=
  ¬ ∃ z : List V, z.Nodup ∧ Covers B F z ∧ z.length ≤ 3

theorem miss (bad : Bad5 B F) {U : List V} (hu : Flat B U) (sz : U.length ≤ 4) :
    ∃ j, ∀ x, x ∈ U → x ∈ F j → x = B.zero := by
  apply Classical.byContradiction
  intro hn
  apply bad
  refine ⟨pts B U, hu.nodup.erase _, ?_, by rw [length_pts B hu]; omega⟩
  intro j
  apply Classical.byContradiction
  intro h
  apply hn
  refine ⟨j, ?_⟩
  intro x hx hxf
  apply Classical.byContradiction
  intro ne
  exact h ⟨x, (mem_pts B hu).mpr ⟨hx,ne⟩, (List.mem_erase_of_ne ne).mpr hxf⟩

theorem five_pair_lower (hf : ∀ i, Flat B (F i)) (sz : ∀ i, (F i).length = 32)
    (ad : Admissible B F 31) (bad : Bad5 B F) (i j : I) :
    8 ≤ (meet (F i) (F j)).length := by
  have hh := flat_meet B (hf i) (hf j)
  apply size_jump B hh 2
  apply Nat.lt_of_not_ge
  intro h
  obtain ⟨k,hk⟩ := miss B bad hh h
  have ps : ∀ i, (pts B (F i)).length = 31 := by
    intro a
    rw [length_pts B (hf a), sz]
  obtain ⟨x,xi,xj,xk⟩ := triple_common B ad (by decide) ps i j k
  obtain ⟨xi',ne⟩ := (mem_pts B (hf i)).mp xi
  exact ne (hk x (mem_meet.mpr ⟨xi', List.mem_of_mem_erase xj⟩) (List.mem_of_mem_erase xk))

theorem five_pair_upper {U Y Z : List V} (hu : Flat B U) (hy : Flat B Y)
    (hz : Flat B Z) (su : U.length = 4) (sy : Y.length = 32) (sub : U ⊆ Y)
    (triv : ∀ x, x ∈ U → x ∈ Z → x = B.zero) : (meet Y Z).length ≤ 8 := by
  have le := direct_size B hy hu (flat_meet B hy hz) sub (fun _ h => (mem_meet.mp h).1)
    (fun x hx hx' => triv x hx (mem_meet.mp hx').2)
  rw [su,sy] at le
  omega

/-- The exceptional sharp upper bound T₂(5) ≤ 3, with no restriction on
    ambient dimension or on the cardinality of the indexing type. -/
theorem upper5 (hf : ∀ i, Flat B (F i)) (sz : ∀ i, (F i).length = 32)
    (ad : Admissible B F 31) :
    ∃ z : List V, z.Nodup ∧ Covers B F z ∧ z.length ≤ 3 := by
  apply Classical.byContradiction
  intro bad
  have hs : ∃ a : I, True := by
    apply Classical.byContradiction
    intro hn
    exact bad ⟨[], by simp, fun i => False.elim (hn ⟨i,trivial⟩), by simp⟩
  obtain ⟨a,_⟩ := hs
  have pair := five_pair_lower B hf sz ad bad
  obtain ⟨W, hw, sw, lw⟩ := small_flat B (hf a) 2 (by rw [sz]; decide)
  obtain ⟨b,mb⟩ := miss B bad hw (by rw [lw]; decide)
  have pab := five_pair_upper B hw (hf a) (hf b) lw (sz a) sw mb
  have hab := flat_meet B (hf a) (hf b)
  obtain ⟨U, hu, su, lu⟩ := small_flat B hab 2 (Nat.le_trans (by decide) (pair a b))
  obtain ⟨c, mc⟩ := miss B bad hu (by rw [lu]; decide)
  have pac := five_pair_upper B hu (hf a) (hf c) lu (sz a)
    (fun _ h => (mem_meet.mp (su h)).1) mc
  have pbc := five_pair_upper B hu (hf b) (hf c) lu (sz b)
    (fun _ h => (mem_meet.mp (su h)).2) mc
  have habc := flat_meet B (hf c) hab
  have abc : (meet (F c) (meet (F a) (F b))).length ≤ 2 := by
    have le := direct_size B hab hu habc su (fun _ h => (mem_meet.mp h).2)
      (fun x hx hx' => mc x hx (mem_meet.mp hx').1)
    rw [lu] at le
    omega
  obtain ⟨d, md⟩ := miss B bad habc (Nat.le_trans abc (by decide))
  have hzero : ∀ y, y ∈ F a → y ∈ F b → y ∈ F c → y ∈ F d → y = B.zero := by
    intro y ya yb yc yd
    exact md y (mem_meet.mpr ⟨yc,mem_meet.mpr ⟨ya,yb⟩⟩) yd
  have ps : ∀ i, (pts B (F i)).length = 31 := by
    intro i
    rw [length_pts B (hf i), sz]
  obtain ⟨x, xa, xb, xc⟩ := triple_common B ad (by decide) ps a b c
  obtain ⟨xa',ne⟩ := (mem_pts B (hf a)).mp xa
  have xb' := List.mem_of_mem_erase xb
  have xc' := List.mem_of_mem_erase xc
  have nd : x ∉ F d := fun xd => ne (hzero x xa' xb' xc' xd)
  have tri := triple_sum B (hf a) (hf b) (hf c) (hf d) (sz d)
    pab pac pbc xa' xb' xc' nd hzero
  obtain ⟨y,ya,yb,yc,yd⟩ := common4 B hf sz ad pair a b c d abc tri
  obtain ⟨ya',yn⟩ := (mem_pts B (hf a)).mp ya
  exact yn (hzero y ya' (List.mem_of_mem_erase yb) (List.mem_of_mem_erase yc)
    (List.mem_of_mem_erase yd))

#print axioms upper5

end Erdos616Projective.Upper

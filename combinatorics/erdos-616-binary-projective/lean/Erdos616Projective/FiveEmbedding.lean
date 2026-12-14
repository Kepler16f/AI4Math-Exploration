import Erdos616Projective.FiveWitness

/-!
# Embedding the 15-row incidence certificate in the binary 34-cube

A vector is one 4-bit word and fifteen 2-bit words. Addition is componentwise
bitwise XOR; a binary space is specified by containing zero and being closed
under this addition. A 32-element space has binary dimension five. The
compressed row labels from `FiveWitness` are mapped injectively to the ambient
cube, with exactly the nonzero elements of each space as the row images.
-/

namespace Erdos616Projective.FiveEmbedding
open Erdos616Projective.FiveWitness

abbrev Ambient := Fin 16 × (Row → Fin 4)

def origin : Ambient := (0, fun _ => 0)

def plus (x y : Ambient) : Ambient := (x.1 ^^^ y.1, fun i => x.2 i ^^^ y.2 i)

def orth (a : Row) (x : Fin 16) : Bool := Fin.cases true (core a) x

def space (a : Row) (v : Ambient) : Prop :=
  orth a v.1 = true ∧ ∀ b : Row, b ≠ a → v.2 b = 0

def pointOn (a : Row) (v : Ambient) : Prop := v ≠ origin ∧ space a v

theorem origin_mem (a : Row) : space a origin := ⟨rfl, fun _ _ => rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem orth_closed :
    ∀ (a : Row) (x y : Fin 16), orth a x = true → orth a y = true →
      orth a (x ^^^ y) = true := by decide

theorem plus_mem (a : Row) (x y : Ambient) (hx : space a x) (hy : space a y) :
    space a (plus x y) := by
  refine ⟨orth_closed a x.1 y.1 hx.1 hy.1, ?_⟩
  intro b hb
  change x.2 b ^^^ y.2 b = 0
  rw [hx.2 b hb, hy.2 b hb]
  rfl

/-- The eight possible base vectors, including zero, times the three
nonzero private 2-bit words of row a. -/
def packet (a : Row) : List (Fin 16 × Fin 4) :=
  ((List.finRange 16).filter (orth a)).flatMap fun x =>
    [(x,1),(x,2),(x,3)]

private theorem packet_length : ∀ a : Row, (packet a).length = 24 := by decide

private theorem packet_mem (a : Row) (x : Fin 16) (t : Fin 4) :
    (x,t) ∈ packet a ↔ orth a x = true ∧ t ≠ 0 := by
  have ht : ∀ z : Fin 4, z = 1 ∨ z = 2 ∨ z = 3 ↔ z ≠ 0 := by decide
  simp [packet, List.mem_finRange, ← ht t, ← and_or_left]
  constructor
  · rintro ⟨_, h, rfl, ht⟩
    exact ⟨h,ht⟩
  · rintro ⟨h,k⟩
    exact ⟨x,h,rfl,k⟩

private theorem packet_nodup (a : Row) : (packet a).Nodup := by
  rw [packet, List.Nodup, List.pairwise_flatMap]
  constructor
  · intro x _
    change ([(x,1),(x,2),(x,3)] : List (Fin 16 × Fin 4)).Nodup
    simp
  · apply ((List.nodup_finRange 16).filter (orth a)).imp
    intro x y h p hp q hq he
    have h₁ : p.1 = x := by
      simp at hp
      rcases hp with rfl | rfl | rfl <;> rfl
    have h₂ : q.1 = y := by
      simp at hq
      rcases hq with rfl | rfl | rfl <;> rfl
    exact h (h₁.symm.trans ((congrArg Prod.fst he).trans h₂))

def unpack (a : Row) (j : Fin 24) : Fin 16 × Fin 4 :=
  (packet a).get ⟨j.val, by rw [packet_length]; exact j.isLt⟩

theorem unpack_ok (a : Row) (j : Fin 24) :
    orth a (unpack a j).1 = true ∧ (unpack a j).2 ≠ 0 := by
  rw [← packet_mem]
  exact List.get_mem _ _

theorem unpack_inj (a : Row) : Function.Injective (unpack a) := by
  intro j k h
  unfold unpack at h
  rw [List.get_eq_getElem, List.get_eq_getElem] at h
  exact Fin.ext ((packet_nodup a).getElem_inj.mp h)

theorem unpack_surj (a : Row) (x : Fin 16) (t : Fin 4) (hx : orth a x = true) (ht : t ≠ 0) :
    ∃ j : Fin 24, unpack a j = (x,t) := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((packet_mem a x t).mpr ⟨hx,ht⟩)
  exact ⟨⟨i.val, by rw [← packet_length a]; exact i.isLt⟩, hi⟩

/-- The injective map of occupied projective vertices into the full binary cube. -/
def encode : Vertex → Ambient
  | .inl x => (x.succ, fun _ => 0)
  | .inr (a,j) => ((unpack a j).1, fun b => if b = a then (unpack a j).2 else 0)

private theorem private_ne (a : Row) (j : Fin 24) : (encode (.inr (a,j))).2 a ≠ 0 := by
  simpa [encode] using (unpack_ok a j).2

theorem encode_inj : Function.Injective encode := by
  intro v w h
  cases v with
  | inl x =>
    cases w with
    | inl y => exact congrArg Sum.inl (Fin.succ_inj.mp (congrArg Prod.fst h))
    | inr p =>
      obtain ⟨a,j⟩ := p
      exact False.elim (private_ne a j (congrArg (fun z : Ambient => z.2 a) h.symm))
  | inr p =>
    obtain ⟨a,j⟩ := p
    cases w with
    | inl y => exact False.elim (private_ne a j (congrArg (fun z : Ambient => z.2 a) h))
    | inr q =>
      obtain ⟨b,k⟩ := q
      have ha : a = b := by
        apply Classical.byContradiction
        intro hne
        apply private_ne a j
        rw [h]
        simp [encode, hne]
      subst b
      have h₁ : (unpack a j).1 = (unpack a k).1 := by simpa only [encode] using congrArg Prod.fst h
      have h₂ : (unpack a j).2 = (unpack a k).2 := by
        simpa [encode] using congrArg (fun z : Ambient => z.2 a) h
      rw [unpack_inj a (Prod.ext h₁ h₂)]

theorem encode_ne (v : Vertex) : encode v ≠ origin := by
  intro h
  cases v with
  | inl x => exact Fin.succ_ne_zero x (congrArg Prod.fst h)
  | inr p =>
    obtain ⟨a,j⟩ := p
    exact private_ne a j (congrArg (fun z : Ambient => z.2 a) h)

theorem row_embedding (a : Row) (v : Vertex) :
    pointOn a (encode v) ↔ member a v = true := by
  rw [pointOn, and_iff_right (encode_ne v)]
  cases v with
  | inl x => simp [space, encode, orth, member]
  | inr p =>
    obtain ⟨b,k⟩ := p
    constructor
    · intro h
      have hb : b = a := by
        apply Classical.byContradiction
        intro hne
        exact private_ne b k (h.2 b hne)
      simp [member, hb]
    · intro h
      have : a = b := by simpa [member] using h
      subst b
      exact ⟨(unpack_ok a k).1, fun c hc => by simp [encode, hc]⟩

theorem point_surj (a : Row) (v : Ambient) (h : pointOn a v) :
    ∃ z : Vertex, encode z = v := by
  obtain ⟨x,t⟩ := v
  obtain ⟨hne,hx,hs⟩ := h
  change orth a x = true at hx
  change ∀ b, b ≠ a → t b = 0 at hs
  by_cases ht : t a = 0
  · have he : t = fun _ => 0 := by
      funext b
      by_cases hb : b = a
      · exact hb ▸ ht
      · exact hs b hb
    rw [he] at hne ⊢
    rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨i,rfl⟩
    · exact False.elim (hne rfl)
    · exact ⟨.inl i,rfl⟩
  · obtain ⟨j,hj⟩ := unpack_surj a x (t a) hx ht
    refine ⟨.inr (a,j),?_⟩
    simp only [encode, hj]
    refine Prod.ext rfl ?_
    funext b
    by_cases hb : b = a
    · simp [hb]
    · simp [hb, hs b hb]

private theorem row_nodup (a : Row) : (row a).Nodup := by
  rw [row, List.nodup_append]
  refine ⟨?_, privateRow_nodup a, ?_⟩
  · rw [List.Nodup, List.pairwise_map]
    apply ((List.nodup_finRange 15).filter (core a)).imp
    intro x y h he
    exact h (Sum.inl.inj he)
  · intro x hx y hy
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    simp

def listing (a : Row) : List Ambient := origin :: (row a).map encode

/-- An irredundant list of exactly 32 elements of the ambient 34-cube,
including zero, exhausting the indicated binary subspace. -/
theorem binary_space_size (a : Row) :
    (listing a).length = 2^5 ∧ (listing a).Nodup ∧
    ∀ v : Ambient, v ∈ listing a ↔ space a v := by
  refine ⟨by simp [listing, row_length], ?_, ?_⟩
  · rw [listing, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨x, _, he⟩ := List.mem_map.mp h
      exact encode_ne x he
    · rw [List.Nodup, List.pairwise_map]
      exact (row_nodup a).imp (fun {_ _} h he => h (encode_inj he))
  · intro v
    rw [listing, List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | ⟨x,hx,rfl⟩)
      · exact origin_mem a
      · exact ((row_embedding a x).mpr ((mem_row_iff a x).mp hx)).2
    · intro h
      by_cases he : v = origin
      · exact .inl he
      · obtain ⟨x,rfl⟩ := point_surj a v ⟨he,h⟩
        exact .inr ⟨x,(mem_row_iff a x).mpr ((row_embedding a x).mp ⟨he,h⟩), rfl⟩

theorem distinct_spaces (a b : Row) (hab : a ≠ b) :
    ∃ v : Ambient, pointOn a v ∧ ¬ pointOn b v := by
  refine ⟨encode (.inr (a,0)), ?_⟩
  simp [row_embedding, member, Ne.symm hab]

/-- Off the occupied set any arbitrary dummy point suffices. -/
noncomputable def decode (v : Ambient) : Vertex := by
  classical
  exact if h : ∃ z, encode z = v then Classical.choose h else .inl 0

theorem decode_encode (x : Vertex) : decode (encode x) = x := by
  have hx : ∃ z, encode z = encode x := ⟨x,rfl⟩
  unfold decode
  rw [dite_eq_left hx]
  exact encode_inj (Classical.choose_spec hx)

/-- All nonempty distinct subfamilies with at most 90 projective points
in the union have a common nonzero vector, in the actual ambient cube. -/
theorem projective_admissibility (rows : List Row) (covered : List Ambient)
    (hne : rows ≠ []) (hn : rows.Nodup) (hc : covered.length ≤ 90)
    (hcover : ∀ a ∈ rows, ∀ v : Ambient, pointOn a v → v ∈ covered) :
    ∃ v : Ambient, ∀ a ∈ rows, pointOn a v := by
  have hh : ∀ a ∈ rows, row a ⊆ covered.map decode := by
    intro a ha x hx
    have hv := (row_embedding a x).mpr ((mem_row_iff a x).mp hx)
    exact List.mem_map.mpr ⟨encode x,hcover a ha _ hv, decode_encode x⟩
  obtain ⟨x, hx⟩ := local_admissibility rows (covered.map decode) hne hn
    (by simpa using hc) hh
  exact ⟨encode x, fun a ha => (row_embedding a x).mpr (hx a ha)⟩

theorem projective_lower (vs : List Ambient) (h : vs.length ≤ 2) :
    ∃ a : Row, ∀ v ∈ vs, ¬ pointOn a v := by
  obtain ⟨a,ha⟩ := no_two_hit_all (vs.map decode) (by simpa using h)
  refine ⟨a, ?_⟩
  intro v hv hm
  obtain ⟨x,rfl⟩ := point_surj a v hm
  exact ha ⟨x,List.mem_map.mpr ⟨encode x,hv,decode_encode x⟩,(row_embedding a x).mp hm⟩

theorem projective_upper :
    ∃ vs : List Ambient, vs.length = 3 ∧ ∀ a : Row, ∃ v ∈ vs, pointOn a v := by
  refine ⟨([.inl 0, .inl 1, .inl 2] : List Vertex).map encode,rfl,?_⟩
  intro a
  obtain ⟨x,hx,hv⟩ := three_hit_all a
  exact ⟨encode x,List.mem_map.mpr ⟨x,hx,rfl⟩,(row_embedding a x).mpr hv⟩

#print axioms plus_mem
#print axioms binary_space_size
#print axioms projective_admissibility
#print axioms projective_lower
#print axioms projective_upper

end Erdos616Projective.FiveEmbedding

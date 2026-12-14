import Erdos616Projective.HardCore
import Erdos616Projective.RankDP

/-!
# Hard-core specializations for binary seven- and nine-spaces

The proof takes as input only graph degree and incidence estimates; it
does not assume any probabilistic bounds or the existence of a packing.
A test list consists of all eligible subspaces avoiding a given point set.
Thus hitting every test is exactly what prevents these point sets from
being transversals.
-/

namespace Erdos616Projective.PackingBounds
open HardCore RankDP
variable {V : Type} [DecidableEq V] {N : V → List V} {xs : List V}

private theorem cross {a : Nat} (hi : 4 * (a+1)^a ≤ 11 * a^a) :
    11*(a+1)*((a+1)^(a+1) - a^a) ≤ (11*(a+1)-4)*(a+1)^(a+1) := by
  have h := Nat.mul_le_mul_right (a+1) hi
  rw [Nat.mul_assoc 4, ← Nat.pow_succ, Nat.succ_eq_add_one, Nat.mul_assoc 11,
      Nat.mul_comm (a^a), ← Nat.mul_assoc 11] at h
  rw [Nat.mul_sub, Nat.sub_mul]
  exact Nat.sub_le_sub_left h _

private theorem unpow {a b c d m t n : Nat} (hc : 0 < c)
    (h : c^n * m ≤ d^n * t) (hf : b*d ≤ a*c) :
    b^n * m ≤ a^n * t := by
  have h₁ := Nat.mul_le_mul_left (b^n) h
  have h₂ := Nat.mul_le_mul_right t (Nat.pow_le_pow_left hf n)
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_assoc, Nat.mul_comm (a^n), Nat.mul_assoc] at h₂
  rw [Nat.mul_left_comm (b^n) (c^n)] at h₁
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans h₁ h₂) (Nat.pow_pos hc)

private theorem cut {a b n m t L : Nat} (hb : 0 < b) (hab : a ≤ b) (hl : L ≤ n)
    (h : b^n * m ≤ a^n * t) : b^L * m ≤ a^L * t := by
  have h' := Nat.mul_le_mul_right t (Nat.mul_le_mul_right (a^L)
    (Nat.pow_le_pow_left hab (n-L)))
  rw [← Nat.pow_add, Nat.sub_add_cancel hl] at h'
  have g := Nat.le_trans h h'
  have hpow : b^n = b^(n-L) * b^L := by rw [← Nat.pow_add, Nat.sub_add_cancel hl]
  rw [hpow, Nat.mul_assoc, Nat.mul_assoc] at g
  exact Nat.le_of_mul_le_mul_left g (Nat.pow_pos hb)

private theorem join {a b L : Nat} {ts : List (List V)}
    (h : ∀ t ∈ ts, b^L * mass N a xs t ≤ (b-4)^L * mass N a xs []) :
    bad N a xs [] ts * b^L ≤ mass N a xs [] * (ts.length * (b-4)^L) := by
  induction ts with
  | nil => simp [bad]
  | cons t ts ih =>
    have hd := h t (by simp)
    have tail := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    rw [Nat.mul_comm, Nat.mul_comm ((b-4)^L)] at hd
    have hb : bad N a xs [] (t::ts) = mass N a xs t + bad N a xs [] ts := by
      simp [bad]
    rw [hb, List.length_cons, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_add,
      Nat.add_comm (mass N a xs t * b^L)]
    exact Nat.add_le_add tail hd

/-- Aggregate the failure estimates for a list of tests, each of size ≥ L. -/
theorem union_bound {a : Nat}
    (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) (hi : ∀ x, x ∉ N x)
    (hr : ∀ x ∈ xs, (N x).length = a) (hd : xs.Nodup)
    (inc : 4 * (a+1)^a ≤ 11 * a^a)
    (ts : List (List V)) (L : Nat) (ht : ∀ t ∈ ts, t.Nodup ∧ t ⊆ xs ∧ L ≤ t.length) :
    bad N a xs [] ts * (11*(a+1))^L ≤
      mass N a xs [] * (ts.length * (11*(a+1)-4)^L) := by
  apply join
  intro t h
  obtain ⟨nd, sub, len⟩ := ht t h
  have hh := HardCore.upper hs hi hr hd t nd sub
  exact cut (Nat.mul_pos (by decide) (Nat.succ_pos a)) (Nat.sub_le _ _) len
    (unpow (Nat.pow_pos (Nat.succ_pos a)) hh (cross inc))


private theorem degree_union {d : Nat} (hdpos : 1 ≤ d)
    (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) (hi : ∀ x, x ∉ N x)
    (hr : ∀ x ∈ xs, (N x).length = d-1) (hd : xs.Nodup)
    (inc : 4 * d^(d-1) ≤ 11 * (d-1)^(d-1))
    (ts : List (List V)) (L : Nat) (ht : ∀ t ∈ ts, t.Nodup ∧ t ⊆ xs ∧ L ≤ t.length) :
    bad N (d-1) xs [] ts * (11*d)^L ≤
      mass N (d-1) xs [] * (ts.length * (11*d-4)^L) := by
  have hc : 4 * (d-1+1)^(d-1) ≤ 11 * (d-1)^(d-1) := by
    rw [Nat.sub_add_cancel hdpos]
    exact inc
  have g := union_bound hs hi hr hd hc ts L ht
  rw [Nat.sub_add_cancel hdpos] at g
  exact g

/-- The two-class packing criterion for the graph on seven-spaces. -/
theorem seven (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) (hi : ∀ x, x ∉ N x)
    (hr : ∀ x ∈ xs, (N x).length = D 7 3 - 1) (hd : xs.Nodup)
    (lo high : List (List V))
    (small₄ : lo.length ≤ 15 * 2^40) (small₅ : high.length * fact 14 ≤ 1024^14)
    (avoids₄ : ∀ t ∈ lo, t.Nodup ∧ t ⊆ xs ∧ 262144 ≤ t.length)
    (avoids₅ : ∀ t ∈ high, t.Nodup ∧ t ⊆ xs ∧ 394240 ≤ t.length) :
    ∃ I ⊆ xs, Independent N I ∧ Hits I (lo ++ high) := by
  have h₁ := degree_union (d := D 7 3) (by decide) hs hi hr hd inclusion7 lo 262144 avoids₄
  have h₂ := degree_union (d := D 7 3) (by decide) hs hi hr hd inclusion7 high 394240 avoids₅
  have pos := mass_pos (by decide : 0 < D 7 3 - 1) N xs []
  have u := sevenUnion _ _ _ _ _ 262144 394240 pos small₄ small₅
    (Nat.le_refl _) (Nat.le_refl _) h₁ h₂
  have h : bad N (D 7 3-1) xs [] (lo ++ high) < mass N (D 7 3-1) xs [] := by
    simpa only [bad, List.map_append, List.sum_append] using u
  obtain ⟨I, sub, ind, _, hit⟩ := witness hd h
  exact ⟨I, sub, ind, hit⟩

/-- The single-class packing criterion for the graph on nine-spaces. -/
theorem nine (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) (hi : ∀ x, x ∉ N x)
    (hr : ∀ x ∈ xs, (N x).length = D 9 4 - 1) (hd : xs.Nodup)
    (tests : List (List V)) (small : tests.length ≤ 2^390)
    (avoids : ∀ t ∈ tests, t.Nodup ∧ t ⊆ xs ∧ 2^36 ≤ 124*t.length) :
    ∃ I ⊆ xs, Independent N I ∧ Hits I tests := by
  have ha : ∀ t ∈ tests, t.Nodup ∧ t ⊆ xs ∧ 554189329 ≤ t.length := by
    intro t ht
    obtain ⟨nd, sub, len⟩ := avoids t ht
    exact ⟨nd, sub, by omega⟩
  have h₁ := degree_union (d := D 9 4) (by decide) hs hi hr hd inclusion9 tests 554189329 ha
  have pos := mass_pos (by decide : 0 < D 9 4 - 1) N xs []
  have u := nineUnion _ _ _ 554189329 pos small (by decide +kernel) h₁
  obtain ⟨I, sub, ind, _, hit⟩ := witness hd u
  exact ⟨I, sub, ind, hit⟩

/-- A geometric test for the seven-space construction: r is the rank of
the point set being avoided; n counts successful surjections on its span.
The last inequality accounts for free extensions and kernel multiplicity. -/
def MapTest (Counts : Nat → Nat → Nat → Prop) (xs t : List V) (low : Prop) : Prop :=
  t.Nodup ∧ t ⊆ xs ∧ ∃ r n, 4 ≤ r ∧ r ≤ 10 ∧ (r = 4 ↔ low) ∧
    Counts r 14 n ∧ n * 8^(10-r) ≤ 168 * t.length

/-- Seven-space packing existence, using the rank recurrence itself rather
than lower bounds on the individual test sizes. -/
theorem sevenFromCounts {Counts : Nat → Nat → Nat → Prop} (laws : CountingLaws Counts)
    (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) (hi : ∀ x, x ∉ N x)
    (hr : ∀ x ∈ xs, (N x).length = D 7 3 - 1) (hd : xs.Nodup)
    (lo high : List (List V))
    (small₄ : lo.length ≤ 15 * 2^40) (small₅ : high.length * fact 14 ≤ 1024^14)
    (test₄ : ∀ t ∈ lo, MapTest Counts xs t True)
    (test₅ : ∀ t ∈ high, MapTest Counts xs t False) :
    ∃ I ⊆ xs, Independent N I ∧ Hits I (lo ++ high) := by
  apply seven hs hi hr hd lo high small₄ small₅
  · intro t ht
    obtain ⟨nd, sub, r, n, lr, ur, eq, hc, hm⟩ := test₄ t ht
    have h := Nat.le_trans (min_avoid r lr ur) (kernel_bound laws r n _ lr ur hc hm)
    rw [ite_eq_left (eq.mpr True.intro)] at h
    exact ⟨nd, sub, h⟩
  · intro t ht
    obtain ⟨nd, sub, r, n, lr, ur, eq, hc, hm⟩ := test₅ t ht
    have h := Nat.le_trans (min_avoid r lr ur) (kernel_bound laws r n _ lr ur hc hm)
    rw [ite_eq_right eq.mp] at h
    exact ⟨nd, sub, h⟩

end Erdos616Projective.PackingBounds

import A081097.GlobalBound
import A081097.SpecialSequences
import A081097.SpecialRules
import A081097.LargeRaw

namespace A081097

open Sequence OrbitBoundBridge

def IsLiteralSequence (m : ℕ) (a : ℕ → ℕ) : Prop :=
  StrictMono a ∧ Set.range a = {n | 0 < n ∧ FloorSol m n}

private theorem model_affine {m : ℕ} (hm : 2 ≤ m) (M : FloorModel m) :
    HasAffineRecurrence (fun j => (M.a j : ℚ)) (2*M.S.r) := by
  let r := M.S.r
  obtain ⟨b,h⟩ := M.integer_stride hm
  have hri : r < (2*r-1)+1 := by have := M.S.pos; omega
  have hR (n : ℕ) : (M.a (n+((2*r-1)+1)) : ℚ) =
      (2*(M.unit.x : ℚ)) * (M.a (n+r) : ℚ) - (M.a n : ℚ) + (b : ℚ) := by
    rw [show n+((2*r-1)+1)= n+r+r by have := M.S.pos; omega]
    exact_mod_cast h n
  obtain ⟨c,_,hc⟩ := affineCoefficients_of_two_lag (a := fun j => (M.a j : ℚ)) M.S.pos hri
    (2*(M.unit.x : ℚ)) (b : ℚ) hR
  have hh : (2*r-1)+1=2*r := by have := M.S.pos; omega
  rw [← hh]
  exact ⟨c,(b : ℚ),hc⟩

/-- Exact exception set for constant rational affine rules, allowing eventual
validity. Separates the uniform arithmetic bound from the theorem glue. -/
theorem affine_classification_of_large_bound
    (hl : ∀ m, 54 ≤ m → 2*rawOrbitBound m+1 ≤ m)
    {m : ℕ} (hm : 2 ≤ m) (hn : ∀ q : ℕ, m ≠ q^2)
    {a : ℕ → ℕ} (ha : IsLiteralSequence m a) :
    (∃ d ≤ m, HasEventuallyAffineRecurrence (fun j => (a j : ℚ)) d) ↔
      m ≠ 5 ∧ m ≠ 13 := by
  constructor
  · rintro ⟨d,hd,h⟩
    constructor
    · intro he
      subst m
      exact (SpecialSequences.literal_seq5_min_orders a ha.1 ha.2).2.2.1 d (by omega) (by
        simpa only [Int.cast_natCast] using h)
    · intro he
      subst m
      exact (SpecialSequences.literal_seq13_min_orders a ha.1 ha.2).2.2.1 d (by omega) (by
        simpa only [Int.cast_natCast] using h)
  · rintro ⟨h5,h13⟩
    obtain ⟨M,hgen⟩ := exists_least_floorModel hm hn
    have hR : 2*M.S.r ≤ m := by
      by_cases hlt : m < 54
      · exact small_affine_model_count hm hlt hn M hgen h5 h13
      · have hb := seed_card_le_rawOrbitBound hm M.unit_valid M.unit_gt hgen
        rw [← M.S.card_eq_finite_seed_card hm] at hb
        have h := hl m (by omega)
        omega
    have heq := Windows.equal_of_strictMono_of_range_eq ha.1 M.sorted (ha.2.trans M.range_eq.symm)
    rw [heq]
    obtain ⟨c,b,h⟩ := model_affine hm M
    exact ⟨2*M.S.r,hR,c,b,0,fun n _ => h n⟩

/-- Exact exception set for constant rational homogeneous rules, allowing
eventual validity and using the same checked small-parameter certificates. -/
theorem homogeneous_classification_of_large_bound
    (hl : ∀ m, 54 ≤ m → 2*rawOrbitBound m+1 ≤ m)
    {m : ℕ} (hm : 2 ≤ m) (hn : ∀ q : ℕ, m ≠ q^2)
    {a : ℕ → ℕ} (ha : IsLiteralSequence m a) :
    (∃ d ≤ m, HasEventuallyHomogeneousRecurrence (fun j => (a j : ℚ)) d) ↔
      m ≠ 2 ∧ m ≠ 5 ∧ m ≠ 13 := by
  constructor
  · rintro ⟨d,hd,h⟩
    refine ⟨?_,?_,?_⟩
    · intro he
      subst m
      exact (SpecialSequences.literal_seq2_min_orders a ha.1 ha.2).2.2.2 d (by omega) (by
        simpa only [Int.cast_natCast] using h)
    · intro he
      subst m
      exact (SpecialSequences.literal_seq5_min_orders a ha.1 ha.2).2.2.2 d (by omega) (by
        simpa only [Int.cast_natCast] using h)
    · intro he
      subst m
      exact (SpecialSequences.literal_seq13_min_orders a ha.1 ha.2).2.2.2 d (by omega) (by
        simpa only [Int.cast_natCast] using h)
  · rintro ⟨h2,h5,h13⟩
    obtain ⟨M,hM⟩ := nonexception_model_count_of_large_raw hl hm hn h2 h5 h13
    have heq := Windows.equal_of_strictMono_of_range_eq ha.1 M.sorted (ha.2.trans M.range_eq.symm)
    rw [heq]
    obtain ⟨c,h⟩ := homogeneousRecurrence_succ_of_affineRecurrence (model_affine hm M)
    exact ⟨2*M.S.r+1,hM,c,0,fun n _ => h n⟩

theorem affine_classification {m : ℕ} (hm : 2 ≤ m) (hn : ∀ q : ℕ, m ≠ q^2)
    {a : ℕ → ℕ} (ha : IsLiteralSequence m a) :
    (∃ d ≤ m, HasEventuallyAffineRecurrence (fun j => (a j : ℚ)) d) ↔
      m ≠ 5 ∧ m ≠ 13 :=
  affine_classification_of_large_bound large_raw_bound hm hn ha

theorem homogeneous_classification {m : ℕ} (hm : 2 ≤ m) (hn : ∀ q : ℕ, m ≠ q^2)
    {a : ℕ → ℕ} (ha : IsLiteralSequence m a) :
    (∃ d ≤ m, HasEventuallyHomogeneousRecurrence (fun j => (a j : ℚ)) d) ↔
      m ≠ 2 ∧ m ≠ 5 ∧ m ≠ 13 :=
  homogeneous_classification_of_large_bound large_raw_bound hm hn ha

/-- With a freely chosen period, both integer affine lag and period can be
at most m, for every admissible parameter of the original floor equation. -/
theorem integer_period_lag_le_parameter {m : ℕ} (hm : 2 ≤ m) (hn : ∀ q : ℕ, m ≠ q^2)
    {a : ℕ → ℕ} (ha : IsLiteralSequence m a) :
    ∃ d p : ℕ, 0 < d ∧ d ≤ m ∧ 0 < p ∧ p ≤ m ∧
      Assembly.IntPeriodicAffine (fun j => (a j : ℤ)) d p := by
  by_cases h5 : m=5
  · subst m
    obtain ⟨b,hb,hbr,hseq⟩ := SpecialSequences.literal_seq5
    rw [Windows.equal_of_strictMono_of_range_eq ha.1 hb (ha.2.trans hbr.symm),hseq]
    exact ⟨4,4,by decide,by decide,by decide,by decide,SpecialRules.seq5_integer_periodic⟩
  by_cases h13 : m=13
  · subst m
    obtain ⟨b,hb,hbr,hseq⟩ := SpecialSequences.literal_seq13
    rw [Windows.equal_of_strictMono_of_range_eq ha.1 hb (ha.2.trans hbr.symm),hseq]
    exact ⟨7,7,by decide,by decide,by decide,by decide,SpecialRules.seq13_integer_periodic⟩
  obtain ⟨M,hM⟩ := nonexception_affine_model_count_of_large_raw large_raw_bound hm hn h5 h13
  rw [Windows.equal_of_strictMono_of_range_eq ha.1 M.sorted (ha.2.trans M.range_eq.symm)]
  exact M.integer_affine_bounded hm hM

end A081097

import Rank36Original
import Rank36Types
import Rank36Balanced
import Rank36TransferGates
import Rank36Witnesses
import Rank36NoExterior
import Rank36Swap
import Rank36Close
import Rank36Lower

namespace Rank36
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

/-- The sole external *proof parameter* of the assembled Lean theorem.
The C++ searches supply the five local type exclusions (using the
handwritten intervening cap reductions), and the handwritten closure
argument supplies the (7,7) exclusion. Neither is a Lean axiom. -/
def ReplayAndClosure (α : Type*) [DecidableEq α] : Prop :=
  ∀ S : Finset (Finset α), Uniform (↑S : Set (Finset α)) →
    Local (↑S : Set (Finset α)) → Avoids (↑S : Set (Finset α)) → Critical S →
    (∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card ≤ 14) →
    SearchedTypes (↑S : Set (Finset α)) ∧ Closure77 (↑S : Set (Finset α))

/-- The rank-36 upper bound under the explicit external reductions. -/
theorem rank36_upper (external : ReplayAndClosure α)
    {F : Set (Finset α)} (hu : Uniform F) (hl : Local F) :
    ∃ T : Finset α, T.card ≤ 7 ∧ Hits T F := by
  rcases avoids_or_cover F with av | cover
  · exfalso
    obtain ⟨S,sub,sa,crit⟩ := finite_critical av
    have su := restrict_uniform hu sub
    have sl := restrict_local hl sub
    obtain ⟨searched,closure⟩ := external S su sl sa crit
      (fun _ ha _ hb ne ↦ critical_pair_cap su sl sa crit ha hb ne)
    obtain ⟨A,aS,B,bS,minimum⟩ := minimum_pair su sl sa
    obtain ⟨E,star⟩ := exists_star su sl sa aS bS minimum
    have cap {A B C D : Finset α} (a : A ∈ S) (b : B ∈ S) (c : C ∈ S) (d : D ∈ S)
        (hm : (A ∩ B).card = 8) (h1 : (A ∩ B ∩ C).card = 1)
        (h2 : (A ∩ B ∩ D).card = 1)
        (hs : Disjoint (A ∩ B ∩ C) (A ∩ B ∩ D)) :
        (A ∩ C ∩ D).card ≤ 4 :=
      (balanced_of_exclusions su sl sa (spread_seven su sl sa) searched closure
        (show Quartet (↑S : Set (Finset α)) A B C D from ⟨a,b,c,d,hm,h1,h2,hs⟩)).1.le
    obtain ⟨U,V,hU,hV,pU,pV,tri⟩ :=
      project su sl sa aS bS minimum star cap (spread_seven su sl sa)
    exact close U V hU hV pU pV tri
  · exact cover

theorem rank36_ground_upper (external : ReplayAndClosure α)
    {F : Set (Finset α)} (hu : Uniform F) (hl : GroundLocal F) :
    ∃ T : Finset α, T.card ≤ 7 ∧ Hits T F :=
  rank36_upper external hu (fullLocal_implies_local (groundLocal_iff_fullLocal.mp hl))

theorem rank36_witness (external : ReplayAndClosure α)
    {F : Set (Finset α)} (hu : Uniform F) (hA : Avoids F) :
    ∃ S : Finset (Finset α), (∀ E ∈ S, E ∈ F) ∧ S.Nonempty ∧
      S.card ≤ 7 ∧ (S.biUnion id).card ≤ 105 ∧ ∀ x, ∃ E ∈ S, x ∉ E :=
  witness_of_upper hA (rank36_upper external hu)

def Bound36 (t : ℕ) : Prop :=
  ∀ {α : Type} [DecidableEq α] {F : Set (Finset α)},
    Uniform F → GroundLocal F → ∃ T : Finset α, T.card ≤ t ∧ Hits T F

theorem bound36_exists : ∃ t : ℕ, Bound36 t := by
  refine ⟨36,?_⟩
  intro α inst F hu hl
  by_cases h : F.Nonempty
  · obtain ⟨A,aF⟩ := h
    refine ⟨A,(hu A aF).le,?_⟩
    intro B bF
    have loc := fullLocal_implies_local (groundLocal_iff_fullLocal.mp hl)
    simpa using common₃ hu loc aF bF bF
  · exact ⟨∅,by simp,fun E eF ↦ (h ⟨E,eF⟩).elim⟩

noncomputable def t36 : ℕ := Nat.find bound36_exists

theorem t36_isLeast : IsLeast {t : ℕ | Bound36 t} t36 :=
  ⟨Nat.find_spec bound36_exists, fun _ h => Nat.find_min' bound36_exists h⟩

theorem t36_ge_seven : 7 ≤ t36 := by
  obtain ⟨u,l,_,hno⟩ := Rank36Lower.rank36_ground_lower
  have h : Bound36 t36 := t36_isLeast.1
  obtain ⟨T,ht,hh⟩ := h u l
  by_contra! hsmall
  exact hno T (by omega) hh

theorem t36_eq_seven (external : ∀ (α : Type) [DecidableEq α], ReplayAndClosure α) :
    t36 = 7 := by
  apply Nat.le_antisymm _ t36_ge_seven
  apply t36_isLeast.2
  intro α inst F hu hl
  exact rank36_ground_upper (external α) hu hl

/-- Smaller trust boundary of the one-point exchange route. In particular
the (4,5) exclusion is derived in Lean; the remaining exclusions come
from the companion certificates and the separate core closure. -/
def ReducedCertificates (α : Type*) [DecidableEq α] : Prop :=
  ∀ S : Finset (Finset α), Uniform (↑S : Set (Finset α)) →
    Local (↑S : Set (Finset α)) → Avoids (↑S : Set (Finset α)) → Critical S →
    (∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card ≤ 14) →
    HighExclusions (↑S : Set (Finset α)) ∧ Closure77 (↑S : Set (Finset α)) ∧
      Last55 (↑S : Set (Finset α))

theorem replay_from_reduced (red : ReducedCertificates α) : ReplayAndClosure α := by
  intro S u l av crit cap
  obtain ⟨high,cls,last⟩ := red S u l av crit cap
  refine ⟨?_, cls⟩
  intro A B C D q
  have h := balanced_reduced u l av high cls last q
  dsimp
  omega

theorem t36_eq_seven_reduced (red : ∀ (α : Type) [DecidableEq α], ReducedCertificates α) :
    t36 = 7 :=
  t36_eq_seven (fun α _ ↦ replay_from_reduced (red α))

end Rank36

#print axioms Rank36.rank36_upper
#print axioms Rank36.rank36_witness
#print axioms Rank36.t36_ge_seven
#print axioms Rank36.t36_eq_seven

#print axioms Rank36.t36_eq_seven_reduced

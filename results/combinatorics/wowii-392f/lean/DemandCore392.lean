import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Set.Card

namespace Wow392d

variable {V : Type*}

private theorem matchingFromPairing [Fintype V] (G : SimpleGraph V) (D : Finset V)
    (f : D → V) (hf : Function.Injective f)
    (hout : ∀ x, f x ∉ D) (hadj : ∀ x : D, G.Adj x (f x)) :
    ∃ M : G.Subgraph, M.IsMatching ∧ D.card ≤ M.edgeSet.ncard := by
  classical
  let M : G.Subgraph :=
    { verts := {v | v ∈ D ∨ ∃ x : D, f x = v}
      Adj := fun v w => ∃ x : D, (v = (x : V) ∧ w = f x) ∨ (v = f x ∧ w = (x : V))
      adj_sub := by
        rintro v w ⟨x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact hadj x
        · exact (hadj x).symm
      edge_vert := by
        rintro v w ⟨x, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
        · exact Or.inl x.property
        · exact Or.inr ⟨x, rfl⟩
      symm := by
        rintro v w ⟨x, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
        · exact ⟨x, Or.inr ⟨h₂, h₁⟩⟩
        · exact ⟨x, Or.inl ⟨h₂, h₁⟩⟩ }
  refine ⟨M, ?_, ?_⟩
  · intro v hv
    change v ∈ D ∨ ∃ x : D, f x = v at hv
    rcases hv with hv | ⟨x, rfl⟩
    · let x : D := ⟨v, hv⟩
      refine ⟨f x, ⟨x, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      rintro w ⟨y, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
      · have hxy : x = y := Subtype.ext h₁
        exact h₂.trans (congrArg f hxy).symm
      · exact ((hout y) (h₁ ▸ hv)).elim
    · refine ⟨(x : V), ⟨x, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
      rintro w ⟨y, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
      · exact ((hout x) (h₁.symm ▸ y.property)).elim
      · exact h₂.trans (congrArg Subtype.val (hf h₁)).symm
  · let e : D → M.edgeSet := fun x => ⟨s((x : V), f x), ⟨x, Or.inl ⟨rfl, rfl⟩⟩⟩
    have he : Function.Injective e := by
      intro x y h
      have h' : s((x : V), f x) = s((y : V), f y) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp h' with ⟨hxy, _⟩ | ⟨hxy, _⟩
      · exact Subtype.ext hxy
      · exact ((hout y) (hxy ▸ x.property)).elim
    rw [← Set.Nat.card_coe_set_eq, ← Set.ncard_coe_Finset D, ← Set.Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective e he

theorem mixedDemandOfHallCover [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (hc : ∀ (L R : Finset V) (r : V → V → Prop), Disjoint L R →
      ∃ D : Finset V, D ⊆ L ∪ R ∧ (∀ l ∈ L, ∀ v ∈ R, r l v → l ∈ D ∨ v ∈ D) ∧
      ∃ f : D → V, Function.Injective f ∧
        ∀ x : D, f x ∈ L ∪ R ∧ f x ∉ D ∧ (r x (f x) ∨ r (f x) x))
    (Q W : V → Prop)
    (hQ : ∀ v w, Q v → Q w → ¬G.Adj v w)
    (hW : ∀ v, W v → ∃ w, G.Adj v w) :
    ∃ (D : Finset V) (M : G.Subgraph), M.IsMatching ∧ D.card ≤ M.edgeSet.ncard ∧
      (∀ v, v ∉ D → W v → ∃ w ∈ D, G.Adj v w) ∧
      (∀ v w, v ∉ D → Q v → G.Adj v w → w ∈ D) := by
  classical
  let A : Finset V := Finset.univ.filter Q
  have hA : ∀ v, v ∈ A ↔ Q v := by intro v; simp [A]
  let C : Finset (Finset V) := Finset.univ.filter (fun I => A ⊆ I ∧ G.IsIndepSet (I : Set V))
  have hC : ∀ I, I ∈ C ↔ A ⊆ I ∧ G.IsIndepSet (I : Set V) := by
    intro I
    simp [C]
  have hCA : A ∈ C := by
    apply (hC A).mpr
    refine ⟨fun _ hx => hx, (SimpleGraph.isIndepSet_iff G).mpr ?_⟩
    intro a ha b hb _
    exact hQ a b ((hA a).mp ha) ((hA b).mp hb)
  obtain ⟨I, hIC, hImax⟩ := Finset.exists_max_image C Finset.card ⟨A, hCA⟩
  obtain ⟨hAI, hI⟩ := (hC I).mp hIC
  have hInbr (v : V) (hv : v ∉ I) : ∃ w ∈ I, G.Adj v w := by
    by_contra hn
    have hins : G.IsIndepSet ((insert v I : Finset V) : Set V) := by
      apply (SimpleGraph.isIndepSet_iff G).mpr
      intro a ha b hb hab h
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact hab rfl
      · exact hn ⟨b, hb, h⟩
      · exact hn ⟨a, ha, h.symm⟩
      · exact ((SimpleGraph.isIndepSet_iff G).mp hI) ha hb hab h
    have hI' : insert v I ∈ C := (hC _).mpr
      ⟨fun _ hx => Finset.mem_insert_of_mem (hAI hx), hins⟩
    have h := hImax _ hI'
    rw [Finset.card_insert_of_not_mem hv] at h
    omega
  have hd : Disjoint (Finset.univ \ I) I := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    exact (Finset.mem_sdiff.mp hv).2 hv'
  obtain ⟨D, _, hcover, f, hf, hfd⟩ := hc (Finset.univ \ I) I G.Adj hd
  obtain ⟨M, hm, hcard⟩ := matchingFromPairing G D f hf (fun x => (hfd x).2.1)
    (fun x => (hfd x).2.2.elim id SimpleGraph.Adj.symm)
  have allHere (v w : V) (hvi : v ∈ I) (hv : v ∉ D) (hvw : G.Adj v w) : w ∈ D := by
    have hwi : w ∉ I := by
      intro hwi
      exact ((SimpleGraph.isIndepSet_iff G).mp hI) hvi hwi hvw.ne hvw
    have hwL : w ∈ Finset.univ \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwi⟩
    exact (hcover w hwL v hvi hvw.symm).resolve_right hv
  refine ⟨D, M, hm, hcard, ?_, ?_⟩
  · intro v hv hvW
    by_cases hvi : v ∈ I
    · obtain ⟨w, hvw⟩ := hW v hvW
      exact ⟨w, allHere v w hvi hv hvw, hvw⟩
    · obtain ⟨w, hwi, hvw⟩ := hInbr v hvi
      have hvL : v ∈ Finset.univ \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvi⟩
      exact ⟨w, (hcover v hvL w hwi hvw).resolve_left hv, hvw⟩
  · intro v w hv hvQ hvw
    exact allHere v w (hAI ((hA v).mpr hvQ)) hv hvw

end Wow392d

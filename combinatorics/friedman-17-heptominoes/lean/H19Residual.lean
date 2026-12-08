import H19Transport
namespace F17.H19Residual
open Friedman17.Witness
open H19Parity

theorem count_defect_add {F Q : Shape} (p : Lower.Packing Bridge.Legal F Q 3)
    (hF : F.card = 19) (hQ : Q.card = 6) :
    ∃ x ∉ p.occupied, insert x p.occupied = F ∧ defect F = defect p.occupied + color x := by
  classical
  have hsub := p.occupied_subset
  have hcc : p.occupied.card = 18 := by rw [p.occupied_card,hQ]
  have hdiff : (F \ p.occupied).card = 1 := by
    rw [Finset.card_sdiff hsub,hF,hcc]
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hdiff
  have hx' : x ∈ F \ p.occupied := by rw [hx]; simp
  obtain ⟨hxf,hxo⟩ := Finset.mem_sdiff.mp hx'
  have hI : insert x p.occupied = F := by
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hxf hsub)
    rw [Finset.card_insert_of_not_mem hxo,hcc,hF]
  refine ⟨x,hxo,hI,?_⟩
  conv_lhs => rw [← hI]
  unfold defect
  rw [Finset.sum_insert hxo,add_comm]

theorem balanced_frame_defect {F Q : Shape} (p : Lower.Packing Bridge.Legal F Q 3)
    (hF : F.card = 19) (hQ : Q.card = 6) (h0 : defect Q = 0) :
    defect F = 1 ∨ defect F = -1 := by
  obtain ⟨x,_,_,hx⟩ := count_defect_add p hF hQ
  rw [occupied_defect] at hx
  simp only [defect_copy_zero p h0,Finset.sum_const_zero,zero_add] at hx
  rw [hx]
  unfold color
  split <;> simp

theorem imbalanced_occupied_congr {F R : Shape} (q : Lower.Packing Bridge.Legal F R 3)
    (h2 : defect R = 2 ∨ defect R = -2) : defect q.occupied % 4 = 2 := by
  have e := occupied_defect q
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one] at e
  change defect q.occupied = defect (R.map (q.motion 0).toEmbedding) +
    (defect (R.map (q.motion 1).toEmbedding) + defect (R.map (q.motion 2).toEmbedding)) at e
  have t0 := defect_copy_two q h2 0
  have t1 := defect_copy_two q h2 1
  have t2 := defect_copy_two q h2 2
  omega

/-- Every triple packing of the imbalanced donor omits the minority-color
cell, if a balanced donor can also pack three times. -/
theorem omitted_color {F Q R : Shape} (p : Lower.Packing Bridge.Legal F Q 3)
    (q : Lower.Packing Bridge.Legal F R 3) (hF : F.card = 19)
    (hQ : Q.card = 6) (hR : R.card = 6) (h0 : defect Q = 0)
    (h2 : defect R = 2 ∨ defect R = -2) :
    ∃ x ∉ q.occupied, insert x q.occupied = F ∧
      color x = - defect F ∧ defect q.occupied = 2 * defect F := by
  obtain ⟨x,hx,hins,hEq⟩ := count_defect_add q hF hR
  have hB := balanced_frame_defect p hF hQ h0
  have hI := imbalanced_occupied_congr q h2
  have hs : color x = 1 ∨ color x = -1 := by unfold color; split <;> simp
  exact ⟨x,hx,hins,by omega,by omega⟩

#print axioms omitted_color
end F17.H19Residual

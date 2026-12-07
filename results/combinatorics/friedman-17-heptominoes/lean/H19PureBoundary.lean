import H19PureCoreReplay
import Witness
import Std.Data.HashSet.Lemmas

namespace F17.H19PureBoundary

open Friedman17.Witness

/-- The pure replay's edge boundary is exactly a geometric side-adjacent
vacant cell. This validates the finite completion domain of its connected
18-cell cores. -/
theorem mem_edgeBound {U : NumberPure.S} {p : Point} :
    p ∈ NumberPure.edgeBound U ↔
      p ∉ U.toFinset ∧ ∃ q ∈ U.toFinset, Adj q p := by
  have hd (q : Point) :
      p ∈ NumberPure.dirs.map (NumberPure.add q) ↔ Adj q p := by
    obtain ⟨x,y⟩ := q
    obtain ⟨u,v⟩ := p
    simp [NumberPure.dirs,NumberPure.add,Adj] <;> omega
  have hnot : (!U.contains p) = true ↔ p ∉ U := by
    cases h : U.contains p with
    | true =>
      have hm := List.contains_iff.mp h
      simp [h,hm]
    | false =>
      have hn : p ∉ U := fun x => by
        have ht : U.contains p = true := List.contains_iff.mpr x
        rw [h] at ht
        contradiction
      simp [h,hn]
  unfold NumberPure.edgeBound
  rw [List.mem_filter,hnot]
  rw [show (p ∈ NumberPure.dedup (U.flatMap fun x => List.map (NumberPure.add x) NumberPure.dirs)) ↔
      p ∈ U.flatMap (fun x => List.map (NumberPure.add x) NumberPure.dirs) from by
        rw [NumberPure.dedup,Std.HashSet.mem_toList,Std.HashSet.mem_iff_contains,
          Std.HashSet.contains_ofList,List.contains_iff]]
  simp only [List.mem_flatMap,hd,List.mem_toFinset]
  exact and_comm

#print axioms mem_edgeBound

end F17.H19PureBoundary

import NumberPureProof107

namespace F17.NumberPure
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def edgeBound (p : S) : S :=
  (dedup (p.flatMap (fun x => dirs.map (add x)))).filter (fun x => !p.contains x)

def candidates31Core (u : S) : Bool :=
  !has u u31 2 || !has u v31 2 ||
    (edgeBound u).all (fun p => pass31 (p::u))

/-- Independent native computation for both cases of the smaller graph proof.
The connection to the mathematical decomposition is in H19Graph.md and is
not asserted to be formalized here. -/
theorem replay31cores :
    let ds := grow [d31] d31
    let ts := grow ds d31
    ds.length = 79 ∧ ds.all (fun u => !has u u31 2 || !has u v31 2) = true ∧
      ts.length = 6130 ∧ ts.all candidates31Core = true := by native_decide
#print axioms replay31cores

end F17.NumberPure

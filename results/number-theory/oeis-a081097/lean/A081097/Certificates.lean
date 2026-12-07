import Std
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Finite, executable arithmetic certificates for A081097.

All displayed certificate theorems are proved by kernel reduction (`decide`).
No native evaluation axiom is used.
-/

namespace A081097

namespace Cert

set_option maxRecDepth 20000
set_option maxHeartbeats 0

/-- Number of roots of `x² ≡ m (mod d)`, with representatives `0,…,d-1`. -/
def rootCount (m d : Nat) : Nat :=
  ((List.range d).filter fun r => r * r % d == m % d).length

/-- The label bound for one norm magnitude. -/
def oneNormBound (m d : Nat) : Nat :=
  ((List.range' 1 d).filterMap fun g =>
    if d % (g*g) == 0 then some (rootCount m (d/(g*g))) else none).sum

/-- The combined upper bound on the number of distinct congruent Pell orbits. -/
def orbitBound (m : Nat) : Nat :=
  oneNormBound m (m-1) + oneNormBound m (2*m-1)

def smallExceptions : List (Nat × Nat) :=
  (List.range' 2 52).filterMap fun m =>
    if (List.range (m+1)).any (fun t => t*t == m) then none
    else if 2 * orbitBound m + 1 > m then some (m, orbitBound m)
    else none

/-- The small-parameter comparison in a form suitable for downstream proofs. -/
theorem smallBound : ∀ m : Fin 54,
    2 ≤ (m : Nat) →
    (∀ t : Fin 54, (t : Nat)*(t : Nat) ≠ (m : Nat)) →
    2 * orbitBound m + 1 ≤ m.val ∨ m.val = 2 ∨ m.val = 5 ∨ m.val = 13 := by decide

theorem smallExceptions_eq : smallExceptions = [(2,1),(5,4),(13,7)] := by decide

abbrev Pair := Int × Int

def mul (m : Nat) (z w : Pair) : Pair :=
  (z.1*w.1 + (m : Int)*z.2*w.2, z.1*w.2 + z.2*w.1)

def norm (m : Nat) (z : Pair) : Int := z.1*z.1 - (m : Int)*z.2*z.2

def eps2 : Pair := (3,2)
def eps5 : Pair := (161,72)
def eps13 : Pair := (842401,233640)

def seed2 : List Pair := [(1,1)]
def seed5 : List Pair := [(4,2),(29,13),(114,51),(199,89)]
def seed13 : List Pair :=
  [(25,7),(90,25),(155,43),(2989,829),(18446,5116),(355666,98644),(2194919,608761)]

theorem eps_certificate :
    norm 2 eps2 = 1 ∧ eps2.1 % 2 = 1 ∧
    norm 5 eps5 = 1 ∧ eps5.1 % 5 = 1 ∧
    norm 13 eps13 = 1 ∧ eps13.1 % 13 = 1 := by decide

/-- Arithmetic bisection of the square-root boundary, maintaining a lower and upper candidate. -/
def squareBisect (n : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | k+1, lo, hi =>
    if lo+1 ≥ hi then lo
    else
      let mid := (lo+hi)/2
      if mid*mid ≤ n then squareBisect n k mid hi
      else squareBisect n k lo mid

def squareRoot (n : Nat) : Nat := squareBisect n 32 0 (n+1)

/-- The inverse of a positive unit preserves positivity of the second
coordinate of a positive, negative-norm pair. -/
theorem inv_y_pos (m : Nat) (u z : Pair) (d : Int)
    (hu : 0 < u.1) (hv : 0 ≤ u.2) (hx : 0 < z.1) (hy : 0 < z.2)
    (hd : 0 < d) (huNorm : norm m u = 1) (hzNorm : norm m z = -d) :
    0 < (mul m (u.1,-u.2) z).2 := by
  have hId : (u.1*z.2)^2 - (u.2*z.1)^2 = z.2^2 + u.2^2*d := by
    calc
      _ = z.2^2 * norm m u - u.2^2 * norm m z := by unfold norm; ring
      _ = _ := by rw [huNorm,hzNorm]; ring
  have hpos := mul_pos hu hy
  have hnneg := mul_nonneg hv hx.le
  have hterm := mul_nonneg (sq_nonneg u.2) hd.le
  have hyy := sq_pos_of_pos hy
  by_contra h
  have hle : u.1*z.2 ≤ u.2*z.1 := by
    unfold mul at h
    push_neg at h
    push_cast at h
    linarith
  have hsq := mul_le_mul hle hle hpos.le hnneg
  nlinarith

/-- A positive pair with nonpositive first coordinate after one inverse step
obeys the short ordinate bound used in the seed sieve. -/
theorem short_seed_bound (m : Nat) (u z : Pair) (d : Int)
    (hu : 0 < u.1) (hv : 0 ≤ u.2) (hx : 0 < z.1) (hy : 0 < z.2)
    (huNorm : norm m u = 1) (hzNorm : norm m z = -d)
    (hprev : (mul m (u.1,-u.2) z).1 ≤ 0) :
    (m : Int)*z.2^2 ≤ u.1^2*d := by
  have hm : (0 : Int) ≤ (m : Int) := by positivity
  have hle : u.1*z.1 ≤ (m : Int)*u.2*z.2 := by
    dsimp only [mul] at hprev
    nlinarith only [hprev]
  have hleft := mul_pos hu hx
  have hright := mul_nonneg (mul_nonneg hm hv) hy.le
  have hsq := mul_le_mul hle hle hleft.le hright
  have hId : (u.1*z.1)^2 - ((m : Int)*u.2*z.2)^2 =
      (m : Int)*z.2^2 - u.1^2*d := by
    calc
      _ = u.1^2 * norm m z + (m : Int)*z.2^2 * norm m u := by unfold norm; ring
      _ = _ := by rw [huNorm,hzNorm]; ring
  nlinarith only [hsq,hId]

/-- List all small-unit representatives, in increasing second coordinate, first for each norm. -/
def rawSeeds (m u : Nat) : List (Int × Int × Nat) :=
  [m-1,2*m-1].flatMap fun d =>
    (List.range' 1 (squareRoot (u*u*d/m))).filterMap fun y =>
      let z := m*y*y
      let x := squareRoot (z-d)
      if z > d && x*x == z-d then some (Int.ofNat x, Int.ofNat y,d) else none


/-- Correctness invariant for the arithmetic bisection used by the finite seed search. -/
theorem squareBisect_spec (n k lo hi : Nat)
    (hlo : lo*lo ≤ n) (hhi : n < hi*hi) (hw : hi-lo ≤ 2^k) :
    squareBisect n k lo hi = Nat.sqrt n := by
  induction k generalizing lo hi with
  | zero =>
    have hlt : lo < hi := by
      by_contra hn
      have hge : hi ≤ lo := by omega
      have hsq := Nat.mul_le_mul hge hge
      omega
    have hh : hi = lo+1 := by simp at hw; omega
    apply Nat.eq_sqrt.mpr
    exact ⟨hlo, hh ▸ hhi⟩
  | succ k ih =>
    have hwidth : hi-lo ≤ 2^k*2 := by simpa [Nat.pow_succ] using hw
    simp only [squareBisect]
    split
    · rename_i hb
      apply Nat.eq_sqrt.mpr
      exact ⟨hlo, lt_of_lt_of_le hhi (Nat.mul_le_mul hb hb)⟩
    · rename_i hb
      split
      · rename_i hmid
        apply ih _ _ hmid hhi
        omega
      · rename_i hmid
        apply ih _ _ hlo (by omega)
        omega

theorem squareRoot_eq (n : Nat) (hn : n < 2^32) :
    squareRoot n = Nat.sqrt n := by
  apply squareBisect_spec
  · simp
  · have hn' : n < n+1 := by omega
    have h1 : 1 ≤ n+1 := by omega
    exact lt_of_lt_of_le hn' (by simpa using Nat.mul_le_mul (Nat.le_refl (n+1)) h1)
  · omega

/-- Any candidate in the certified size band occurs in the finite sieve. -/
theorem rawSeeds_complete {m u d x y : Nat}
    (hd : d = m-1 ∨ d = 2*m-1)
    (hy : 0 < y)
    (hysq : y*y ≤ u*u*d/m)
    (hyMax : u*u*d/m < 2^32)
    (hxMax : x*x < 2^32)
    (hx : 0 < x)
    (hn : m*y*y = x*x+d) :
    ((x : Int),(y : Int),d) ∈ rawSeeds m u := by
  unfold rawSeeds
  apply List.mem_flatMap.mpr
  refine ⟨d, by rcases hd with rfl | rfl <;> simp, ?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨y, ?_, ?_⟩
  · rw [squareRoot_eq _ hyMax]
    rw [List.mem_range']
    exact ⟨y-1, by have h := Nat.le_sqrt.mpr hysq; omega, by omega⟩
  · simp only [hn, Nat.add_sub_cancel]
    rw [squareRoot_eq _ hxMax, Nat.sqrt_eq]
    have hxx : 0 < x*x := Nat.mul_pos hx hx
    have hgt : x*x+d > d := by omega
    simp [hgt]

theorem rawSeeds2 : rawSeeds 2 3 = [(1,1,1)] := by decide

theorem rawSeeds5 : rawSeeds 5 9 = [(1,1,4),(4,2,4),(11,5,4),(6,3,9)] := by decide

theorem rawSeeds13 :
    rawSeeds 13 649 =
      [(1,1,12),(14,4,12),(25,7,12),(155,43,12),(274,76,12),(1691,469,12),(90,25,25)] := by decide

def insertPair (z : Pair) : List Pair → List Pair
  | [] => [z]
  | a :: xs => if z.1 ≤ a.1 then z :: a :: xs else a :: insertPair z xs

def prepareSeeds (m : Nat) (u : Nat) (e : Pair) : List Pair :=
  ((rawSeeds m u).map fun (x,y,_) =>
    if x % (m : Int) = (m : Int)-1 then (x,y) else mul m (x,y) e)
    |>.foldl (fun xs z => insertPair z xs) []


private theorem mem_insertPair {a z : Pair} {s : List Pair} :
    a ∈ insertPair z s ↔ a = z ∨ a ∈ s := by
  induction s with
  | nil => simp [insertPair]
  | cons x s ih =>
    simp only [insertPair]
    split <;> simp [ih, or_assoc, or_left_comm]

private theorem mem_fold_insertPair {a : Pair} {s t : List Pair} :
    a ∈ s.foldl (fun xs z => insertPair z xs) t ↔ a ∈ s ∨ a ∈ t := by
  induction s generalizing t with
  | nil => simp
  | cons x s ih => simp [ih, mem_insertPair, or_assoc, or_left_comm]

/-- Every raw candidate is sent to the prepared table after its residue correction. -/
theorem prepareSeeds_mem {m u : Nat} {e : Pair} {x y : Int} {d : Nat}
    (h : (x,y,d) ∈ rawSeeds m u) :
    (if x % (m : Int) = (m : Int)-1 then (x,y) else mul m (x,y) e)
      ∈ prepareSeeds m u e := by
  unfold prepareSeeds
  apply mem_fold_insertPair.mpr
  left
  apply List.mem_map.mpr
  exact ⟨(x,y,d), h, rfl⟩

theorem prepared2 : prepareSeeds 2 3 eps2 = seed2 := by
  rw [prepareSeeds, rawSeeds2]
  decide
theorem prepared5 : prepareSeeds 5 9 (9,4) = seed5 := by
  rw [prepareSeeds, rawSeeds5]
  decide
theorem prepared13 : prepareSeeds 13 649 (649,180) = seed13 := by
  rw [prepareSeeds, rawSeeds13]
  decide

def hasSeedNorm (m : Nat) (x : Pair) : Bool :=
  x.1 > 0 && x.2 > 0 && x.1 % (m : Int) == (m : Int)-1 &&
    (norm m x == 1-(m : Int) || norm m x == 1-2*(m : Int))

def seedsGood (m : Nat) (e : Pair) (s : List Pair) : Bool :=
  let clean := s.all (hasSeedNorm m)
  match s with
  | [] => false
  | x :: t =>
    clean && ((List.zip s t).all fun (a,b) => a.1 < b.1 && a.2 < b.2)
    && (s.getLast?.getD x).1 < (mul m e x).1

theorem seedsGood2 : seedsGood 2 eps2 seed2 = true := by decide
theorem seedsGood5 : seedsGood 5 eps5 seed5 = true := by decide
theorem seedsGood13 : seedsGood 13 eps13 seed13 = true := by decide

/-- Index into interleaved Pell vectors, including negative indices for wrapped lags. -/
def vector (m : Nat) (e : Pair) (s : List Pair) (j : Int) : Pair :=
  let R : Int := s.length
  let q := j / R
  let a := s.getD (j % R).toNat (0,0)
  let u := if q < 0 then (e.1,-e.2) else e
  Nat.rec a (fun _ b => mul m u b) q.natAbs

def term (m : Nat) (e : Pair) (s : List Pair) (j : Nat) : Int :=
  ((vector m e s j).1 + 1) / (m : Int)

def difference (a : Nat → Int) (j : Nat) : Int := a (j+1) - a j

def seq2 := term 2 eps2 seed2
def seq5 := term 5 eps5 seed5
def seq13 := term 13 eps13 seed13


/-- Reduction of the integer-index vector evaluator at nonnegative indices. -/
theorem vector_nat (m : Nat) (e : Pair) (s : List Pair) (j : Nat) :
    vector m e s (Int.ofNat j) =
      Nat.rec (s.getD (j % s.length) (0,0)) (fun _ b => mul m e b) (j/s.length) := by
  dsimp only [vector]
  have hd : Int.ofNat j / (s.length : Int) = Int.ofNat (j/s.length) := rfl
  have hm : Int.ofNat j % (s.length : Int) = Int.ofNat (j%s.length) := rfl
  rw [hd,hm]
  have hn : ¬ Int.ofNat (j/s.length) < 0 := not_lt.mpr (Int.ofNat_nonneg _)
  rw [if_neg hn]
  rfl

theorem vector_shift (m : Nat) (e : Pair) (s : List Pair) (hr : 0 < s.length) (j : Nat) :
    vector m e s (Int.ofNat (j+s.length)) = mul m e (vector m e s (Int.ofNat j)) := by
  rw [vector_nat, vector_nat, Nat.add_mod_right, Nat.add_div_right _ hr]

private theorem mul_seed_congruent (m : Nat) (e z : Pair)
    (he : (m : Int) ∣ e.1-1) (hz : (m : Int) ∣ z.1+1) :
    (m : Int) ∣ (mul m e z).1+1 := by
  obtain ⟨a,ha⟩ := he
  obtain ⟨b,hb⟩ := hz
  have h1 : e.1 = (m : Int)*a+1 := by omega
  have h2 : z.1 = (m : Int)*b-1 := by omega
  use (m : Int)*a*b-a+b+e.2*z.2
  unfold mul
  rw [h1,h2]
  ring

theorem vector_congruent (m : Nat) (e : Pair) (s : List Pair) (hr : 0 < s.length)
    (he : (m : Int) ∣ e.1-1)
    (hs : ∀ i : Fin s.length, (m : Int) ∣ (s.getD i.val (0,0)).1+1) (j : Nat) :
    (m : Int) ∣ (vector m e s (Int.ofNat j)).1+1 := by
  rw [vector_nat]
  generalize j/s.length = k
  induction k with
  | zero =>
    exact hs ⟨j%s.length, Nat.mod_lt _ hr⟩
  | succ k ih =>
    exact mul_seed_congruent m e _ he ih

theorem term_x_relation (m : Nat) (e : Pair) (s : List Pair) (hr : 0 < s.length)
    (he : (m : Int) ∣ e.1-1)
    (hs : ∀ i : Fin s.length, (m : Int) ∣ (s.getD i.val (0,0)).1+1) (j : Nat) :
    (m : Int) * term m e s j = (vector m e s (Int.ofNat j)).1+1 := by
  exact Int.mul_ediv_cancel' (vector_congruent m e s hr he hs j)

private theorem pair_cayley (m : Nat) (e : Pair) (he : norm m e = 1) (z : Pair) :
    (mul m e (mul m e z)).1 = 2*e.1*(mul m e z).1-z.1 := by
  calc
    _ = 2*e.1*(mul m e z).1-z.1+(1-norm m e)*z.1 := by unfold mul norm; ring
    _ = _ := by rw [he]; ring

/-- The constant-affine two-step relation for a congruent unit and its seed table. -/
theorem term_stride (m : Nat) (hm : 0 < m) (e : Pair) (s : List Pair) (hr : 0 < s.length)
    (hunit : norm m e = 1) (he : (m : Int) ∣ e.1-1)
    (hs : ∀ i : Fin s.length, (m : Int) ∣ (s.getD i.val (0,0)).1+1)
    (b : Int) (hb : (m : Int)*b = 2-2*e.1) (j : Nat) :
    term m e s (j+2*s.length) = (2*e.1)*term m e s (j+s.length)-term m e s j+b := by
  have h0 := term_x_relation m e s hr he hs j
  have h1 := term_x_relation m e s hr he hs (j+s.length)
  have h2 := term_x_relation m e s hr he hs (j+2*s.length)
  have hIndex : j+2*s.length = (j+s.length)+s.length := by omega
  rw [hIndex, vector_shift m e s hr, vector_shift m e s hr] at h2
  rw [vector_shift m e s hr] at h1
  let z := vector m e s (Int.ofNat j)
  change (m : Int)*term m e s j = z.1+1 at h0
  change (m : Int)*term m e s (j+s.length) = (mul m e z).1+1 at h1
  change (m : Int)*term m e s (j+s.length+s.length) = (mul m e (mul m e z)).1+1 at h2
  have hmZ : (m : Int) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  apply mul_left_cancel₀ hmZ
  calc
    _ = (mul m e (mul m e z)).1+1 := by rw [hIndex,h2]
    _ = 2*e.1*((mul m e z).1+1)-(z.1+1)+(2-2*e.1) := by rw [pair_cayley m e hunit]; ring
    _ = (m : Int)*((2*e.1)*term m e s (j+s.length)-term m e s j+b) := by
      rw [← h1, ← h0, ← hb]
      ring

theorem seq2_shift (j : Nat) : seq2 (j+2) = 6*seq2 (j+1)-seq2 j-2 := by
  have h := term_stride 2 (by decide) eps2 seed2 (by decide)
    (by decide) (by decide) (by decide) (-2) (by decide) j
  simpa [seq2,eps2,seed2,sub_eq_add_neg] using h

theorem seq5_shift (j : Nat) : seq5 (j+8) = 322*seq5 (j+4)-seq5 j-64 := by
  have h := term_stride 5 (by decide) eps5 seed5 (by decide)
    (by decide) (by decide) (by decide) (-64) (by decide) j
  simpa [seq5,eps5,seed5,sub_eq_add_neg] using h

theorem seq13_shift (j : Nat) : seq13 (j+14) = 1684802*seq13 (j+7)-seq13 j-129600 := by
  have h := term_stride 13 (by decide) eps13 seed13 (by decide)
    (by decide) (by decide) (by decide) (-129600) (by decide) j
  simpa [seq13,eps13,seed13,sub_eq_add_neg] using h

def phaseRuleValid (m : Nat) (e : Pair) (s : List Pair)
      (phase : Nat) (coeffs : List (Nat × Int)) (b : Int) : Bool :=
  let a := vector m e s phase
  let z := coeffs.map (fun (lag,c) =>
    let w := vector m e s ((phase : Int) - lag)
    (c*w.1, c*w.2))
  a.1 == (z.map Prod.fst).sum && a.2 == (z.map Prod.snd).sum &&
    1-(coeffs.map Prod.snd).sum == (m : Int)*b

def rules2 : List (List (Nat × Int) × Int) := [([(1,6),(2,-1)],-2)]
def rules5 : List (List (Nat × Int) × Int) :=
  [ ([(1,6),(2,2),(3,-2)],-1), ([(1,7),(2,-1)],-1),
    ([(1,4),(3,-4),(4,1)],0),   ([(1,2),(2,-1)],0) ]
def rules13 : List (List (Nat × Int) × Int) :=
  [ ([(1,23),(2,-23),(3,1)],0),   ([(3,450),(4,-450),(7,1)],0),
    ([(1,2),(2,-1)],0),           ([(1,23),(3,-23),(4,1)],0),
    ([(1,4),(2,43),(4,-7)],-3),  ([(1,23),(2,-23),(3,1)],0),
    ([(1,4),(2,43),(3,-7)],-3) ]

def rulesValid (m : Nat) (e : Pair) (s : List Pair)
    (rules : List (List (Nat × Int) × Int)) : Bool :=
  List.all ((List.range s.length).zip rules)
    (fun (j,coeff,b) => phaseRuleValid m e s j coeff b)
  && rules.length == s.length

theorem rulesValid2 : rulesValid 2 eps2 seed2 rules2 = true := by decide
theorem rulesValid5 : rulesValid 5 eps5 seed5 rules5 = true := by decide
theorem rulesValid13 : rulesValid 13 eps13 seed13 rules13 = true := by decide

def minor (x y : Pair) : Int := x.1*y.2-x.2*y.1

def index (v : List Pair) : Nat :=
  ((v.flatMap fun p => v.map (fun q => (minor p q).natAbs))).foldl Nat.gcd 0

def phaseLags (m : Nat) (e : Pair) (s : List Pair) (j : Int) (L : Nat) : List Pair :=
  (List.range' 1 L).map (fun k : Nat => vector m e s (j-Int.ofNat k))

theorem phase2Index :
    index (phaseLags 2 eps2 seed2 0 1) = 0 ∧
    index (vector 2 eps2 seed2 0 :: phaseLags 2 eps2 seed2 0 1) = 2 := by decide
theorem phase5Index :
    index (phaseLags 5 eps5 seed5 2 3) = 6 ∧
    index (vector 5 eps5 seed5 2 :: phaseLags 5 eps5 seed5 2 3) = 3 := by decide
theorem phase13Index :
    index (phaseLags 13 eps13 seed13 1 6) = 2 ∧
    index (vector 13 eps13 seed13 1 :: phaseLags 13 eps13 seed13 1 6) = 1 := by decide


/-- Integer list representative of a finite Hankel matrix. -/
def hankel (a : Nat → Int) (n : Nat) : List (List Int) :=
  (List.range n).map fun i => (List.range n).map fun j => a (i+j)

def getEntry (M : List (List Int)) (i j : Nat) : Int :=
  (M.getD i []).getD j 0

def dotColumn (a : List Int) (M : List (List Int)) (j : Nat) : Int :=
  ((List.zip a M).map fun (x,b) => x * b.getD j 0).sum

/-- A direct check of a left inverse in Z/pZ. -/
def inverseOK (p : Int) (M C : List (List Int)) : Bool :=
  let n := M.length
  (List.range n).all fun i =>
    (List.range n).all fun j =>
      dotColumn (C.getD i []) M j % p == (if i = j then 1 else 0)

def swapRows (M : List (List Int)) (i j : Nat) : List (List Int) :=
  let a := M.getD i []
  let b := M.getD j []
  (M.set i b).set j a

/-- Determinant by Gaussian pivoting modulo p (p should be prime). -/
def detMod (p : Int) (mat : List (List Int)) : Int :=
  let n := mat.length
  let M := mat.map (fun r => r.map (fun z => z % p))
  let aux := fun ((M,d) : List (List Int) × Int) (k : Nat) =>
    let i? := (List.range' k (n-k)).find? (fun i => getEntry M i k != 0)
    match i? with
    | none => (M,0)
    | some i =>
      let M := swapRows M i k
      let a := M.getD k []
      let t := a.getD k 0
      let inv := (t ^ (p.toNat-2)) % p
      let d := (d * t * (if i=k then 1 else -1)) % p
      let M := (List.range' (k+1) (n-k-1)).foldl (fun M j =>
        let b := M.getD j []
        let c := ((b.getD k 0) * inv) % p
        M.set j (List.zipWith (fun x y => (x-c*y) % p) b a)) M
      (M,d)
  ((List.range n).foldl aux (M,1)).2

/-- The coordinate stack for phases in a fixed residue class modulo d. -/
def periodicMatrix (m : Nat) (e : Pair) (s : List Pair)
    (d r shift : Nat) : List (List Int) :=
  let n := 2*s.length/d
  (((List.range s.length).filter fun i => i%d == r).flatMap fun i =>
    let cols := (List.range' shift n).map fun k : Nat =>
      vector m e s (Int.ofNat i - Int.ofNat k)
    [cols.map Prod.fst, cols.map Prod.snd])

def periodicResidues (m : Nat) (e : Pair) (s : List Pair) (d : Nat) : List (List Int) :=
  (List.range d).map fun r =>
    [detMod 101 (periodicMatrix m e s d r 0), detMod 101 (periodicMatrix m e s d r 1)]

def invSeq2 : List (List Int) := [
    [42, 42, 67],
    [42, 85, 78],
    [67, 78, 6]
  ]

theorem invSeq2_ok : inverseOK 101 (hankel seq2 3) invSeq2 = true := by decide
theorem invSeq2_det : detMod 101 (hankel seq2 3) = 85 := by decide

def invDiff2 : List (List Int) := [
    [25, 61],
    [61, 13]
  ]

theorem invDiff2_ok : inverseOK 101 (hankel (difference seq2) 2) invDiff2 = true := by decide
theorem invDiff2_det : detMod 101 (hankel (difference seq2) 2) = 8 := by decide

theorem periodicResidues2_1 : periodicResidues 2 eps2 seed2 1 = [[2, 2]] := by decide

def invSeq5 : List (List Int) := [
    [13, 40, 44, 29, 96, 26, 41, 4, 81],
    [40, 4, 86, 11, 87, 15, 64, 64, 33],
    [44, 86, 11, 39, 63, 64, 64, 94, 40],
    [29, 11, 39, 91, 36, 64, 94, 97, 44],
    [96, 87, 63, 36, 12, 4, 25, 40, 5],
    [26, 15, 64, 64, 4, 14, 11, 86, 19],
    [41, 64, 64, 94, 25, 11, 86, 94, 26],
    [4, 64, 94, 97, 40, 86, 94, 86, 41],
    [81, 33, 40, 44, 5, 19, 26, 41, 85]
  ]

theorem invSeq5_ok : inverseOK 101 (hankel seq5 9) invSeq5 = true := by decide
theorem invSeq5_det : detMod 101 (hankel seq5 9) = 79 := by decide

def invDiff5 : List (List Int) := [
    [68, 61, 57, 72, 82, 75, 60, 97],
    [61, 57, 72, 61, 75, 60, 97, 33],
    [57, 72, 61, 22, 60, 97, 33, 40],
    [72, 61, 22, 32, 97, 33, 40, 44],
    [82, 75, 60, 97, 91, 29, 15, 4],
    [75, 60, 97, 33, 29, 15, 4, 19],
    [60, 97, 33, 40, 15, 4, 19, 26],
    [97, 33, 40, 44, 4, 19, 26, 41]
  ]

theorem invDiff5_ok : inverseOK 101 (hankel (difference seq5) 8) invDiff5 = true := by decide
theorem invDiff5_det : detMod 101 (hankel (difference seq5) 8) = 54 := by decide

theorem periodicResidues5_1 : periodicResidues 5 eps5 seed5 1 = [[87, 87]] := by decide
theorem periodicResidues5_2 : periodicResidues 5 eps5 seed5 2 = [[44, 44], [44, 44]] := by decide
theorem periodicResidues5_4 : periodicResidues 5 eps5 seed5 4 = [[6, 3], [6, 6], [3, 6], [3, 3]] := by decide

def invSeq13 : List (List Int) := [
    [60, 89, 30, 68, 46, 72, 83, 1, 71, 24, 96, 84, 85, 55, 39],
    [89, 42, 38, 79, 26, 11, 67, 22, 54, 72, 89, 1, 71, 25, 21],
    [30, 38, 79, 26, 11, 67, 73, 3, 72, 89, 1, 71, 25, 33, 89],
    [68, 79, 26, 11, 67, 73, 27, 48, 89, 1, 71, 25, 33, 59, 30],
    [46, 26, 11, 67, 73, 27, 62, 75, 1, 71, 25, 33, 59, 63, 68],
    [72, 11, 67, 73, 27, 62, 31, 45, 71, 25, 33, 59, 63, 22, 46],
    [83, 67, 73, 27, 62, 31, 42, 74, 25, 33, 59, 63, 22, 75, 72],
    [1, 22, 3, 48, 75, 45, 74, 79, 57, 60, 67, 76, 7, 46, 72],
    [71, 54, 72, 89, 1, 71, 25, 57, 36, 66, 72, 54, 13, 14, 12],
    [24, 72, 89, 1, 71, 25, 33, 60, 66, 72, 54, 13, 14, 42, 71],
    [96, 89, 1, 71, 25, 33, 59, 67, 72, 54, 13, 14, 42, 47, 24],
    [84, 1, 71, 25, 33, 59, 63, 76, 54, 13, 14, 42, 47, 29, 96],
    [85, 71, 25, 33, 59, 63, 22, 7, 13, 14, 42, 47, 29, 12, 84],
    [55, 25, 33, 59, 63, 22, 75, 46, 14, 42, 47, 29, 12, 100, 85],
    [39, 21, 89, 30, 68, 46, 72, 72, 12, 71, 24, 96, 84, 85, 94]
  ]

theorem invSeq13_ok : inverseOK 101 (hankel seq13 15) invSeq13 = true := by decide
theorem invSeq13_det : detMod 101 (hankel seq13 15) = 49 := by decide

def invDiff13 : List (List Int) := [
    [80, 12, 71, 33, 55, 29, 18, 89, 30, 77, 5, 17, 16, 46],
    [12, 71, 33, 55, 29, 18, 52, 30, 77, 5, 17, 16, 46, 21],
    [71, 33, 55, 29, 18, 52, 80, 77, 5, 17, 16, 46, 21, 89],
    [33, 55, 29, 18, 52, 80, 53, 5, 17, 16, 46, 21, 89, 30],
    [55, 29, 18, 52, 80, 53, 92, 17, 16, 46, 21, 89, 30, 68],
    [29, 18, 52, 80, 53, 92, 61, 16, 46, 21, 89, 30, 68, 46],
    [18, 52, 80, 53, 92, 61, 19, 46, 21, 89, 30, 68, 46, 72],
    [89, 30, 77, 5, 17, 16, 46, 71, 65, 29, 64, 93, 39, 26],
    [30, 77, 5, 17, 16, 46, 21, 65, 29, 64, 93, 39, 26, 12],
    [77, 5, 17, 16, 46, 21, 89, 29, 64, 93, 39, 26, 12, 71],
    [5, 17, 16, 46, 21, 89, 30, 64, 93, 39, 26, 12, 71, 24],
    [17, 16, 46, 21, 89, 30, 68, 93, 39, 26, 12, 71, 24, 96],
    [16, 46, 21, 89, 30, 68, 46, 39, 26, 12, 71, 24, 96, 84],
    [46, 21, 89, 30, 68, 46, 72, 26, 12, 71, 24, 96, 84, 85]
  ]

theorem invDiff13_ok : inverseOK 101 (hankel (difference seq13) 14) invDiff13 = true := by decide
theorem invDiff13_det : detMod 101 (hankel (difference seq13) 14) = 9 := by decide

theorem periodicResidues13_1 : periodicResidues 13 eps13 seed13 1 = [[32, 32]] := by decide
theorem periodicResidues13_7 : periodicResidues 13 eps13 seed13 7 = [[32, 10], [5, 32], [5, 5], [32, 5], [10, 32], [32, 10], [10, 32]] := by decide


/-- Interpret the recorded integer inverse entries in `ZMod 101`. -/
def modMatrix (n : Nat) (M : List (List Int)) : Matrix (Fin n) (Fin n) (ZMod 101) :=
  fun i j => (getEntry M i.val j.val : ZMod 101)

def modHankel (a : Nat → Int) (n : Nat) : Matrix (Fin n) (Fin n) (ZMod 101) :=
  fun i j => (a (i.val+j.val) : ZMod 101)

theorem invSeq2_matrix :
    modMatrix 3 invSeq2 * modHankel seq2 3 = 1 := by
  ext i j
  exact (show ∀ i j : Fin 3,
    (modMatrix 3 invSeq2 * modHankel seq2 3) i j =
      (1 : Matrix (Fin 3) (Fin 3) (ZMod 101)) i j from by decide) i j

theorem invDiff2_matrix :
    modMatrix 2 invDiff2 * modHankel (difference seq2) 2 = 1 := by
  ext i j
  exact (show ∀ i j : Fin 2,
    (modMatrix 2 invDiff2 * modHankel (difference seq2) 2) i j =
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 101)) i j from by decide) i j

theorem invSeq5_matrix :
    modMatrix 9 invSeq5 * modHankel seq5 9 = 1 := by
  ext i j
  exact (show ∀ i j : Fin 9,
    (modMatrix 9 invSeq5 * modHankel seq5 9) i j =
      (1 : Matrix (Fin 9) (Fin 9) (ZMod 101)) i j from by decide) i j

theorem invDiff5_matrix :
    modMatrix 8 invDiff5 * modHankel (difference seq5) 8 = 1 := by
  ext i j
  exact (show ∀ i j : Fin 8,
    (modMatrix 8 invDiff5 * modHankel (difference seq5) 8) i j =
      (1 : Matrix (Fin 8) (Fin 8) (ZMod 101)) i j from by decide) i j

theorem invSeq13_matrix :
    modMatrix 15 invSeq13 * modHankel seq13 15 = 1 := by
  ext i j
  exact (show ∀ i j : Fin 15,
    (modMatrix 15 invSeq13 * modHankel seq13 15) i j =
      (1 : Matrix (Fin 15) (Fin 15) (ZMod 101)) i j from by decide) i j

theorem invDiff13_matrix :
    modMatrix 14 invDiff13 * modHankel (difference seq13) 14 = 1 := by
  ext i j
  exact (show ∀ i j : Fin 14,
    (modMatrix 14 invDiff13 * modHankel (difference seq13) 14) i j =
      (1 : Matrix (Fin 14) (Fin 14) (ZMod 101)) i j from by decide) i j

end Cert
end A081097

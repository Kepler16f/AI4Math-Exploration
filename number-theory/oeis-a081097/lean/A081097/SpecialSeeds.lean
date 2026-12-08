import A081097.Orbits
import A081097.Certificates

namespace A081097.SpecialSeeds

open A081097.Orbits

def pair (a : Coord) : Cert.Pair := (a.x,a.y)
def coord (a : Cert.Pair) : Coord := ⟨a.1,a.2⟩

theorem seed_iff_first_positive {m : Nat} {u a : Coord}
    (hm : 2 ≤ m) (hu : unitCongr m u) (he : 1 < emb m u) :
    Seed m u a ↔ admissible m a ∧ 0 < a.x ∧ (mul m (star u) a).x ≤ 0 := by
  have he0 : 0 < emb m u := by linarith
  have hinv := emb_star_inv hu.1 he0
  have hi0 := emb_star_pos hu.1 he0
  constructor
  · intro H
    refine ⟨H.1, (cutoff_iff hm H.1).mp H.2.1, ?_⟩
    have hA := mul_preserves (unitCongr_star hu) hi0 H.1
    have hle : emb m (mul m (star u) a) ≤ cutoff m := by
      rw [emb_mul,hinv, ← div_eq_inv_mul]
      exact (div_le_iff₀ he0).mpr H.2.2
    exact le_of_not_gt (fun h => (not_lt_of_ge hle) ((cutoff_iff hm hA).mpr h))
  · rintro ⟨ha,hx,hinvx⟩
    refine ⟨ha,(cutoff_iff hm ha).mpr hx,?_⟩
    have hA := mul_preserves (unitCongr_star hu) hi0 ha
    have hh : emb m (mul m (star u) a) ≤ cutoff m := by
      exact le_of_not_gt (fun h => (not_lt_of_ge hinvx) ((cutoff_iff hm hA).mp h))
    rw [emb_mul,hinv,← div_eq_inv_mul] at hh
    exact (div_le_iff₀ he0).mp hh

/-- The norm and positivity hypotheses put a first-positive representative
in the exact arithmetic seed sieve whenever the arithmetic band is small. -/
theorem mem_raw_of_first_positive {m u v d : Nat} {a : Coord}
    (hm : 0 < m) (hu : 0 < u)
    (hd : d = m-1 ∨ d = 2*m-1) (hBand : u*u*d < 2^32)
    (hunit : norm m ⟨u,v⟩ = 1)
    (hn : norm m a = -(d : Int)) (hx : 0 < a.x) (hy : 0 < a.y)
    (hInv : (mul m (star ⟨u,v⟩) a).x ≤ 0) :
    (a.x,a.y,d) ∈ Cert.rawSeeds m u := by
  have hb := Cert.short_seed_bound m ((u : Int),(v : Int)) (a.x,a.y) (d : Int)
    (by change (0:Int) < (u:Int); exact_mod_cast hu) (by positivity) hx hy
    (by simpa [Cert.norm,norm,pow_two,_root_.mul_assoc] using hunit)
    (by simpa [Cert.norm,norm,pow_two,_root_.mul_assoc] using hn) hInv
  have hxC : (a.x.toNat : Int) = a.x := Int.toNat_of_nonneg hx.le
  have hyC : (a.y.toNat : Int) = a.y := Int.toNat_of_nonneg hy.le
  rw [← hxC,← hyC]
  apply Cert.rawSeeds_complete hd
  · omega
  · apply (Nat.le_div_iff_mul_le hm).mpr
    have H : (m : Int)*(a.y : Int)^2 ≤ (u : Int)^2*(d : Int) := hb
    rw [← hyC] at H
    have H' : (a.y.toNat*a.y.toNat*m : Nat) ≤ u*u*d := by
      exact_mod_cast (by push_cast; simpa [pow_two,_root_.mul_comm,mul_left_comm,_root_.mul_assoc] using H :
        ((a.y.toNat*a.y.toNat*m : Nat) : Int) ≤ ((u*u*d : Nat) : Int))
    exact H'
  · exact lt_of_le_of_lt (Nat.div_le_self _ _) hBand
  · have hn' : a.x^2 - (m : Int)*a.y^2 = -(d : Int) := hn
    have hle : a.x^2 ≤ (u : Int)^2*(d : Int) := by nlinarith [show (0 : Int) ≤ d by positivity]
    rw [← hxC] at hle
    have hle' : a.x.toNat*a.x.toNat ≤ u*u*d := by
      exact_mod_cast (by push_cast; simpa [pow_two] using hle :
        ((a.x.toNat*a.x.toNat : Nat) : Int) ≤ ((u*u*d : Nat) : Int))
    exact lt_of_le_of_lt hle' hBand
  · omega
  · have H : (m : Int)*a.y^2 = a.x^2+(d : Int) := by
      change a.x^2-(m : Int)*a.y^2 = -(d : Int) at hn
      linarith only [hn]
    rw [← hxC,← hyC] at H
    exact_mod_cast (by push_cast; simpa [pow_two,_root_.mul_assoc] using H :
      ((m*a.y.toNat*a.y.toNat : Nat) : Int) = ((a.x.toNat*a.x.toNat+d : Nat) : Int))

def unit2 : Coord := ⟨3,2⟩

theorem unit2_valid : unitCongr 2 unit2 := ⟨by decide, ⟨1,by decide⟩⟩

theorem unit2_gt : 1 < emb 2 unit2 := by
  change (1:Real) < 3 + Real.sqrt (2:Real)*2
  have h : 0 ≤ Real.sqrt (2 : Real) := Real.sqrt_nonneg _
  linarith

theorem seed2_iff (a : Coord) : Seed 2 unit2 a ↔ a = ⟨1,1⟩ := by
  rw [seed_iff_first_positive (by decide) unit2_valid unit2_gt]
  constructor
  · rintro ⟨ha,hx,hi⟩
    have hy := coord_y_pos (by decide : 2 ≤ 2) ha hx
    rcases ha.1 with h1|h2
    · have hMem := mem_raw_of_first_positive (m := 2) (u := 3) (v := 2) (d := 1)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by simpa using h1) hx hy hi
      rw [Cert.rawSeeds2] at hMem
      have h : a.x = 1 ∧ a.y = 1 := by simpa using hMem
      cases a
      simpa using h
    · have hMem := mem_raw_of_first_positive (m := 2) (u := 3) (v := 2) (d := 3)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by simpa using h2) hx hy hi
      rw [Cert.rawSeeds2] at hMem
      simp at hMem
  · rintro rfl
    refine ⟨⟨Or.inl (by decide),⟨1,by decide⟩,?_⟩,by decide,by decide⟩
    norm_num [emb]
    positivity


/-- For the squared admissible unit, both the raw short seed and its first
translate are tested for the required residue. -/
def liftedRaw (m u v : Nat) : List Cert.Pair :=
  ((Cert.rawSeeds m u).flatMap fun (x,y,_) => [(x,y),Cert.mul m (u,v) (x,y)])
    |>.filter (fun z => z.1 % (m : Int) == (m : Int)-1)

theorem congr_emod {m : Nat} {a : Coord} (hm : 2 ≤ m) (h : congr m a) :
    a.x % (m : Int) = (m : Int)-1 := by
  obtain ⟨k,hk⟩ := h
  rw [hk, show (m : Int)*k-1 = (m : Int)-1 + (m : Int)*(k-1) by ring,
    Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem star_square (m : Nat) (u : Coord) :
    star (mul m u u) = mul m (star u) (star u) := by
  cases u
  simp only [Orbits.star,Orbits.mul]
  congr 1 <;> ring

theorem seed_in_liftedRaw {m u v : Nat} {a : Coord} (hm : 2 ≤ m) (hu : 0 < u)
    (hband₁ : u*u*(m-1) < 2^32) (hband₂ : u*u*(2*m-1) < 2^32)
    (hsmall : norm m ⟨u,v⟩ = 1)
    (hU : unitCongr m (mul m ⟨u,v⟩ ⟨u,v⟩))
    (he : 1 < emb m (mul m ⟨u,v⟩ ⟨u,v⟩))
    (hs : Seed m (mul m ⟨u,v⟩ ⟨u,v⟩) a) :
    pair a ∈ liftedRaw m u v := by
  obtain ⟨ha,hx,hi⟩ := (seed_iff_first_positive hm hU he).mp hs
  have hy := coord_y_pos hm ha hx
  obtain ⟨d,hd,hN⟩ : ∃ d : Nat, (d = m-1 ∨ d = 2*m-1) ∧ norm m a = -(d : Int) := by
    rcases ha.1 with h | h
    · refine ⟨m-1, Or.inl rfl,?_⟩
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one,h]
      ring
    · refine ⟨2*m-1, Or.inr rfl,?_⟩
      rw [Nat.cast_sub (by omega : 1 ≤ 2*m),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,h]
      ring
  have hb : u*u*d < 2^32 := by rcases hd with rfl | rfl <;> assumption
  let U : Coord := ⟨u,v⟩
  let b := mul m (star U) a
  have hUNorm : norm m U = 1 := hsmall
  have hBack : mul m U b = a := by
    unfold b
    rw [← mul_assoc, mul_star,hUNorm,one_mul]
  have hNb : norm m b = -(d : Int) := by
    unfold b
    rw [norm_mul,norm_star,hUNorm,hN,_root_.one_mul]
  have hIbb : (mul m (star U) b).x ≤ 0 := by
    change (mul m (star (mul m U U)) a).x ≤ 0 at hi
    rw [star_square,mul_assoc] at hi
    exact hi
  apply List.mem_filter.mpr
  refine ⟨?_, by simpa [pair] using congr_emod hm ha.2.1⟩
  apply List.mem_flatMap.mpr
  by_cases hxb : 0 < b.x
  · have hyb : 0 < b.y := Cert.inv_y_pos m ((u : Int),(v : Int)) (pair a) (d : Int)
      (by change (0:Int) < (u:Int); exact_mod_cast hu) (by positivity) hx hy
      (by rcases hd with rfl | rfl <;> omega)
      (by simpa [Cert.norm,norm,pow_two,_root_.mul_assoc] using hsmall)
      (by simpa [Cert.norm,norm,pow_two,pair,_root_.mul_assoc] using hN)
    have hRaw := mem_raw_of_first_positive (m := m) (u := u) (v := v) (d := d)
      (by omega) hu hd hb hsmall hNb hxb hyb hIbb
    refine ⟨(b.x,b.y,d),hRaw,?_⟩
    have hpair : Cert.mul m ((u : Int),(v : Int)) (b.x,b.y) = pair a := congrArg pair hBack
    have hcomm : Cert.mul m (b.x,b.y) ((u : Int),(v : Int)) =
        Cert.mul m ((u : Int),(v : Int)) (b.x,b.y) := by unfold Cert.mul; congr 1 <;> ring
    simp [hcomm,hpair]
  · have hRaw := mem_raw_of_first_positive (m := m) (u := u) (v := v) (d := d)
      (by omega) hu hd hb hsmall hN hx hy (by exact le_of_not_gt hxb)
    exact ⟨(a.x,a.y,d),hRaw,by simp [pair]⟩

def unit5 : Coord := ⟨161,72⟩
def unit13 : Coord := ⟨842401,233640⟩

theorem unit5_valid : unitCongr 5 unit5 := ⟨by decide,⟨32,by decide⟩⟩
theorem unit13_valid : unitCongr 13 unit13 := ⟨by decide,⟨64800,by decide⟩⟩
theorem unit5_gt : 1 < emb 5 unit5 := by
  change (1:Real) < 161 + Real.sqrt (5:Real)*72
  have h : 0 ≤ Real.sqrt (5 : Real) := Real.sqrt_nonneg _
  linarith
theorem unit13_gt : 1 < emb 13 unit13 := by
  change (1:Real) < 842401 + Real.sqrt (13:Real)*233640
  have h : 0 ≤ Real.sqrt (13 : Real) := Real.sqrt_nonneg _
  linarith

theorem liftedRaw5 : liftedRaw 5 9 4 = [(29,13),(4,2),(199,89),(114,51)] := by
  rw [liftedRaw,Cert.rawSeeds5]
  decide

theorem liftedRaw13 : liftedRaw 13 649 180 =
    [(2989,829),(18446,5116),(25,7),(155,43),(355666,98644),(2194919,608761),(90,25)] := by
  rw [liftedRaw,Cert.rawSeeds13]
  decide

theorem seed5_complete (a : Coord) (h : Seed 5 unit5 a) : pair a ∈ Cert.seed5 := by
  have hh : unit5 = mul 5 ⟨9,4⟩ ⟨9,4⟩ := by decide
  have H := seed_in_liftedRaw (m := 5) (u := 9) (v := 4) (by decide) (by decide)
    (by decide) (by decide) (by decide) (hh ▸ unit5_valid) (hh ▸ unit5_gt) (hh ▸ h)
  simpa only [liftedRaw5, Cert.seed5,List.mem_cons,List.not_mem_nil,or_false,
    or_comm,or_left_comm,or_assoc] using H

theorem seed13_complete (a : Coord) (h : Seed 13 unit13 a) : pair a ∈ Cert.seed13 := by
  have hh : unit13 = mul 13 ⟨649,180⟩ ⟨649,180⟩ := by decide
  have H := seed_in_liftedRaw (m := 13) (u := 649) (v := 180) (by decide) (by decide)
    (by decide) (by decide) (by decide) (hh ▸ unit13_valid) (hh ▸ unit13_gt) (hh ▸ h)
  simpa only [liftedRaw13, Cert.seed13,List.mem_cons,List.not_mem_nil,or_false,
    or_comm,or_left_comm,or_assoc] using H


def arithmeticSeed (m : Nat) (e a : Cert.Pair) : Bool :=
  Cert.hasSeedNorm m a && (Cert.mul m (e.1,-e.2) a).1 ≤ 0

theorem arithmeticSeed_sound {m : Nat} {u a : Coord}
    (hm : 2 ≤ m) (hu : unitCongr m u) (he : 1 < emb m u)
    (H : arithmeticSeed m (pair u) (pair a) = true) : Seed m u a := by
  rw [seed_iff_first_positive hm hu he]
  change (Cert.hasSeedNorm m (pair a) && decide ((mul m (star u) a).x ≤ 0)) = true at H
  obtain ⟨Hi,Hi'⟩ := Bool.and_eq_true_iff.mp H
  change (decide (0 < a.x) && decide (0 < a.y) &&
      (a.x % (m : Int) == (m : Int)-1) &&
      (Cert.norm m (pair a) == 1-(m:Int) || Cert.norm m (pair a) == 1-2*(m:Int))) = true at Hi
  obtain ⟨Hi₁,HiNorm⟩ := Bool.and_eq_true_iff.mp Hi
  obtain ⟨Hi₂,hmod⟩ := Bool.and_eq_true_iff.mp Hi₁
  obtain ⟨hX,hY⟩ := Bool.and_eq_true_iff.mp Hi₂
  have hx : 0 < a.x := of_decide_eq_true hX
  have hy : 0 < a.y := of_decide_eq_true hY
  have hM : a.x % (m:Int) = (m:Int)-1 := beq_iff_eq.mp hmod
  have hN : negNorm m a := by
    obtain h|h := Bool.or_eq_true_iff.mp HiNorm
    · left
      simpa [Cert.norm,norm,pair,pow_two,_root_.mul_assoc] using beq_iff_eq.mp h
    · right
      simpa [Cert.norm,norm,pair,pow_two,_root_.mul_assoc] using beq_iff_eq.mp h
  refine ⟨⟨hN,?_,?_⟩, hx, of_decide_eq_true Hi'⟩
  · have h := Int.emod_add_ediv a.x (m:Int)
    rw [hM] at h
    refine ⟨a.x / (m:Int) + 1,?_⟩
    rw [mul_add,_root_.mul_one]
    linarith
  · have hxR : (0 : Real) < a.x := by exact_mod_cast hx
    have hyR : (0 : Real) < a.y := by exact_mod_cast hy
    unfold emb
    positivity

theorem arithmeticSeeds5 :
    Cert.seed5.all (arithmeticSeed 5 (pair unit5)) = true := by decide

theorem arithmeticSeeds13 :
    Cert.seed13.all (arithmeticSeed 13 (pair unit13)) = true := by decide

theorem seed5_iff (a : Coord) : Seed 5 unit5 a ↔ pair a ∈ Cert.seed5 := by
  constructor
  · exact seed5_complete a
  · intro H
    apply arithmeticSeed_sound (by decide) unit5_valid unit5_gt
    exact List.all_eq_true.mp arithmeticSeeds5 (pair a) H

theorem seed13_iff (a : Coord) : Seed 13 unit13 a ↔ pair a ∈ Cert.seed13 := by
  constructor
  · exact seed13_complete a
  · intro H
    apply arithmeticSeed_sound (by decide) unit13_valid unit13_gt
    exact List.all_eq_true.mp arithmeticSeeds13 (pair a) H

theorem seed2_sorted :
    ∀ i j : Fin Cert.seed2.length, i < j →
      (Cert.seed2.getD i.val (0,0)).1 < (Cert.seed2.getD j.val (0,0)).1 := by decide

theorem seed5_sorted :
    ∀ i j : Fin Cert.seed5.length, i < j →
      (Cert.seed5.getD i.val (0,0)).1 < (Cert.seed5.getD j.val (0,0)).1 := by decide

theorem seed13_sorted :
    ∀ i j : Fin Cert.seed13.length, i < j →
      (Cert.seed13.getD i.val (0,0)).1 < (Cert.seed13.getD j.val (0,0)).1 := by decide

end A081097.SpecialSeeds

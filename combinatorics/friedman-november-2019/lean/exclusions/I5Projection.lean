import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Range
import Std.Tactic

namespace FriedmanI5

abbrev Cell := Nat × Nat

structure Bar where
  x : Nat
  y : Nat
  v : Bool
  deriving DecidableEq

def Bar.at (b : Bar) (i : Nat) : Cell :=
  if b.v then (b.x,b.y+i) else (b.x+i,b.y)

def Bar.cells (b : Bar) : Finset Cell :=
  (Finset.range 5).image b.at

def inside (w h : Nat) (p : Cell) : Prop := p.1 < w ∧ p.2 < h
instance (w h : Nat) (p : Cell) : Decidable (inside w h p) := by unfold inside; infer_instance

def adjacency (p q : Cell) : Prop :=
  (p.1 = q.1 ∧ (p.2+1 = q.2 ∨ q.2+1 = p.2)) ∨
  (p.2 = q.2 ∧ (p.1+1 = q.1 ∨ q.1+1 = p.1))
instance (p q : Cell) : Decidable (adjacency p q) := by unfold adjacency; infer_instance

def touches (a b : Bar) : Prop :=
  a ≠ b ∧ ∃ p ∈ a.cells, ∃ q ∈ b.cells, adjacency p q
instance (a b : Bar) : Decidable (touches a b) := by unfold touches; infer_instance

def degree (D : Finset Bar) (b : Bar) : Nat := (D.filter (touches b)).card

structure ValidTiling (w h : Nat) (D : Finset Bar) : Prop where
  fits : ∀ b ∈ D, ∀ p ∈ b.cells, inside w h p
  covers : ∀ p, inside w h p → ∃ b ∈ D, p ∈ b.cells
  unique : ∀ b ∈ D, ∀ c ∈ D, ∀ p ∈ b.cells, p ∈ c.cells → b = c
  degreeRange : ∀ b ∈ D, 3 ≤ degree D b ∧ degree D b ≤ 4

def around (p : Cell) : Finset Cell :=
  {(p.1+1,p.2),(p.1-1,p.2),(p.1,p.2+1),(p.1,p.2-1)}

def halo (w h : Nat) (b : Bar) : Finset Cell :=
  (b.cells.biUnion around).filter (fun q =>
    inside w h q ∧ ∃ p ∈ b.cells, adjacency p q)

def known (S : Finset Bar) (p : Cell) : Prop := ∃ b ∈ S, p ∈ b.cells
instance (S : Finset Bar) (p : Cell) : Decidable (known S p) := by
  unfold known; infer_instance

def okay (w h : Nat) (S : Finset Bar) (b : Bar) : Bool :=
  decide (degree S b ≤ 4 ∧ ((∀ p ∈ halo w h b, known S p) → 3 ≤ degree S b))

def options (p : Cell) : List Bar :=
  (List.range 5).flatMap (fun i =>
    (if i ≤ p.1 then [⟨p.1-i,p.2,false⟩] else []) ++
    (if i ≤ p.2 then [⟨p.1,p.2-i,true⟩] else []))

def search (w h : Nat) : List Cell → Finset Bar → Bool
  | [], _ => true
  | p::ps, S =>
    if known S p then search w h ps S else
    (options p).any fun a =>
      if p ∈ a.cells ∧ (∀ q ∈ a.cells, inside w h q) ∧
         (∀ q ∈ a.cells, q ∉ S.biUnion Bar.cells) then
        let S' := insert a S
        (decide (∀ b ∈ S', okay w h S' b = true)) && search w h ps S'
      else false

def window (w h : Nat) : List Cell :=
  (List.range (min h 7)).flatMap (fun y =>
    (List.range (min w 7)).map (fun x => (x,y)))

theorem option_complete {p : Cell} {a : Bar} (hp : p ∈ a.cells) :
    a ∈ options p := by
  obtain ⟨i,hi,hp⟩ := Finset.mem_image.mp hp
  have hi' := Finset.mem_range.mp hi
  subst p
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi', ?_⟩
  cases av : a.v <;> cases a <;> simp_all [Bar.at]

theorem adj_mem_around {p q : Cell} (hpq : adjacency p q) : q ∈ around p := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  simp only [adjacency, Prod.fst, Prod.snd] at hpq
  rcases hpq with ⟨hx,hy|hy⟩ | ⟨hy,hx|hx⟩
  · simp [around, ← hx, ← hy]
  · have hy' : v = y-1 := by omega
    simp [around, ← hx, hy']
  · simp [around, ← hx, ← hy]
  · have hx' : u = x-1 := by omega
    simp [around, hx', ← hy]

theorem option_fits {w h : Nat} {D : Finset Bar} {a : Bar} {p : Cell}
    (T : ValidTiling w h D) (ha : a ∈ D) (hp : p ∈ a.cells)
    (hP : inside 7 7 p) : ∀ q ∈ a.cells, inside (min w 12) (min h 12) q := by
  intro q hq
  have hb := T.fits a ha q hq
  obtain ⟨i,hi,hpi⟩ := Finset.mem_image.mp hp
  obtain ⟨j,hj,hqj⟩ := Finset.mem_image.mp hq
  have hif := Finset.mem_range.mp hi
  have hjf := Finset.mem_range.mp hj
  subst p
  subst q
  cases av : a.v <;> simp [Bar.at, av, inside, Nat.lt_min] at *
  all_goals omega

theorem halo_visible {w h : Nat} {b : Bar} {p q r : Cell}
    (hp : p ∈ b.cells) (hP : inside 7 7 p)
    (hq : q ∈ b.cells) (hr : inside w h r) (hadj : adjacency q r) :
    r ∈ halo (min w 12) (min h 12) b := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨q,hq,adj_mem_around hadj⟩,
    ?_, q,hq,hadj⟩
  obtain ⟨i,hi,hpi⟩ := Finset.mem_image.mp hp
  obtain ⟨j,hj,hqj⟩ := Finset.mem_image.mp hq
  have hif := Finset.mem_range.mp hi
  have hjf := Finset.mem_range.mp hj
  subst p
  subst q
  cases bv : b.v <;> simp [Bar.at,bv,inside,adjacency,Nat.lt_min] at *
  all_goals omega

theorem contact_in_selected {w h : Nat} {D S : Finset Bar}
    {b c : Bar} {p : Cell}
    (T : ValidTiling w h D) (hSD : S ⊆ D)
    (hc : c ∈ D) (hp : p ∈ b.cells) (hP : inside 7 7 p)
    (hFull : ∀ r ∈ halo (min w 12) (min h 12) b, known S r)
    (hcontact : touches b c) : c ∈ S := by
  obtain ⟨_,q,hq,r,hr,hqr⟩ := hcontact
  have hv := halo_visible hp hP hq (T.fits c hc r hr) hqr
  obtain ⟨d,hd,hdr⟩ := hFull r hv
  have he := T.unique c hc d (hSD hd) r hr hdr
  simpa [he] using hd

theorem admissible_of_projected {w h : Nat} {D S : Finset Bar} {b : Bar}
    (T : ValidTiling w h D) (hSD : S ⊆ D)
    (hb : b ∈ S) (hP : ∃ p ∈ b.cells, inside 7 7 p) :
    okay (min w 12) (min h 12) S b = true := by
  have hdegree := T.degreeRange b (hSD hb)
  obtain ⟨p,hp,hs⟩ := hP
  have hmono : S.filter (touches b) ⊆ D.filter (touches b) := by
    intro c hc
    exact Finset.mem_filter.mpr ⟨hSD (Finset.mem_filter.mp hc).1,(Finset.mem_filter.mp hc).2⟩
  have hcard := Finset.card_le_card hmono
  simp only [okay, decide_eq_true_eq]
  refine ⟨Nat.le_trans hcard hdegree.2, ?_⟩
  intro hfull
  have hrev : D.filter (touches b) ⊆ S.filter (touches b) := by
    intro c hc
    obtain ⟨hc,ht⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨contact_in_selected T hSD hc hp hs hfull ht,ht⟩
  exact Nat.le_trans hdegree.1 (Finset.card_le_card hrev)

theorem projected_search (w h : Nat) (D : Finset Bar) (T : ValidTiling w h D)
    (ps : List Cell) (S : Finset Bar) (hSD : S ⊆ D)
    (hS : ∀ b ∈ S, ∃ p ∈ b.cells, inside 7 7 p)
    (hps : ∀ p ∈ ps, inside w h p ∧ inside 7 7 p) :
    search (min w 12) (min h 12) ps S = true := by
  induction ps generalizing S with
  | nil => rfl
  | cons p ps IH =>
    have hP := hps p (by simp)
    have hps' : ∀ q ∈ ps, inside w h q ∧ inside 7 7 q := by
      intro q hq; exact hps q (List.mem_cons_of_mem p hq)
    by_cases hx : known S p
    · simp only [search, if_pos hx]
      exact IH S hSD hS hps'
    · obtain ⟨a,ha,hpa⟩ := T.covers p hP.1
      have hopts := option_complete hpa
      have hfit := option_fits T ha hpa hP.2
      have hdisj : (∀ q ∈ a.cells, q ∉ S.biUnion Bar.cells) := by
        intro q hqa hqS
        obtain ⟨b,hb,hqb⟩ := Finset.mem_biUnion.mp hqS
        have he := T.unique a ha b (hSD hb) q hqa hqb
        exact hx ⟨b,hb,he ▸ hpa⟩
      have hs' : insert a S ⊆ D := Finset.insert_subset_iff.mpr ⟨ha,hSD⟩
      have hP' : ∀ b ∈ insert a S, ∃ q ∈ b.cells, inside 7 7 q := by
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl|hb
        · exact ⟨p,hpa,hP.2⟩
        · exact hS b hb
      simp only [search, if_neg hx]
      apply List.any_eq_true.mpr
      refine ⟨a,hopts,?_⟩
      simp only [if_pos (show p ∈ a.cells ∧ (∀ q ∈ a.cells,
          inside (min w 12) (min h 12) q) ∧
          (∀ q ∈ a.cells, q ∉ S.biUnion Bar.cells) from ⟨hpa,hfit,hdisj⟩),
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun b hb => admissible_of_projected T hs' hb (hP' b hb),
        IH (insert a S) hs' hP' hps'⟩

theorem window_inside {w h : Nat} {p : Cell}
    (hp : p ∈ window (min w 12) (min h 12)) :
    inside w h p ∧ inside 7 7 p := by
  obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp hp
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  have hh := List.mem_range.mp hy
  have hw := List.mem_range.mp hx
  simp [inside,Nat.lt_min] at *
  omega

theorem no_I5_34_of_finite_check
    (finite_check : ∀ w h : Fin 12,
      search (w.val+1) (h.val+1) (window (w.val+1) (h.val+1)) ∅ = false)
    {w h : Nat} (hw : 0 < w) (hh : 0 < h)
    (D : Finset Bar) : ¬ ValidTiling w h D := by
  intro T
  let u : Fin 12 := ⟨min w 12-1, by omega⟩
  let v : Fin 12 := ⟨min h 12-1, by omega⟩
  have he₁ : u.val+1 = min w 12 := by simp [u]; omega
  have he₂ : v.val+1 = min h 12 := by simp [v]; omega
  have hfalse := finite_check u v
  rw [he₁,he₂] at hfalse
  have htrue := projected_search w h D T (window (min w 12) (min h 12)) ∅
    (by simp) (by simp) (fun _ h => window_inside h)
  exact Bool.false_ne_true (hfalse.symm.trans htrue)

#print axioms FriedmanI5.projected_search
#print axioms FriedmanI5.no_I5_34_of_finite_check

end FriedmanI5

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Nodup
import Mathlib.Tactic

namespace Friedman17.Witness

abbrev Point := ℤ × ℤ
abbrev Shape := Finset Point

def shift (t p : Point) : Point := (t.1+p.1,t.2+p.2)
def delta (p q : Point) : Point := (p.1-q.1,p.2-q.2)

def Adj (p q : Point) : Prop :=
    (p.1 = q.1 ∧ (p.2 = q.2 + 1 ∨ q.2 = p.2 + 1)) ∨
    (p.2 = q.2 ∧ (p.1 = q.1 + 1 ∨ q.1 = p.1 + 1))

instance (p q : Point) : Decidable (Adj p q) := by unfold Adj; infer_instance

/-- Edge-connected finite shapes, specified by adjoining one adjacent cell.
This is the usual connected vertex-set definition via a spanning-tree order. -/
inductive Connected : Shape → Prop
  | single (p : Point) : Connected {p}
  | add {s : Shape} {p : Point} (hs : Connected s) (hp : p ∉ s)
      (ha : ∃ q ∈ s, Adj p q) : Connected (insert p s)

theorem connected_nonempty {s : Shape} (hs : Connected s) : s.Nonempty := by
  cases hs with
  | single p => exact ⟨p, by simp⟩
  | @add s p hs hp ha => exact ⟨p, by simp⟩

abbrev Orient := Bool × Bool × Bool

def unitO : Orient := (false,false,false)

def diag (b : Bool) (x : ℤ) : ℤ := if b then -x else x

def rot (a : Orient) (p : Point) : Point :=
  if a.1 then (diag a.2.1 p.2, diag a.2.2 p.1)
  else (diag a.2.1 p.1, diag a.2.2 p.2)

def compO (a b : Orient) : Orient :=
  (Bool.xor a.1 b.1, Bool.xor a.2.1 (if a.1 then b.2.2 else b.2.1),
    Bool.xor a.2.2 (if a.1 then b.2.1 else b.2.2))

def invO (a : Orient) : Orient :=
  if a.1 then (true,a.2.2,a.2.1) else a

@[simp] theorem rot_unit (p : Point) : rot unitO p = p := by cases p; rfl

theorem rot_comp (a b : Orient) (p : Point) :
    rot a (rot b p) = rot (compO a b) p := by
  rcases a with ⟨i,j,k⟩
  rcases b with ⟨l,m,n⟩
  cases i <;> cases j <;> cases k <;> cases l <;> cases m <;> cases n <;>
    simp [rot, compO, diag]

@[simp] theorem comp_inv (a : Orient) : compO (invO a) a = unitO := by
  rcases a with ⟨i,j,k⟩
  cases i <;> cases j <;> cases k <;> decide

theorem rot_shift (a : Orient) (t p : Point) :
    rot a (shift t p) = shift (rot a t) (rot a p) := by
  rcases a with ⟨i,j,k⟩
  cases i <;> cases j <;> cases k <;> simp [rot, shift, diag, neg_add, add_comm]

theorem acting_injective (a : Orient) (t : Point) :
    Function.Injective (fun p => shift t (rot a p)) := by
  intro p q eq
  have eq' : rot a p = rot a q := by
    have h₁ := congrArg Prod.fst eq
    have h₂ := congrArg Prod.snd eq
    change t.1+(rot a p).1 = t.1+(rot a q).1 at h₁
    change t.2+(rot a p).2 = t.2+(rot a q).2 at h₂
    exact Prod.ext (add_left_cancel h₁) (add_left_cancel h₂)
  simpa only [rot_comp, comp_inv, rot_unit] using congrArg (rot (invO a)) eq'

theorem acting_adj (a : Orient) (t : Point) {p q : Point} (h : Adj p q) :
    Adj (shift t (rot a p)) (shift t (rot a q)) := by
  rcases a with ⟨i,j,k⟩
  rcases p with ⟨p₁,p₂⟩
  rcases q with ⟨q₁,q₂⟩
  rcases t with ⟨t₁,t₂⟩
  cases i <;> cases j <;> cases k <;>
    simp [rot, shift, diag, Adj] at * <;> omega

def act (a : Orient) (t : Point) (s : Shape) : Shape :=
  s.image fun p => shift t (rot a p)

theorem act_connected (a : Orient) (t : Point) {s : Shape} (h : Connected s) :
    Connected (act a t s) := by
  induction h with
  | single p => simpa [act] using Connected.single (shift t (rot a p))
  | @add s p hs hp ha ih =>
    obtain ⟨q,hq,hAdj⟩ := ha
    unfold act at *
    rw [Finset.image_insert]
    apply Connected.add ih
    · intro ht
      obtain ⟨z,hz,hze⟩ := Finset.mem_image.1 ht
      exact hp ((acting_injective a t hze) ▸ hz)
    · exact ⟨shift t (rot a q), Finset.mem_image_of_mem _ hq, acting_adj a t hAdj⟩

theorem card_act (a : Orient) (t : Point) (s : Shape) : (act a t s).card=s.card := by
  exact Finset.card_image_of_injective s (acting_injective a t)

/-- Two shapes are congruent exactly when one is obtained from the other by a
lattice translation and one of the eight square-grid dihedral actions. -/
def Congruent (p q : Shape) : Prop := ∃ a t, act a t p=q

theorem congruent_card {p q : Shape} (h : Congruent p q) : p.card=q.card := by
  obtain ⟨a,t,rfl⟩ := h
  exact (card_act a t p).symm

theorem congruent_connected {p q : Shape} (hp : Connected p) (h : Congruent p q) :
    Connected q := by
  obtain ⟨a,t,rfl⟩ := h
  exact act_connected a t hp

def negate (p : Point) : Point := (-p.1,-p.2)

def boundingMin (s : Shape) : Point :=
  if h : s.Nonempty then
    ((s.image Prod.fst).min' (h.image _), (s.image Prod.snd).min' (h.image _))
  else (0,0)

def normalize (s : Shape) : Shape :=
  s.image fun p => delta p (boundingMin s)

private theorem min_translate (s : Finset ℤ) (hs : s.Nonempty) (t : ℤ) :
    (s.image (fun x => t+x)).min' (hs.image _) = t + s.min' hs := by
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.min'_mem s hs))
  · apply Finset.le_min'
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.1 hy
    exact add_le_add_left (Finset.min'_le _ _ hx) _

theorem boundingMin_shift (s : Shape) (hs : s.Nonempty) (t : Point) :
    boundingMin (s.image (shift t)) = shift t (boundingMin s) := by
  unfold boundingMin
  rw [dif_pos (hs.image _), dif_pos hs]
  apply Prod.ext
  · change ((s.image (shift t)).image Prod.fst).min' ((hs.image (shift t)).image Prod.fst) =
      t.1 + (s.image Prod.fst).min' (hs.image Prod.fst)
    have e : (s.image (shift t)).image Prod.fst = (s.image Prod.fst).image (fun x=>t.1+x) := by
      rw [Finset.image_image, Finset.image_image]; rfl
    simpa only [e] using min_translate (s.image Prod.fst) (hs.image _) t.1
  · change ((s.image (shift t)).image Prod.snd).min' ((hs.image (shift t)).image Prod.snd) =
      t.2 + (s.image Prod.snd).min' (hs.image Prod.snd)
    have e : (s.image (shift t)).image Prod.snd = (s.image Prod.snd).image (fun x=>t.2+x) := by
      rw [Finset.image_image, Finset.image_image]; rfl
    simpa only [e] using min_translate (s.image Prod.snd) (hs.image _) t.2

theorem normalize_shift (s : Shape) (hs : s.Nonempty) (t : Point) :
    normalize (s.image (shift t)) = normalize s := by
  unfold normalize
  rw [boundingMin_shift s hs, Finset.image_image]
  congr 1
  funext p
  apply Prod.ext <;> simp [delta, shift] <;> omega

theorem normalize_recover (s : Shape) :
    (normalize s).image (shift (boundingMin s)) = s := by
  unfold normalize
  rw [Finset.image_image]
  have e : (shift (boundingMin s) ∘ fun p => delta p (boundingMin s)) =
      (id : Point → Point) := by
    funext p
    apply Prod.ext <;> simp [delta, shift] <;> omega
  rw [e, Finset.image_id]

theorem inverse_act (a : Orient) (t : Point) (s : Shape) :
    act (invO a) (negate (rot (invO a) t)) (act a t s) = s := by
  unfold act
  rw [Finset.image_image]
  have e : ((fun p => shift (negate (rot (invO a) t)) (rot (invO a) p)) ∘
      fun p => shift t (rot a p)) = (id : Point → Point) := by
    funext p
    dsimp only [Function.comp_apply, id]
    rw [rot_shift, rot_comp, comp_inv, rot_unit]
    apply Prod.ext <;> simp [negate, shift]
  rw [e, Finset.image_id]

/-- The unordered collection of the eight translation-normalized images is a
complete invariant of grid congruence. -/
def shapeKey (s : Shape) : Finset Shape :=
  (Finset.univ : Finset Orient).image fun a => normalize (s.image (rot a))

private theorem shapeKey_act_subset (s : Shape) (hs : s.Nonempty) (a : Orient)
    (t : Point) : shapeKey (act a t s) ⊆ shapeKey s := by
  intro z hz
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hz
  have eq : (act a t s).image (rot b) =
      (s.image (rot (compO b a))).image (shift (rot b t)) := by
    unfold act
    rw [Finset.image_image, Finset.image_image]
    congr 1
    funext p
    simp only [Function.comp_apply, rot_shift, rot_comp]
  rw [eq, normalize_shift _ (hs.image _) _]
  exact Finset.mem_image.2 ⟨compO b a, Finset.mem_univ _, rfl⟩

theorem shapeKey_congruent {p q : Shape} (hp : p.Nonempty) :
    Congruent p q ↔ shapeKey p = shapeKey q := by
  constructor
  · rintro ⟨a,t,rfl⟩
    have hq : (act a t p).Nonempty := hp.image _
    apply Finset.Subset.antisymm
    · simpa only [inverse_act a t p] using
        shapeKey_act_subset (act a t p) hq (invO a) (negate (rot (invO a) t))
    · exact shapeKey_act_subset p hp a t
  · intro eq
    have hh : normalize q ∈ shapeKey q := by
      apply Finset.mem_image.2
      refine ⟨unitO, Finset.mem_univ _, ?_⟩
      rw [show rot unitO = id from funext rot_unit, Finset.image_id]
    rw [← eq] at hh
    obtain ⟨o, _, ho⟩ := Finset.mem_image.1 hh
    let A := p.image (rot o)
    change normalize A = normalize q at ho
    refine ⟨o, delta (boundingMin q) (boundingMin A), ?_⟩
    calc
      act o (delta (boundingMin q) (boundingMin A)) p =
          (normalize A).image (shift (boundingMin q)) := by
        unfold act normalize A
        rw [Finset.image_image, Finset.image_image]
        congr 1
        funext w
        apply Prod.ext <;> simp [shift, delta] <;> omega
      _ = (normalize q).image (shift (boundingMin q)) := by rw [ho]
      _ = q := normalize_recover q

def extend (F s : Shape) : Finset Shape :=
  (F.filter (fun p => p ∉ s ∧ ∃ q ∈ s, Adj p q)).image fun p => insert p s

def level (F : Shape) : ℕ → Finset Shape
  | 0 => ∅
  | 1 => F.image fun p=>{p}
  | n+2 => (level F (n+1)).biUnion (extend F)

theorem level_iff (F : Shape) (n : ℕ) (s : Shape) :
    s ∈ level F n ↔ s ⊆ F ∧ s.card=n ∧ Connected s := by
  induction n using Nat.twoStepInduction generalizing s with
  | zero =>
    constructor
    · simp [level]
    · rintro ⟨_,hc,hS⟩
      exact False.elim ((Nat.ne_of_gt (Finset.card_pos.2 (connected_nonempty hS))) hc)
  | one =>
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.1 h
      exact ⟨Finset.singleton_subset_iff.2 hp, Finset.card_singleton _, Connected.single _⟩
    · rintro ⟨hsub,hc,hs⟩
      obtain ⟨p,rfl⟩ := Finset.card_eq_one.1 hc
      exact Finset.mem_image.2 ⟨p, Finset.singleton_subset_iff.1 hsub, rfl⟩
  | more n _ ih =>
    constructor
    · intro h
      obtain ⟨T,hT,hs⟩ := Finset.mem_biUnion.1 h
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨hF,hn,ha⟩ := Finset.mem_filter.1 hp
      obtain ⟨hsub,hcard,hconn⟩ := (ih T).1 hT
      exact ⟨Finset.insert_subset hF hsub, by rw [Finset.card_insert_of_not_mem hn, hcard],
        Connected.add hconn hn ha⟩
    · rintro ⟨hsub,hcard,hconn⟩
      cases hconn with
      | single p => simp at hcard
      | @add T p hconn hp ha =>
        have hF := Finset.insert_subset_iff.1 hsub
        have hc : T.card = n+1 := by
          rw [Finset.card_insert_of_not_mem hp] at hcard
          omega
        exact Finset.mem_biUnion.2 ⟨T, (ih T).2 ⟨hF.2,hc,hconn⟩,
          Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hF.1,hp,ha⟩, rfl⟩⟩

def small (F : Shape) (limit : ℕ) : Finset Shape :=
  (Finset.Icc 1 limit).biUnion (level F)

theorem small_iff (F s : Shape) (limit : ℕ) :
    s ∈ small F limit ↔ s ⊆ F ∧ s.card ≤ limit ∧ Connected s := by
  constructor
  · intro h
    obtain ⟨n,hn,hs⟩ := Finset.mem_biUnion.1 h
    obtain ⟨hF,hcard,hconn⟩ := (level_iff F n s).1 hs
    exact ⟨hF, hcard ▸ (Finset.mem_Icc.1 hn).2,hconn⟩
  · rintro ⟨hF,hcard,hconn⟩
    exact Finset.mem_biUnion.2 ⟨s.card, Finset.mem_Icc.2
      ⟨Finset.card_pos.2 (connected_nonempty hconn),hcard⟩,
      (level_iff F s.card s).2 ⟨hF,rfl,hconn⟩⟩

abbrev DisjointFamily (S : Finset Shape) : Prop := (↑S : Set Shape).Pairwise Disjoint

def PackableIn (K : Finset Shape) (k : ℕ) : Prop :=
  ∃ S : Finset Shape, S ⊆ K ∧ S.card = k ∧ DisjointFamily S

/-- Finite packing test: among subsets of exactly k placements, ask for
one whose distinct members have pairwise disjoint cells. -/
def tryPack (k : ℕ) (K : Finset Shape) : Bool :=
  decide (∃ S ∈ K.powersetCard k, ∀ a ∈ S, ∀ b ∈ S, a = b ∨ Disjoint a b)

theorem tryPack_iff (k : ℕ) (K : Finset Shape) :
    tryPack k K = true ↔ PackableIn K k := by
  unfold tryPack
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨S,hS,hd⟩
    obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.1 hS
    exact ⟨S,hsub,hcard,fun a ha b hb hne => (hd a ha b hb).resolve_left hne⟩
  · rintro ⟨S,hsub,hcard,hd⟩
    refine ⟨S,Finset.mem_powersetCard.2 ⟨hsub,hcard⟩,?_⟩
    intro a ha b hb
    by_cases h : a=b
    · exact Or.inl h
    · exact Or.inr (hd ha hb h)

private theorem augment_connected {C : Shape} (hc : Connected C) (U : Shape)
    (hu : ∀ p ∈ U, ∃ q ∈ C, Adj p q) : Connected (U ∪ C) := by
  induction U using Finset.induction_on with
  | empty => simpa using hc
  | @insert p U hp ih =>
    have ha := hu p (Finset.mem_insert_self _ _)
    have hi := ih (fun q hq => hu q (Finset.mem_insert_of_mem hq))
    rw [Finset.insert_union]
    by_cases hf : p ∈ U ∪ C
    · simpa [Finset.insert_eq_of_mem hf] using hi
    · exact Connected.add hi hf (by
        obtain ⟨q,hq,hadj⟩ := ha
        exact ⟨q,Finset.mem_union_right U hq,hadj⟩)

def spread (F S : Shape) : Shape :=
  (F.filter fun p => ∃ q ∈ S, Adj p q) ∪ S

def flood (F : Shape) : ℕ → Shape → Shape
  | 0, s => s
  | n+1, s => spread F (flood F n s)

theorem flood_connected (F : Shape) (n : ℕ) {S : Shape} (hs : Connected S) :
    Connected (flood F n S) := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    exact augment_connected ih _ fun p hp => (Finset.mem_filter.1 hp).2

def connectedCheck (F : Shape) : Bool :=
  decide (∃ p ∈ F, flood F F.card ({p} : Shape) = F)

theorem connectedCheck_sound {F : Shape} (h : connectedCheck F = true) : Connected F := by
  have H := of_decide_eq_true h
  obtain ⟨p,hp,he⟩ := H
  exact he ▸ flood_connected F F.card (Connected.single p)

def AtLeast (F P : Shape) (k : ℕ) : Prop :=
  ∃ S : Finset Shape, S.card = k ∧ DisjointFamily S ∧
    ∀ q ∈ S, q ⊆ F ∧ Congruent P q

def ExactPack (F P : Shape) (k : ℕ) : Prop :=
  AtLeast F P k ∧ ¬ AtLeast F P (k+1)

def Distinguishing (F P : Shape) (k : ℕ) : Prop :=
  Connected F ∧ Connected P ∧ ExactPack F P k ∧
    ∀ Q : Shape, Connected Q → ExactPack F Q k → Congruent P Q

theorem pack_area {F P : Shape} {k : ℕ} (h : AtLeast F P k) :
    P.card * k ≤ F.card := by
  obtain ⟨S,hcard,hd,hF⟩ := h
  have hx : (S.biUnion id).card = ∑ q ∈ S, q.card :=
    Finset.card_biUnion (by
      intro a ha b hb hne
      exact hd ha hb hne)
  have hs : S.biUnion id ⊆ F := by
    intro p hp
    obtain ⟨q,hq,hpq⟩ := Finset.mem_biUnion.1 hp
    exact (hF q hq).1 hpq
  have he : ∑ q ∈ S, q.card = P.card * k := by
    calc
      (∑ q ∈ S, q.card) = ∑ _q ∈ S, P.card := by
        apply Finset.sum_congr rfl
        intro q hq
        exact (congruent_card (hF q hq).2).symm
      _ = P.card * k := by simp [hcard, Nat.mul_comm]
  rw [← he, ← hx]
  exact Finset.card_le_card hs

def tab (F : Shape) (limit : ℕ) : Finset (Finset Shape × Shape) :=
  (small F limit).image fun s => (shapeKey s,s)

def poolTab (T : Finset (Finset Shape × Shape)) (q : Finset Shape) : Finset Shape :=
  (T.filter fun z => z.1=q).image Prod.snd

def pool (F : Shape) (limit : ℕ) (q : Finset Shape) : Finset Shape :=
  poolTab (tab F limit) q

theorem pool_iff (F : Shape) (limit : ℕ) (q : Finset Shape) (s : Shape) :
    s ∈ pool F limit q ↔ s ∈ small F limit ∧ shapeKey s=q := by
  constructor
  · intro h
    obtain ⟨z,hz,hs⟩ := Finset.mem_image.1 h
    obtain ⟨ht,hkey⟩ := Finset.mem_filter.1 hz
    obtain ⟨u,hu,he⟩ := Finset.mem_image.1 ht
    subst z
    simp only at hs hkey
    subst s
    exact ⟨hu,hkey⟩
  · rintro ⟨hS,hkey⟩
    exact Finset.mem_image.2 ⟨(shapeKey s,s),Finset.mem_filter.2
      ⟨Finset.mem_image.2 ⟨s,hS,rfl⟩,hkey⟩,rfl⟩

def probeTab (T : Finset (Finset Shape × Shape)) (q : Finset Shape) (n : ℕ) : Bool :=
  tryPack n (poolTab T q)

def probe (F : Shape) (limit : ℕ) (q : Finset Shape) (n : ℕ) : Bool :=
  probeTab (tab F limit) q n

@[simp] theorem probeTab_tab (F : Shape) (lim : ℕ) (q : Finset Shape) (n : ℕ) :
    probeTab (tab F lim) q n = probe F lim q n := rfl

theorem probe_iff {F P : Shape} {k n : ℕ}
    (hk : 0 < k) (hkn : k ≤ n) (hP : Connected P) :
    probe F (F.card/k) (shapeKey P) n = true ↔ AtLeast F P n := by
  change tryPack n (pool F (F.card/k) (shapeKey P)) = true ↔ _
  rw [tryPack_iff]
  constructor
  · rintro ⟨A,hS,hcard,hd⟩
    refine ⟨A,hcard,hd,?_⟩
    intro q hq
    obtain ⟨hs,hkey⟩ := (pool_iff _ _ _ _).1 (hS hq)
    exact ⟨((small_iff _ _ _).1 hs).1,
      (shapeKey_congruent (connected_nonempty hP)).2 hkey.symm⟩
  · intro hA
    have hcap : P.card ≤ F.card/k := (Nat.le_div_iff_mul_le hk).2
      ((Nat.mul_le_mul_left _ hkn).trans (pack_area hA))
    obtain ⟨A,hcard,hd,hA⟩ := hA
    refine ⟨A,?_,hcard,hd⟩
    intro q hq
    obtain ⟨hF,hQ⟩ := hA q hq
    exact (pool_iff _ _ _ _).2 ⟨(small_iff _ _ _).2 ⟨hF,
      (congruent_card hQ).symm.le.trans hcap,congruent_connected hP hQ⟩,
      ((shapeKey_congruent (connected_nonempty hP)).1 hQ).symm⟩

def check (F P : Shape) (k : ℕ) : Bool :=
  let lim := F.card/k
  let key := shapeKey P
  let T := tab F lim
  (decide (0<k)) &&
  (connectedCheck F &&
  (connectedCheck P &&
  (probeTab T key k &&
  ((! probeTab T key (k+1)) &&
    decide (∀ q ∈ T.image Prod.fst,
      q=key ∨ probeTab T q k = false ∨ probeTab T q (k+1) = true)))))

theorem check_sound {F P : Shape} {k : ℕ} (h : check F P k = true) :
    Distinguishing F P k := by
  unfold check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, probeTab_tab] at h
  obtain ⟨hk,hFm,hPm,hPyes,hPno,hAll⟩ := h
  have hF := connectedCheck_sound hFm
  have hP := connectedCheck_sound hPm
  have hk' : k≤k+1 := by omega
  refine ⟨hF,hP,⟨(probe_iff hk le_rfl hP).1 hPyes,?_⟩,?_⟩
  · intro ht
    have ht' := (probe_iff hk hk' hP).2 ht
    simp [ht'] at hPno
  · intro Q hQ hQeq
    have hQyes := (probe_iff hk le_rfl hQ).2 hQeq.1
    have hkeymem : shapeKey Q ∈ (tab F (F.card/k)).image Prod.fst := by
      obtain ⟨A,hA,hcard,hD⟩ := (tryPack_iff _ _).1 hQyes
      have hAn : A.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨q,hq⟩ := hAn
      obtain ⟨hs,hkey⟩ := (pool_iff _ _ _ _).1 (hA hq)
      exact Finset.mem_image.2 ⟨(shapeKey q,q),Finset.mem_image.2 ⟨q,hs,rfl⟩,hkey⟩
    rcases hAll _ hkeymem with he|hno|hmore
    · exact (shapeKey_congruent (connected_nonempty hP)).2 he.symm
    · simp [hQyes] at hno
    · exact False.elim (hQeq.2 ((probe_iff hk hk' hQ).1 hmore))

-- BEGIN GENERATED WITNESSES
structure Record where
  target : Shape
  frame : Shape
  count : ℕ
  area : ℕ

def Verified (w : Record) : Prop := w.frame.card = w.area ∧ Distinguishing w.frame w.target w.count

def fromPoints (L : List Point) : Shape := L.toFinset

/- The only native-decide calls below evaluate the proved-sound finite checker on
   explicit coordinate data; the mathematical checker and the soundness
   theorem are checked by the Lean kernel without native proof shortcuts. -/

def witness00 : Record :=
  ⟨fromPoints [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5)], fromPoints [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (1,0), (2,0), (3,0), (4,0), (5,0)], 2, 15⟩
theorem witness00_verified : Verified witness00 := by
  change (witness00.frame.card = 15) ∧
    Distinguishing witness00.frame witness00.target witness00.count
  exact ⟨by decide, check_sound (by native_decide)⟩

def witness01 : Record :=
  ⟨fromPoints [(0,0), (0,1), (0,2), (0,3), (1,0), (1,3)], fromPoints [(0,0), (0,1), (0,2), (0,3), (1,0), (1,3), (2,1), (2,3), (2,4), (2,5), (2,6), (3,1), (3,2), (3,3), (3,4)], 2, 15⟩
theorem witness01_verified : Verified witness01 := by
  change (witness01.frame.card = 15) ∧
    Distinguishing witness01.frame witness01.target witness01.count
  exact ⟨by decide, check_sound (by native_decide)⟩

def witness02 : Record :=
  ⟨fromPoints [(0,0), (0,1), (0,2), (1,2), (1,3), (1,4)], fromPoints [(0,0), (0,1), (1,1), (1,2), (1,3), (1,4), (1,5), (2,2), (2,5), (2,6), (2,7), (3,2), (3,3), (4,3), (5,3)], 2, 15⟩
theorem witness02_verified : Verified witness02 := by
  change (witness02.frame.card = 15) ∧
    Distinguishing witness02.frame witness02.target witness02.count
  exact ⟨by decide, check_sound (by native_decide)⟩

def witness03 : Record :=
  ⟨fromPoints [(0,0), (0,1), (1,1), (1,2), (2,2), (2,3)], fromPoints [(0,0), (0,1), (1,1), (1,2), (2,2), (2,3), (2,4), (3,4), (3,5), (4,5), (4,6), (5,6), (5,7), (6,7), (6,8)], 2, 15⟩
theorem witness03_verified : Verified witness03 := by
  change (witness03.frame.card = 15) ∧
    Distinguishing witness03.frame witness03.target witness03.count
  exact ⟨by decide, check_sound (by native_decide)⟩

def witness04 : Record :=
  ⟨fromPoints [(0,0), (0,1), (1,1), (2,1), (3,1), (3,2)], fromPoints [(0,0), (0,1), (1,1), (2,1), (3,1), (3,2), (3,3), (4,3), (5,3), (6,2), (6,3), (7,2), (8,2), (9,1), (9,2)], 2, 15⟩
theorem witness04_verified : Verified witness04 := by
  change (witness04.frame.card = 15) ∧
    Distinguishing witness04.frame witness04.target witness04.count
  exact ⟨by decide, check_sound (by native_decide)⟩

def witness05 : Record :=
  ⟨fromPoints [(0,0), (0,1), (0,2), (0,3), (0,4), (1,0)], fromPoints [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (1,0), (1,8), (1,9), (1,10), (1,11), (1,12)], 2, 16⟩
theorem witness05_verified : Verified witness05 := by
  change (witness05.frame.card = 16) ∧
    Distinguishing witness05.frame witness05.target witness05.count
  exact ⟨by decide, check_sound (by native_decide)⟩

def witness06 : Record :=
  ⟨fromPoints [(0,0), (0,1), (0,2), (0,3), (1,0), (1,2)], fromPoints [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (0,7), (1,0), (1,2), (1,4), (1,5), (1,6), (1,7), (2,0), (2,1), (3,0)], 2, 16⟩
theorem witness06_verified : Verified witness06 := by
  change (witness06.frame.card = 16) ∧
    Distinguishing witness06.frame witness06.target witness06.count
  exact ⟨by decide, check_sound (by native_decide)⟩

def witness07 : Record :=
  ⟨fromPoints [(0,0), (0,1), (0,2), (0,3), (1,0), (2,0)], fromPoints [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (1,0), (1,5), (2,0), (2,5), (2,6), (2,7), (2,8), (3,0), (3,8), (4,8)], 2, 16⟩
theorem witness07_verified : Verified witness07 := by
  change (witness07.frame.card = 16) ∧
    Distinguishing witness07.frame witness07.target witness07.count
  exact ⟨by decide, check_sound (by native_decide)⟩

def witness08 : Record :=
  ⟨fromPoints [(0,0), (0,1), (0,2), (0,3), (1,3), (1,4)], fromPoints [(0,0), (0,1), (0,2), (0,3), (1,0), (1,1), (1,3), (1,4), (2,1), (3,1), (4,1), (5,1), (5,2), (6,2), (7,2), (8,2)], 2, 16⟩
theorem witness08_verified : Verified witness08 := by
  change (witness08.frame.card = 16) ∧
    Distinguishing witness08.frame witness08.target witness08.count
  exact ⟨by decide, check_sound (by native_decide)⟩

def witness09 : Record :=
  ⟨fromPoints [(0,0), (0,1), (0,2), (1,0), (1,2), (1,3)], fromPoints [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (1,0), (1,2), (1,3), (1,5), (1,6), (1,7), (2,7), (3,6), (3,7), (4,6)], 2, 16⟩
theorem witness09_verified : Verified witness09 := by
  change (witness09.frame.card = 16) ∧
    Distinguishing witness09.frame witness09.target witness09.count
  exact ⟨by decide, check_sound (by native_decide)⟩

def witness10 : Record :=
  ⟨fromPoints [(0,0), (0,1), (0,2), (1,0), (1,2), (2,0)], fromPoints [(0,0), (0,1), (0,2), (0,3), (1,0), (1,3), (1,4), (1,5), (1,6), (2,0), (2,1), (2,2), (2,3), (2,4), (2,6), (3,4)], 2, 16⟩
theorem witness10_verified : Verified witness10 := by
  change (witness10.frame.card = 16) ∧
    Distinguishing witness10.frame witness10.target witness10.count
  exact ⟨by decide, check_sound (by native_decide)⟩

def witness11 : Record :=
  ⟨fromPoints [(0,0), (0,1), (0,2), (1,1), (1,2), (1,3)], fromPoints [(0,1), (0,2), (0,3), (1,0), (1,1), (1,2), (1,3), (1,4), (2,3), (2,4), (2,5), (3,2), (3,3), (4,2), (4,3), (5,2)], 2, 16⟩
theorem witness11_verified : Verified witness11 := by
  change (witness11.frame.card = 16) ∧
    Distinguishing witness11.frame witness11.target witness11.count
  exact ⟨by decide, check_sound (by native_decide)⟩

def witness12 : Record :=
  ⟨fromPoints [(0,0), (0,1), (0,2), (1,1), (2,1), (3,1)], fromPoints [(0,0), (0,1), (0,2), (1,1), (2,1), (3,1), (4,1), (4,2), (4,3), (4,4), (5,1), (5,4), (5,5), (5,6), (5,7), (6,4)], 2, 16⟩
theorem witness12_verified : Verified witness12 := by
  change (witness12.frame.card = 16) ∧
    Distinguishing witness12.frame witness12.target witness12.count
  exact ⟨by decide, check_sound (by native_decide)⟩

def witness13 : Record :=
  ⟨fromPoints [(0,0), (0,1), (0,2), (1,2), (1,3), (2,2)], fromPoints [(0,0), (0,1), (0,2), (1,2), (1,3), (2,2), (2,3), (3,3), (3,4), (3,5), (4,4), (5,4), (6,4), (6,5), (6,6), (7,5)], 2, 16⟩
theorem witness13_verified : Verified witness13 := by
  change (witness13.frame.card = 16) ∧
    Distinguishing witness13.frame witness13.target witness13.count
  exact ⟨by decide, check_sound (by native_decide)⟩

def witness14 : Record :=
  ⟨fromPoints [(0,0), (0,1), (0,2), (1,2), (1,3), (2,3)], fromPoints [(0,0), (0,1), (1,1), (1,2), (1,3), (1,4), (2,2), (2,4), (2,5), (3,1), (3,2), (3,5), (4,2), (4,3), (4,5), (5,3)], 2, 16⟩
theorem witness14_verified : Verified witness14 := by
  change (witness14.frame.card = 16) ∧
    Distinguishing witness14.frame witness14.target witness14.count
  exact ⟨by decide, check_sound (by native_decide)⟩

def witness15 : Record :=
  ⟨fromPoints [(0,0), (0,1), (0,2), (1,2), (2,2), (2,3)], fromPoints [(0,0), (0,1), (1,1), (1,8), (2,1), (2,2), (2,3), (2,4), (2,8), (3,4), (3,6), (3,7), (3,8), (4,4), (4,5), (4,6)], 2, 16⟩
theorem witness15_verified : Verified witness15 := by
  change (witness15.frame.card = 16) ∧
    Distinguishing witness15.frame witness15.target witness15.count
  exact ⟨by decide, check_sound (by native_decide)⟩

def witness16 : Record :=
  ⟨fromPoints [(0,0), (0,1), (1,1), (1,2), (1,3), (2,1)], fromPoints [(0,0), (0,1), (0,4), (1,1), (1,2), (1,3), (1,4), (2,1), (2,3), (2,4), (2,5), (3,1), (3,2), (3,3), (4,2), (5,2)], 2, 16⟩
theorem witness16_verified : Verified witness16 := by
  change (witness16.frame.card = 16) ∧
    Distinguishing witness16.frame witness16.target witness16.count
  exact ⟨by decide, check_sound (by native_decide)⟩

def witness17 : Record :=
  ⟨fromPoints [(0,0), (0,1), (1,1), (1,2), (1,3), (2,3)], fromPoints [(0,0), (0,1), (1,1), (1,2), (1,3), (2,3), (2,4), (3,4), (3,5), (3,6), (4,6), (5,6), (5,7), (6,7), (7,7), (7,8)], 2, 16⟩
theorem witness17_verified : Verified witness17 := by
  change (witness17.frame.card = 16) ∧
    Distinguishing witness17.frame witness17.target witness17.count
  exact ⟨by decide, check_sound (by native_decide)⟩

def witness18 : Record :=
  ⟨fromPoints [(0,0), (0,1), (1,1), (1,2), (2,0), (2,1)], fromPoints [(0,0), (0,1), (1,1), (1,2), (1,4), (2,0), (2,1), (2,2), (2,3), (2,4), (3,3), (3,5), (4,3), (4,4), (4,5), (5,4)], 2, 16⟩
theorem witness18_verified : Verified witness18 := by
  change (witness18.frame.card = 16) ∧
    Distinguishing witness18.frame witness18.target witness18.count
  exact ⟨by decide, check_sound (by native_decide)⟩

def witness19 : Record :=
  ⟨fromPoints [(0,0), (0,1), (1,1), (2,1), (2,2), (3,1)], fromPoints [(0,0), (0,1), (1,1), (2,1), (2,2), (3,1), (3,2), (4,2), (5,2), (5,3), (6,2), (7,2), (7,3), (7,4), (7,5), (8,4)], 2, 16⟩
theorem witness19_verified : Verified witness19 := by
  change (witness19.frame.card = 16) ∧
    Distinguishing witness19.frame witness19.target witness19.count
  exact ⟨by decide, check_sound (by native_decide)⟩

def witness20 : Record :=
  ⟨fromPoints [(0,1), (1,0), (1,1), (1,2), (1,3), (2,2)], fromPoints [(0,1), (0,4), (1,0), (1,1), (1,2), (1,3), (1,4), (2,2), (2,4), (2,5), (3,1), (3,2), (3,4), (4,2), (4,3), (5,2)], 2, 16⟩
theorem witness20_verified : Verified witness20 := by
  change (witness20.frame.card = 16) ∧
    Distinguishing witness20.frame witness20.target witness20.count
  exact ⟨by decide, check_sound (by native_decide)⟩

def witness21 : Record :=
  ⟨fromPoints [(0,0), (0,1), (0,2), (0,3), (0,4), (1,1)], fromPoints [(0,0), (0,1), (0,2), (0,3), (0,4), (1,1), (2,1), (3,1), (3,2), (4,1), (5,1), (6,1), (7,1), (7,2), (8,1), (9,1), (10,1)], 2, 17⟩
theorem witness21_verified : Verified witness21 := by
  change (witness21.frame.card = 17) ∧
    Distinguishing witness21.frame witness21.target witness21.count
  exact ⟨by decide, check_sound (by native_decide)⟩

def witness22 : Record :=
  ⟨fromPoints [(0,0), (0,1), (0,2), (0,3), (0,4), (1,2)], fromPoints [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (1,2), (1,5), (2,5), (3,4), (3,5), (4,5), (5,5)], 2, 17⟩
theorem witness22_verified : Verified witness22 := by
  change (witness22.frame.card = 17) ∧
    Distinguishing witness22.frame witness22.target witness22.count
  exact ⟨by decide, check_sound (by native_decide)⟩

def witness23 : Record :=
  ⟨fromPoints [(0,0), (0,1), (0,2), (0,3), (1,1), (1,2)], fromPoints [(0,0), (0,1), (0,2), (0,3), (1,1), (1,2), (2,1), (3,0), (3,1), (3,2), (3,3), (3,4), (3,5), (4,0), (4,1), (4,3), (4,4)], 2, 17⟩
theorem witness23_verified : Verified witness23 := by
  change (witness23.frame.card = 17) ∧
    Distinguishing witness23.frame witness23.target witness23.count
  exact ⟨by decide, check_sound (by native_decide)⟩

def witness24 : Record :=
  ⟨fromPoints [(0,0), (0,1), (0,2), (0,3), (1,1), (2,1)], fromPoints [(0,0), (0,1), (0,2), (0,3), (1,1), (1,2), (2,1), (2,2), (2,3), (2,4), (3,2), (4,2), (5,2), (5,3), (5,4), (6,2), (7,2)], 2, 17⟩
theorem witness24_verified : Verified witness24 := by
  change (witness24.frame.card = 17) ∧
    Distinguishing witness24.frame witness24.target witness24.count
  exact ⟨by decide, check_sound (by native_decide)⟩

def witness25 : Record :=
  ⟨fromPoints [(0,0), (0,1), (0,2), (1,1), (2,0), (2,1)], fromPoints [(0,0), (0,1), (0,4), (0,5), (1,1), (1,5), (2,0), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (3,3), (4,2), (4,3), (4,4)], 2, 17⟩
theorem witness25_verified : Verified witness25 := by
  change (witness25.frame.card = 17) ∧
    Distinguishing witness25.frame witness25.target witness25.count
  exact ⟨by decide, check_sound (by native_decide)⟩

def witness26 : Record :=
  ⟨fromPoints [(0,0), (0,1), (1,1), (1,2), (1,3), (2,2)], fromPoints [(0,1), (1,0), (1,1), (1,2), (1,4), (2,2), (2,3), (2,4), (2,5), (3,2), (3,5), (3,6), (4,1), (4,2), (4,3), (5,3), (5,4)], 2, 17⟩
theorem witness26_verified : Verified witness26 := by
  change (witness26.frame.card = 17) ∧
    Distinguishing witness26.frame witness26.target witness26.count
  exact ⟨by decide, check_sound (by native_decide)⟩

def witness27 : Record :=
  ⟨fromPoints [(0,0), (0,1), (1,1), (1,2), (2,1), (3,1)], fromPoints [(0,0), (0,1), (0,6), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3), (2,7), (3,1), (3,3), (4,3)], 2, 17⟩
theorem witness27_verified : Verified witness27 := by
  change (witness27.frame.card = 17) ∧
    Distinguishing witness27.frame witness27.target witness27.count
  exact ⟨by decide, check_sound (by native_decide)⟩

def witness28 : Record :=
  ⟨fromPoints [(0,1), (1,0), (1,1), (1,2), (1,3), (2,1)], fromPoints [(0,1), (0,4), (1,0), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (2,1), (2,4), (3,4), (4,3), (4,4), (4,5), (4,6), (5,4)], 2, 17⟩
theorem witness28_verified : Verified witness28 := by
  change (witness28.frame.card = 17) ∧
    Distinguishing witness28.frame witness28.target witness28.count
  exact ⟨by decide, check_sound (by native_decide)⟩

def witness29 : Record :=
  ⟨fromPoints [(0,0), (0,1), (0,2), (0,3), (1,0), (1,1)], fromPoints [(0,0), (0,1), (0,2), (0,3), (1,0), (1,1), (1,2), (2,1), (2,2), (3,1), (3,2), (4,1), (5,1), (6,1), (7,0), (7,1), (8,0), (8,1)], 2, 18⟩
theorem witness29_verified : Verified witness29 := by
  change (witness29.frame.card = 18) ∧
    Distinguishing witness29.frame witness29.target witness29.count
  exact ⟨by decide, check_sound (by native_decide)⟩

def witness30 : Record :=
  ⟨fromPoints [(0,0), (0,1), (0,2), (1,0), (1,1), (1,2)], fromPoints [(0,0), (0,1), (0,2), (1,0), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (2,3), (2,5), (2,6), (3,1), (3,2), (3,3), (4,1), (4,2), (4,3)], 2, 19⟩
theorem witness30_verified : Verified witness30 := by
  change (witness30.frame.card = 19) ∧
    Distinguishing witness30.frame witness30.target witness30.count
  exact ⟨by decide, check_sound (by native_decide)⟩

def witness31 : Record :=
  ⟨fromPoints [(0,0), (0,1), (0,2), (1,0), (1,1), (2,0)], fromPoints [(0,0), (0,1), (1,0), (1,1), (1,2), (2,2), (3,2), (3,3), (3,4), (3,5), (4,2), (4,4), (4,5), (5,2), (5,3), (5,5), (6,2), (6,3), (6,4)], 2, 19⟩
theorem witness31_verified : Verified witness31 := by
  change (witness31.frame.card = 19) ∧
    Distinguishing witness31.frame witness31.target witness31.count
  exact ⟨by decide, check_sound (by native_decide)⟩

def witness32 : Record :=
  ⟨fromPoints [(0,0), (0,1), (0,2), (1,0), (1,1), (2,1)], fromPoints [(0,2), (0,3), (0,4), (1,3), (1,4), (2,0), (2,1), (2,3), (2,5), (2,6), (3,0), (3,1), (3,2), (3,3), (3,4), (3,5), (3,6), (4,1), (4,6)], 2, 19⟩
theorem witness32_verified : Verified witness32 := by
  change (witness32.frame.card = 19) ∧
    Distinguishing witness32.frame witness32.target witness32.count
  exact ⟨by decide, check_sound (by native_decide)⟩

def witness33 : Record :=
  ⟨fromPoints [(0,0), (0,1), (1,0), (1,1), (1,2), (2,2)], fromPoints [(0,4), (0,5), (0,6), (1,3), (1,4), (2,1), (2,2), (2,3), (2,6), (3,0), (3,1), (3,2), (3,3), (3,4), (3,5), (3,6), (4,0), (4,1), (4,4), (4,5)], 2, 20⟩
theorem witness33_verified : Verified witness33 := by
  change (witness33.frame.card = 20) ∧
    Distinguishing witness33.frame witness33.target witness33.count
  exact ⟨by decide, check_sound (by native_decide)⟩

def witness34 : Record :=
  ⟨fromPoints [(0,0), (0,1), (1,0), (1,1), (1,2), (2,1)], fromPoints [(0,0), (0,1), (1,0), (1,1), (1,2), (2,1), (2,2), (2,3), (3,2), (3,3), (3,4), (4,3), (4,4), (5,3), (5,4), (5,5), (5,6), (6,4), (6,5), (6,6), (6,7), (7,6)], 3, 22⟩
theorem witness34_verified : Verified witness34 := by
  change (witness34.frame.card = 22) ∧
    Distinguishing witness34.frame witness34.target witness34.count
  exact ⟨by decide, check_sound (by native_decide)⟩

def records : List Record := [witness00, witness01, witness02, witness03, witness04, witness05, witness06, witness07, witness08, witness09, witness10, witness11, witness12, witness13, witness14, witness15, witness16, witness17, witness18, witness19, witness20, witness21, witness22, witness23, witness24, witness25, witness26, witness27, witness28, witness29, witness30, witness31, witness32, witness33, witness34]

theorem records_length : records.length = 35 := rfl

theorem all_records_verified : ∀ w ∈ records, Verified w := by
  intro w h
  simp only [records, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst w; exact witness00_verified
  · subst w; exact witness01_verified
  · subst w; exact witness02_verified
  · subst w; exact witness03_verified
  · subst w; exact witness04_verified
  · subst w; exact witness05_verified
  · subst w; exact witness06_verified
  · subst w; exact witness07_verified
  · subst w; exact witness08_verified
  · subst w; exact witness09_verified
  · subst w; exact witness10_verified
  · subst w; exact witness11_verified
  · subst w; exact witness12_verified
  · subst w; exact witness13_verified
  · subst w; exact witness14_verified
  · subst w; exact witness15_verified
  · subst w; exact witness16_verified
  · subst w; exact witness17_verified
  · subst w; exact witness18_verified
  · subst w; exact witness19_verified
  · subst w; exact witness20_verified
  · subst w; exact witness21_verified
  · subst w; exact witness22_verified
  · subst w; exact witness23_verified
  · subst w; exact witness24_verified
  · subst w; exact witness25_verified
  · subst w; exact witness26_verified
  · subst w; exact witness27_verified
  · subst w; exact witness28_verified
  · subst w; exact witness29_verified
  · subst w; exact witness30_verified
  · subst w; exact witness31_verified
  · subst w; exact witness32_verified
  · subst w; exact witness33_verified
  · subst w; exact witness34_verified

end Friedman17.Witness

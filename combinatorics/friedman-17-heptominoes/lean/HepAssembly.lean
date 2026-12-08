import Bridge
import Exist

namespace F17.HepAssembly
open Friedman17.Witness
open Relation

def HasFrame (P : Shape) : Prop :=
  ∃ F : Shape, ∃ n : ℕ, 0 < n ∧ Distinguishing F P n

theorem atleast_transport {P Q F : Shape} {n : ℕ} (h : Congruent P Q) :
    AtLeast F P n → AtLeast F Q n := by
  rintro ⟨S, hcard, hdis, hS⟩
  exact ⟨S,hcard,hdis,fun T hT =>
    ⟨(hS T hT).1, Bridge.congruent_transitive (Bridge.congruent_symmetry h) (hS T hT).2⟩⟩

theorem distinguishing_transport {P Q F : Shape} {n : ℕ} (h : Congruent P Q)
    (hF : Distinguishing F P n) : Distinguishing F Q n := by
  obtain ⟨hf,hp,hmax,hu⟩ := hF
  refine ⟨hf, congruent_connected hp h, ⟨atleast_transport h hmax.1, ?_⟩, ?_⟩
  · exact fun e => hmax.2 (atleast_transport (Bridge.congruent_symmetry h) e)
  · intro T hc hm
    exact Bridge.congruent_transitive (Bridge.congruent_symmetry h) (hu T hc hm)

theorem hasFrame_transport {P Q : Shape} (h : Congruent P Q) (hp : HasFrame P) :
    HasFrame Q := by
  obtain ⟨F,n,hn,hF⟩ := hp
  exact ⟨F,n,hn,distinguishing_transport h hF⟩

theorem walk_reverse {S : Shape} {p q : Point} (h : ReflTransGen (F17.Assembly.Within S Adj) p q) :
    ReflTransGen (F17.Assembly.Within S Adj) q p := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact (ReflTransGen.single ⟨e.2.1, e.1, Bridge.adj_symm e.2.2⟩).trans ih

theorem walk_connected {S : Shape} (h : Connected S) : Friedman17.Exist.walkConnected Adj S := by
  obtain ⟨p,hp,hr⟩ := (Bridge.connected_as_paths S).1 h
  exact fun a ha b hb => (walk_reverse (hr a ha)).trans (hr b hb)

theorem connected_union_across {R S : Shape} {a b : Point} (hR : Connected R)
    (hS : Connected S) (ha : a ∈ R) (hb : b ∈ S) (he : Adj a b) : Connected (R ∪ S) := by
  have hRwalk : ∀ x ∈ R, ReflTransGen (F17.Assembly.Within (R ∪ S) Adj) a x := by
    intro x hx
    apply ReflTransGen.mono (fun _ _ (h : F17.Assembly.Within R Adj _ _) =>
       ⟨Finset.mem_union_left _ h.1, Finset.mem_union_left _ h.2.1, h.2.2⟩)
    exact walk_connected hR a ha x hx
  have hSwalk : ∀ x ∈ S, ReflTransGen (F17.Assembly.Within (R ∪ S) Adj) b x := by
    intro x hx
    apply ReflTransGen.mono (fun _ _ (h : F17.Assembly.Within S Adj _ _) =>
       ⟨Finset.mem_union_right _ h.1, Finset.mem_union_right _ h.2.1, h.2.2⟩)
    exact walk_connected hS b hb x hx
  apply (Bridge.connected_as_paths _).2
  refine ⟨a, Finset.mem_union_left _ ha, ?_⟩
  intro x hx
  rcases Finset.mem_union.1 hx with hx | hx
  · exact hRwalk x hx
  · exact (ReflTransGen.single ⟨Finset.mem_union_left _ ha, Finset.mem_union_right _ hb, he⟩).trans (hSwalk x hx)

/-- The finite reservoir construction, in the exact same semantics as the coordinate witnesses.
The hypotheses state its disjoint halves, its one-edge seam, saturation by the attached
shape and enough packable copies of all strictly smaller competitors. -/
theorem distinguish_reservoir {R P : Shape} {a gate : Point} {n : ℕ}
    (hR : Connected R) (hP : Connected P) (ha : a ∈ R) (hg : gate ∈ P)
    (hEdge : Adj a gate) (hsep : Disjoint R P)
    (hcut : ∀ a ∈ R, ∀ b ∈ P, Adj a b → b = gate) (hn : 0 < n)
    (harea : (R ∪ P).card = P.card*n) (hpack : AtLeast (R ∪ P) P n)
    (hsmall : ∀ Q : Shape, Connected Q → Q.card < P.card → AtLeast (R ∪ P) Q (n+1)) :
    Distinguishing (R ∪ P) P n := by
  refine ⟨connected_union_across hR hP ha hg hEdge, hP, ⟨hpack, ?_⟩, ?_⟩
  · intro hx
    have e := pack_area hx
    have hp := Finset.card_pos.mpr (connected_nonempty hP)
    rw [harea, Nat.mul_add, Nat.mul_one] at e
    omega
  · intro Q hQ hExact
    have hbound := pack_area hExact.1
    rw [harea] at hbound
    have hle : Q.card ≤ P.card := Nat.le_of_mul_le_mul_right hbound hn
    have hEq : Q.card = P.card := by
      by_contra e
      exact hExact.2 (hsmall Q hQ (by omega))
    obtain ⟨T,ht,hDis,hT⟩ := hExact.1
    have hSub : ∀ U ∈ T, U ⊆ R ∪ P := fun U hU => (hT U hU).1
    have hCard : ∀ U ∈ T, U.card = P.card :=
      fun U hU => (congruent_card (hT U hU).2).symm.trans hEq
    have hSat : T.card * P.card = (R ∪ P).card := by rw [ht,harea,Nat.mul_comm]
    have hCover := Friedman17.Exist.saturated_pack_covers hSub hCard hDis hSat
    have hpT : P ∈ T := Friedman17.Exist.equal_area_tiling_contains_right hg hcut hsep hCover
      (fun U hU => ⟨hSub U hU, hCard U hU, walk_connected (congruent_connected hQ (hT U hU).2)⟩)
      (fun U hU V hV hne => hDis hU hV hne)
    exact Bridge.congruent_symmetry (hT P hpT).2

#print axioms distinguish_reservoir
#print axioms hasFrame_transport
end F17.HepAssembly

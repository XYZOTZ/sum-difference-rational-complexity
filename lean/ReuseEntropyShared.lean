import ReuseEntropyProducts

/-! A finite probability-mass bridge for the common-source step of (13).
Every coordinate may see the SAME shared input. We only freeze that input
inside a conditioning cell where its value is actually determined. -/
namespace ReuseEntropy
open scoped BigOperators
noncomputable section

variable {Ω U V S : Type} [Fintype Ω]

/-- Pointwise conditional entropy recoding, not just equality in expectation.
The codes may be different at each chosen atom if the event stays identical
within that atom's conditioning cell. -/
theorem cp_recode_at (p : Law Ω) (X : Ω → U) (Y : Ω → V) (C : Ω → S) (w : Ω)
    (he : ∀ t, C t = C w → (X t = X w ↔ Y t = Y w)) :
    cp p X C w = cp p Y C w := by
  unfold cp
  congr 1
  apply fiber_event
  intro t
  simp only [pair, Prod.mk.injEq]
  exact ⟨fun h => ⟨(he t h.2).mp h.1,h.2⟩, fun h => ⟨(he t h.2).mpr h.1,h.2⟩⟩

theorem cp_constant (p : Law Ω) (v : V) (C : Ω → S) (w : Ω) :
    cp p (fun _ => v) C w = 1 := by
  have h : fiber p (pair (fun _ => v) C) (pair (fun _ => v) C w) = fiber p C (C w) := by
    apply fiber_event
    intro t
    simp [pair]
  simp [cp,h,(fiber_pos p C w).ne']

variable {J T : Type} [Fintype J] [DecidableEq J] [Zero T]

/-- Conditional probability of a single coordinate given the ENTIRE side
vector. Irrelevant coordinates are genuinely summed out using the product
law; no conditional independence hypothesis is required. -/
theorem cp_pi_coordinate (p : J → Law Ω) (K : J → Ω → S) (i : J) (X : Ω → T) (w : J → Ω) :
    cp (piLaw p) (fun t => X (t i)) (fun t k => K k (t k)) w =
      cp (p i) X (K i) (w i) := by
  classical
  let F : J → Ω → T := fun j a => if j = i then X a else 0
  have h : cp (piLaw p) (fun t => X (t i)) (fun t k => K k (t k)) w =
      cp (piLaw p) (fun t j => F j (t j)) (fun t k => K k (t k)) w := by
    apply cp_recode_at
    intro t _
    constructor
    · intro eq
      funext j
      by_cases ej : j = i
      · subst j
        simpa [F] using eq
      · simp [F, ej]
    · intro eq
      simpa [F] using congrFun eq i
  rw [h, cp_piLaw]
  have hi : F i = X := by funext a; simp [F]
  rw [Finset.prod_eq_single i]
  · rw [hi]
  · intro j _ ne
    have hj : F j = fun _ => (0 : T) := by funext a; simp [F, ne]
    rw [hj]
    apply cp_constant
  · simp

/-- The desired shared-source factorization: take a product of coordinate
laws, expose every coordinate's side information, and compute ONE source
from that exposed vector. Arbitrary (possibly singular) row functions may
reuse this same source. The full conditional joint probability equals the
product of the INDIVIDUAL conditional probabilities given the SAME full
side vector, not probabilities under separate source copies. -/
theorem shared_factorization {R : Type} (p : J → Law Ω) (K : J → Ω → S)
    (src : (J → S) → R) (out : J → R → Ω → T) (w : J → Ω) :
    let C := fun (t : J → Ω) j => K j (t j)
    let V := fun j (t : J → Ω) => out j (src (C t)) (t j)
    cp (piLaw p) (fun t j => V j t) C w = ∏ j, cp (piLaw p) (V j) C w := by
  let C := fun (t : J → Ω) j => K j (t j)
  let V := fun j (t : J → Ω) => out j (src (C t)) (t j)
  let F := fun j => out j (src (C w))
  change cp (piLaw p) (fun t j => V j t) C w = ∏ j, cp (piLaw p) (V j) C w
  have h : cp (piLaw p) (fun t j => V j t) C w =
      cp (piLaw p) (fun t j => F j (t j)) C w := by
    apply cp_recode_at
    intro t ht
    simp only [V,F,ht]
  rw [h, cp_piLaw]
  apply Finset.prod_congr rfl
  intro j _
  have hj : cp (piLaw p) (V j) C w = cp (piLaw p) (fun t => F j (t j)) C w := by
    apply cp_recode_at
    intro t ht
    simp only [V,F,ht]
  rw [hj, cp_pi_coordinate]

/-- Head/tail version in exactly the Factors interface used by eq13. The
head can hold the distinguished original plus an independent source; its
side may reveal the latter, and every other block can reuse it. -/
theorem shared_head_factors {R : Type} (p : Option J → Law Ω) (K : Option J → Ω → S)
    (src : (Option J → S) → R) (out : Option J → R → Ω → T) :
    let C := fun (t : Option J → Ω) j => K j (t j)
    let V := fun j (t : Option J → Ω) => out j (src (C t)) (t j)
    Factors (piLaw p) (V none) (fun j => V (some j)) C := by
  let C := fun (t : Option J → Ω) j => K j (t j)
  let V := fun j (t : Option J → Ω) => out j (src (C t)) (t j)
  change Factors (piLaw p) (V none) (fun j => V (some j)) C
  intro w
  change cp (piLaw p) (pair (V none) (fun t j => V (some j) t)) C w =
    cp (piLaw p) (V none) C w * ∏ j, cp (piLaw p) (V (some j)) C w
  have e : cp (piLaw p) (pair (V none) (fun t j => V (some j) t)) C w =
      cp (piLaw p) (fun t j => V j t) C w := by
    apply cp_recode_at
    intro t _
    constructor
    · intro h
      funext j
      cases j with
      | none => exact congrArg Prod.fst h
      | some j => exact congrFun (congrArg Prod.snd h) j
    · intro h
      exact Prod.ext (congrFun h none) (funext fun j => congrFun h (some j))
  rw [e]
  have hh := shared_factorization p K src out w
  change cp (piLaw p) (fun t j => V j t) C w = ∏ j, cp (piLaw p) (V j) C w at hh
  rw [hh, Fintype.prod_option]

#print axioms ReuseEntropy.shared_head_factors
#print axioms ReuseEntropy.cp_recode_at
#print axioms ReuseEntropy.cp_pi_coordinate
#print axioms ReuseEntropy.shared_factorization
end
end ReuseEntropy

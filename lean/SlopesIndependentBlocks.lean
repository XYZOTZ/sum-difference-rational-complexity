import ReuseEntropyShared
import ReuseEntropyNoise
import Mathlib.Tactic

/-! Finite-law interfaces for the actual independent summands of Slopes §§4–5.
All probability laws are explicit. Coordinates may have different support types.
No injectivity is required of image variables or endomorphisms. -/
namespace ReuseEntropy
namespace IndependentBlocks
noncomputable section
open scoped BigOperators
variable {A B X Y K T V G : Type} [Fintype A] [Fintype B]

/-- Functions on different factors, paired rather than applied to a shared atom. -/
def split (x : A → X) (y : B → Y) (w : A × B) : X × Y := (x w.1, y w.2)

def prod (p : Law A) (q : Law B) : Law (A × B) where
  wt := fun w => p.wt w.1 * q.wt w.2
  pos := fun w => mul_pos (p.pos w.1) (q.pos w.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, q.total, mul_one]
    exact p.total

theorem fiber_split (p : Law A) (q : Law B) (x : A → X) (y : B → Y) (a : X) (b : Y) :
    fiber (prod p q) (split x y) (a,b) = fiber p x a * fiber q y b := by
  classical
  unfold fiber
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hx : x i = a <;> by_cases hy : y j = b <;> simp [split, prod, hx, hy]

/-- Equality of the conditioning cells suffices; no equivalence outside the support. -/
theorem cp_side (p : Law A) (x : A → X) (c : A → K) (d : A → T) (w : A)
    (e : ∀ v, c v = c w ↔ d v = d w) : cp p x c w = cp p x d w := by
  unfold cp
  have hn : fiber p (pair x c) (pair x c w) = fiber p (pair x d) (pair x d w) := by
    apply fiber_event
    intro v
    simp only [pair, Prod.mk.injEq, e v]
  rw [hn, fiber_event p e]

theorem H_side (p : Law A) (x : A → X) (c : A → K) (d : A → T)
    (e : ∀ v w, c v = c w ↔ d v = d w) : H p x c = H p x d := by
  unfold H
  apply Finset.sum_congr rfl
  intro w _
  rw [cp_side p x c d w (fun v => e v w)]

theorem cp_left (p : Law A) (q : Law B) (x : A → X) (c : A → K) (d : B → T)
    (w : A × B) : cp (prod p q) (fun t => x t.1) (split c d) w = cp p x c w.1 := by
  have hf : fiber (prod p q) (pair (fun t => x t.1) (split c d))
          (pair (fun t => x t.1) (split c d) w) =
      fiber (prod p q) (split (pair x c) d) (pair x c w.1, d w.2) := by
    apply fiber_event
    intro t
    simp [pair, split, and_assoc]
  unfold cp
  rw [hf, fiber_split]
  change _ / fiber (prod p q) (split c d) (c w.1,d w.2) = _
  rw [fiber_split]
  have nz := (fiber_pos q d w.2).ne'
  field_simp

theorem H_left (p : Law A) (q : Law B) (x : A → X) (c : A → K) (d : B → T) :
    H (prod p q) (fun t => x t.1) (split c d) = H p x c := by
  unfold H
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ j : B, (-p.wt i * Real.log (cp p x c i)) * q.wt j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [cp_left]
      change -(p.wt i * q.wt j) * _ = _
      ring
    _ = _ := by rw [← Finset.mul_sum, q.total, mul_one]

/-- Adding any right-side observation, including a singular function or the
whole right history, leaves the left posterior unchanged. -/
theorem noExtraRight (p : Law A) (q : Law B) (x : A → X) (c : A → K)
    (d : B → T) (v : B → V) :
    NoExtra (prod p q) (fun t => x t.1) (split c d) (fun t => v t.2) := by
  intro w
  calc
    _ = cp (prod p q) (fun t => x t.1) (split c (pair d v)) w := by
      apply cp_side
      intro t
      simp [pair, split, and_assoc]
    _ = _ := by rw [cp_left, cp_left]

variable [AddCommGroup G]

/-- The conditioning-on-the-fresh-summand equality underlying (12), valid
even for arbitrary deterministic recodings of the fresh summand. -/
theorem I_add_right (p : Law A) (q : Law B) (x : A → G) (z : B → G) (c : A → K) (d : B → T) :
    I (prod p q) (fun t => z t.2) (fun t => x t.1 + z t.2) (split c d) =
      H (prod p q) (fun t => x t.1 + z t.2) (split c d) - H p x c := by
  unfold I
  congr 1
  calc
    _ = H (prod p q) (fun t => x t.1) (pair (split c d) (fun t => z t.2)) := by
      apply H_recode
      intro v w e
      have ez : z v.2 = z w.2 := congrArg Prod.snd e
      simp [ez]
    _ = H (prod p q) (fun t => x t.1) (split c d) :=
      H_of_NoExtra _ _ _ _ (noExtraRight p q x c d z)
    _ = _ := H_left _ _ _ _ _

omit [AddCommGroup G] in
/-- Information drop for extra independent noise, with side information on
both blocks; this is the paper's Markov premise, *derived*, not assumed. -/
theorem noiseMarkov_right (p : Law A) (q : Law B) (x : A → X)
    (v : A → G) (n : B → G) (c : A → K) (d : B → T) :
    NoiseMarkov (prod p q) (fun t => x t.1) (fun t => v t.1)
      (fun t => n t.2) (split c d) := by
  intro w
  calc
    _ = cp (prod p q) (fun t => x t.1) (split (pair c v) (pair d n)) w := by
      apply cp_side
      intro t
      simp [pair, split, and_assoc, and_left_comm]
    _ = cp p x (pair c v) w.1 := cp_left _ _ _ _ _ _
    _ = cp (prod p q) (fun t => x t.1) (split (pair c v) d) w :=
      (cp_left _ _ _ _ _ _).symm
    _ = _ := by
      apply cp_side
      intro t
      simp [pair, split, and_assoc, and_comm, and_left_comm]

theorem I_left (p : Law A) (q : Law B) (x : A → X) (v : A → Y) (c : A → K) (d : B → T) :
    I (prod p q) (fun t => x t.1) (fun t => v t.1) (split c d) = I p x v c := by
  unfold I
  rw [H_left]
  congr 1
  calc
    _ = H (prod p q) (fun t => v t.1) (split (pair c x) d) := by
      apply H_side
      intro t w
      simp [pair, split, and_assoc, and_comm]
    _ = _ := H_left _ _ _ _ _

/-- Concrete conditional noise DPI with no Markov, NoExtra, side-invariance
or other Shannon assumptions: the law itself is the independent product. -/
theorem independent_addNoiseDPI (p : Law A) (q : Law B) (x : A → X) (v : A → G)
    (n : B → G) (c : A → K) (d : B → T) :
    I (prod p q) (fun t => x t.1) (fun t => v t.1 + n t.2) (split c d) ≤ I p x v c := by
  exact (addNoiseDPI _ _ _ _ _ (noiseMarkov_right p q x v n c d)).trans_eq (I_left p q x v c d)

#print axioms IndependentBlocks.I_add_right
#print axioms IndependentBlocks.independent_addNoiseDPI
end
end IndependentBlocks
end ReuseEntropy

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-! A finite-support Shannon model for §5 of the slopes manuscript.
No finiteness or injectivity is assumed of the ambient group or the maps.
Positive atom weights model the support (zero-weight outcomes are omitted).
The remaining application-specific hypotheses are visible in the theorem
statements; this is not an unconditional formalization of Lemma E. -/
namespace ReuseEntropy
open scoped BigOperators
noncomputable section

variable {Ω A B D E : Type} [Fintype Ω]

structure Law (Ω : Type) [Fintype Ω] where
  wt : Ω → ℝ
  pos : ∀ w, 0 < wt w
  total : ∑ w, wt w = 1

def fiber (p : Law Ω) (X : Ω → A) (a : A) : ℝ := by
  classical
  exact ∑ w, if X w = a then p.wt w else 0

theorem fiber_pos (p : Law Ω) (X : Ω → A) (w : Ω) :
    0 < fiber p X (X w) := by
  classical
  let f := fun v : Ω => if X v = X w then p.wt v else 0
  have hw : f w = p.wt w := by simp [f]
  have hf : ∀ v ∈ (Finset.univ : Finset Ω), 0 ≤ f v := by
    intro v _
    dsimp [f]
    split_ifs
    · exact (p.pos v).le
    · exact le_rfl
  have h := Finset.single_le_sum hf (Finset.mem_univ w)
  rw [hw] at h
  exact (p.pos w).trans_le h

def pair (X : Ω → A) (C : Ω → B) (w : Ω) : A × B := (X w, C w)

/-- The conditional probability of the *observed* value, so both
numerator and denominator are positive on the chosen support. -/
def cp (p : Law Ω) (X : Ω → A) (C : Ω → B) (w : Ω) : ℝ :=
  fiber p (pair X C) (pair X C w) / fiber p C (C w)

theorem cp_pos (p : Law Ω) (X : Ω → A) (C : Ω → B) (w : Ω) :
    0 < cp p X C w := div_pos (fiber_pos _ _ _) (fiber_pos _ _ _)

/-- Finite Shannon conditional entropy in nats, as expected surprisal. -/
def H (p : Law Ω) (X : Ω → A) (C : Ω → B) : ℝ :=
  ∑ w, (-p.wt w) * Real.log (cp p X C w)

/-- Conditional mutual information, with X playing the source. -/
def I (p : Law Ω) (X : Ω → A) (Y : Ω → B) (C : Ω → D) : ℝ :=
  H p Y C - H p Y (pair C X)

/-- An exact statement of iid pair copies, not just equal marginals or
pairwise independence. The factorization is at EVERY assignment, including
those outside the joint support. -/
def IidCopies {J : Type} [Fintype J] {Ω₀ : Type} [Fintype Ω₀]
    (p : Law Ω) (q : Law Ω₀) (y : Ω₀ → A × B) (Y : J → Ω → A × B) : Prop :=
  ∀ a : J → A × B, fiber p (fun w i => Y i w) a = ∏ i, fiber q y (a i)

/-- Deterministic data processing under a fixed conditioning variable;
postprocessing need not be injective. -/
def DPI (p : Law Ω) : Prop :=
  ∀ {U V T K : Type} (x : Ω → U) (v : Ω → V) (c : Ω → K) (f : V → T),
    I p x (f ∘ v) c ≤ I p x v c

/-- Probability-level conditional independence, in its support form.
At every observed joint tuple the conditional probability factors. -/
def Factors {J : Type} [Fintype J] (p : Law Ω) (x₀ : Ω → A)
    (v : J → Ω → B) (c : Ω → D) : Prop :=
  ∀ w, cp p (pair x₀ (fun t i => v i t)) c w =
    cp p x₀ c w * ∏ i, cp p (v i) c w

theorem H_tuple_of_factors {J : Type} [Fintype J] (p : Law Ω)
    (x₀ : Ω → A) (v : J → Ω → B) (c : Ω → D) (hf : Factors p x₀ v c) :
    H p (pair x₀ (fun t i => v i t)) c = H p x₀ c + ∑ i, H p (v i) c := by
  classical
  have hp (w : Ω) : Real.log (cp p (pair x₀ (fun t i => v i t)) c w) =
      Real.log (cp p x₀ c w) + ∑ i, Real.log (cp p (v i) c w) := by
    rw [hf w, Real.log_mul (cp_pos _ _ _ _).ne'
      (Finset.prod_ne_zero_iff.mpr fun i _ => (cp_pos _ _ _ _).ne'),
      Real.log_prod (fun i _ => (cp_pos _ _ _ _).ne')]
  unfold H
  simp_rw [hp, mul_add, Finset.mul_sum]
  rw [Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

/-- The entropy step in the middle of (13). Factorization is required
only AFTER revealing the source x, not under the side information alone. -/
theorem information_tuple {J : Type} [Fintype J] (p : Law Ω)
    (x : Ω → E) (x₀ : Ω → A) (v : J → Ω → B) (c : Ω → D)
    (hsub : H p (pair x₀ (fun t i => v i t)) c ≤ H p x₀ c + ∑ i, H p (v i) c)
    (hf : Factors p x₀ v (pair c x))
    (h₀ : H p x₀ (pair c x) = H p x₀ c) :
    I p x (pair x₀ (fun t i => v i t)) c ≤ ∑ i, I p x (v i) c := by
  unfold I
  rw [H_tuple_of_factors p x₀ v (pair c x) hf, h₀, Finset.sum_sub_distrib]
  linarith

private theorem telescope (s : ℕ → ℝ) (d : ℝ) (n : ℕ)
    (hd : ∀ t, 1 ≤ t → t ≤ n → d ≤ s (t+1) - s t) :
    (n : ℝ) * d ≤ s (n+1) - s 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := ih (fun t ht htn => hd t ht (Nat.le_trans htn (Nat.le_succ n)))
    have hl := hd (n+1) (Nat.succ_le_succ (Nat.zero_le n)) (Nat.le_refl _)
    rw [Nat.cast_succ, add_mul, one_mul]
    linarith

/-- (12), with its actual lower (telescoping) and upper estimates.
Here s t denotes h_t in the paper. -/
theorem eq12 {L : ℕ} (s : ℕ → ℝ) (h u : ℝ)
    (first : s 1 = h)
    (dec : ∀ t, 1 ≤ t → t ≤ L → s (L+1) - s L ≤ s (t+1) - s t)
    (budget : s (L+1) ≤ h+u) :
    (L : ℝ) * (s (L+1) - s L) ≤ s (L+1) - h ∧ s (L+1) - h ≤ u := by
  constructor
  · simpa only [first] using telescope s (s (L+1) - s L) L dec
  · linarith

variable {G S : Type} [AddCommGroup G] {L : ℕ}

/-- One shared copy, not an i-indexed family of fresh copies. -/
structure Diagram (Ω G S : Type) (L : ℕ) where
  y₀ : Ω → G × S
  y' : Ω → G × S
  block : Fin L → Fin L → Ω → G × S

namespace Diagram
variable (d : Diagram Ω G S L) (α : Fin L → G →+ G)

def z₀ (w : Ω) := (d.y₀ w).1
def z' (w : Ω) := (d.y' w).1
def side₂ (w : Ω) := ((d.y₀ w).2, (d.y' w).2)
def c (w : Ω) := (d.side₂ w, fun (i j : Fin L) => (d.block i j w).2)
def rows (w : Ω) := fun (i j : Fin L) => (d.block i j w).1
def raw (i : Fin L) (w : Ω) := (∑ j, (d.block i j w).1) + d.z' w
def v (i : Fin L) (w : Ω) := α i (d.raw i w)
def tuple := pair d.z₀ (fun w i => d.v α i w)
def totalW (w : Ω) := d.z₀ w + ∑ i, α i (∑ j, (d.block i j w).1)
def bStar (w : Ω) := ∑ i, α i (d.z' w)
def observed (w : Ω) := d.totalW α w + d.bStar α w
def target (w : Ω) := d.z₀ w + d.bStar α w

/-- A single joint-law predicate for the actual labels used in the diagram.
`inl false` is 0, `inl true` is the shared prime, and `inr (i,j)` is
the j-th cell of row i. No fresh prime label can vary with i. -/
def iid {Ω₀ : Type} [Fintype Ω₀] (p : Law Ω) (q : Law Ω₀) (y : Ω₀ → G × S) : Prop :=
  IidCopies (J := Bool ⊕ (Fin L × Fin L)) p q y
    (Sum.elim (fun b => if b then d.y' else d.y₀) (fun ij => d.block ij.1 ij.2))

omit [Fintype Ω] in
theorem observed_eq :
    d.observed α = (fun a : G × (Fin L → G) => a.1 + ∑ i, a.2 i) ∘ d.tuple α := by
  funext w
  simp [observed, totalW, bStar, tuple, pair, v, raw,
    map_add, Finset.sum_add_distrib, add_assoc]

/-- (13). Its first and third comparisons are both instances of the
same deterministic DPI (at summation and at αᵢ respectively). -/
theorem eq13 (p : Law Ω) (dpi : DPI p) (δ : ℝ)
    (hsub : H p (d.tuple α) d.c ≤ H p d.z₀ d.c + ∑ i, H p (d.v α i) d.c)
    (fact : Factors p d.z₀ (d.v α) (pair d.c d.z'))
    (h₀ : H p d.z₀ (pair d.c d.z') = H p d.z₀ d.c)
    (blockMI : ∀ i, I p d.z' (d.raw i) d.c = δ) :
    I p d.z' (d.observed α) d.c ≤ I p d.z' (d.tuple α) d.c ∧
    I p d.z' (d.tuple α) d.c ≤ ∑ i, I p d.z' (d.v α i) d.c ∧
    (∑ i, I p d.z' (d.v α i) d.c) ≤ (L : ℝ) * δ := by
  refine ⟨?_, information_tuple p d.z' d.z₀ (d.v α) d.c hsub fact h₀, ?_⟩
  · rw [d.observed_eq α]
    apply dpi
  · calc
      _ ≤ ∑ _i : Fin L, δ := Finset.sum_le_sum (fun i _ => by
        rw [← blockMI i]
        exact dpi d.z' (d.raw i) d.c (α i))
      _ = _ := by simp

/-- Final assembly of (11). The entropy of the revealed total after fixing
the block inputs, and the entropy after fixing Z', are identified explicitly.
Neither (11) nor the information estimate (13) is a hypothesis. -/
theorem eq11 (p : Law Ω) (_hL : 1 ≤ L) (s : ℕ → ℝ) (h u : ℝ)
    (first : s 1 = h)
    (dec : ∀ t, 1 ≤ t → t ≤ L → s (L+1) - s L ≤ s (t+1) - s t)
    (budget : s (L+1) ≤ h+u)
    (dpi : DPI p)
    (hsub : H p (d.tuple α) d.c ≤ H p d.z₀ d.c + ∑ i, H p (d.v α i) d.c)
    (fact : Factors p d.z₀ (d.v α) (pair d.c d.z'))
    (h₀ : H p d.z₀ (pair d.c d.z') = H p d.z₀ d.c)
    (blockMI : ∀ i, I p d.z' (d.raw i) d.c = s (L+1) - s L)
    (Wbudget : H p (d.totalW α) d.c ≤ h+u)
    (givenPrime : H p (d.observed α) (pair d.c d.z') = H p (d.totalW α) d.c)
    (reveal : H p (d.observed α) (pair d.c d.rows) ≤ H p (d.observed α) d.c)
    (givenRows : H p (d.observed α) (pair d.c d.rows) = H p (d.target α) d.side₂) :
    H p (d.target α) d.side₂ ≤ h+2*u := by
  obtain ⟨b₁,b₂⟩ := eq12 s h u first dec budget
  obtain ⟨j₁,j₂,j₃⟩ := d.eq13 α p dpi (s (L+1) - s L) hsub fact h₀ blockMI
  have hj := j₁.trans (j₂.trans (j₃.trans (b₁.trans b₂)))
  unfold I at hj
  rw [givenPrime] at hj
  linarith
end Diagram

#print axioms ReuseEntropy.H_tuple_of_factors
#print axioms ReuseEntropy.information_tuple
#print axioms ReuseEntropy.eq12
#print axioms ReuseEntropy.Diagram.observed_eq
#print axioms ReuseEntropy.Diagram.eq13
#print axioms ReuseEntropy.Diagram.eq11
end
end ReuseEntropy

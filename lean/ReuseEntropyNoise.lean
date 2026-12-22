import ReuseEntropyShannon

/-! Conditional Markov data processing for adding noise, and a formulation
of the incremental comparison in §5 in terms of one adjacent-copy witness.
All entropies and Markov hypotheses refer to actual finite-law fibers. -/
namespace ReuseEntropy
open scoped BigOperators
noncomputable section
variable {Ω G A B C : Type} [Fintype Ω]

def NoExtra (p : Law Ω) (x : Ω → A) (c : Ω → B) (v : Ω → C) : Prop :=
  ∀ w, cp p x (pair c v) w = cp p x c w

theorem H_of_NoExtra (p : Law Ω) (x : Ω → A) (c : Ω → B) (v : Ω → C)
    (hh : NoExtra p x c v) : H p x (pair c v) = H p x c := by
  unfold H
  apply Finset.sum_congr rfl
  intro w _
  rw [hh w]

/-- The observed source posterior is unchanged by additionally observing
the noise when the previous observation and the refined side are known. -/
def NoiseMarkov (p : Law Ω) (x : Ω → A) (v n : Ω → G) (k : Ω → C) : Prop :=
  ∀ w, cp p x (pair k (pair v n)) w = cp p x (pair k v) w

theorem addNoiseDPI [Add G] (p : Law Ω) (x : Ω → A) (v n : Ω → G) (k : Ω → C)
    (hm : NoiseMarkov p x v n k) : I p x (fun w => v w + n w) k ≤ I p x v k := by
  have h := dpi_of_conditioning p (conditioning p) x (pair v n) k (fun a => a.1 + a.2)
  apply h.trans
  rw [I_symmetry p x (pair v n) k, I_symmetry p x v k]
  have e : H p x (pair k (pair v n)) = H p x (pair k v) := by
    unfold H
    apply Finset.sum_congr rfl
    intro w _
    rw [hm w]
  simp [I,e]

variable {D : Type}

/-- In the paper one first adds the side of the fresh copy to the
conditioning, and only then adds noise to the observation. This exact
ordering is recorded by separate `side` and `markov` hypotheses. -/
theorem increment_step [Add G] (p : Law Ω) (x : Ω → A) (v n : Ω → G)
    (k : Ω → C) (snew : Ω → D) (a b c : ℝ)
    (old : I p x v k = b - a)
    (side : I p x v (pair k snew) = I p x v k)
    (markov : NoiseMarkov p x v n (pair k snew))
    (newMI : I p x (fun w => v w + n w) (pair k snew) = c - b) :
    c - b ≤ b - a := by
  have h := addNoiseDPI p x v n (pair k snew) markov
  rw [newMI, side, old] at h
  exact h

/-- Adjacent comparisons suffice for the decreasing-increment input in
(12); no comparison with the last increment is assumed here. -/
theorem last_increment (s : ℕ → ℝ) {L : ℕ}
    (adj : ∀ i, 1 ≤ i → i < L → s (i+2) - s (i+1) ≤ s (i+1) - s i) :
    ∀ t, 1 ≤ t → t ≤ L → s (L+1) - s L ≤ s (t+1) - s t := by
  intro t ht hL
  have h : ∀ k, t+k ≤ L → s (t+k+1)-s (t+k) ≤ s (t+1)-s t := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have h₁ : 1 ≤ t+k := by omega
      have h₂ : t+k < L := by omega
      exact (adj (t+k) h₁ h₂).trans (ih (Nat.le_of_lt h₂))
  have e : t + (L-t) = L := by omega
  simpa only [e] using h (L-t) (by omega)

/-- Final assembly over actual Shannon entropy. There is no generic
information-theory premise left. Only the explicit paper-specific
probability identities, adjacent-increment comparison and list budgets
need to be supplied. -/
theorem Diagram.eq11_shannon {T S : Type} [AddCommGroup T] {L : ℕ}
    (d : Diagram Ω T S L) (α : Fin L → T →+ T) (p : Law Ω) (hL : 1 ≤ L)
    (s : ℕ → ℝ) (u : ℝ)
    (adj : ∀ i, 1 ≤ i → i < L → s (i+2) - s (i+1) ≤ s (i+1) - s i)
    (budget : s (L+1) ≤ s 1 + u)
    (fact : Factors p d.z₀ (d.v α) (pair d.c d.z'))
    (h₀ : NoExtra p d.z₀ d.c d.z')
    (blockMI : ∀ i, I p d.z' (d.raw i) d.c = s (L+1) - s L)
    (Wbudget : H p (d.totalW α) d.c ≤ s 1 + u)
    (dropPrime : NoExtra p (d.totalW α) d.c d.z')
    (dropRows : ∀ w, cp p (d.target α) (pair d.c d.rows) w = cp p (d.target α) d.side₂ w) :
    H p (d.target α) d.side₂ ≤ s 1 + 2*u := by
  apply d.eq11_of_conditioning α p hL s (s 1) u rfl (last_increment s adj) budget
    (conditioning p) fact (H_of_NoExtra _ _ _ _ h₀) blockMI Wbudget
    (H_of_NoExtra _ _ _ _ dropPrime)
  unfold H
  apply Finset.sum_congr rfl
  intro w _
  rw [dropRows w]

#print axioms ReuseEntropy.Diagram.eq11_shannon
#print axioms ReuseEntropy.addNoiseDPI
#print axioms ReuseEntropy.increment_step
#print axioms ReuseEntropy.last_increment
end
end ReuseEntropy

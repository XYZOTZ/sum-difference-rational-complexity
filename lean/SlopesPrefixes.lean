import SlopesAuxState
import SlopesDiminishing
namespace SlopesFinite.State
open ReuseEntropy IndependentBlocks
noncomputable section
variable {G : Type} [AddCommGroup G]
attribute [local instance] State.finite

/-- Prefix already contains one copy; n records the number added since.
Every added observation and all of its side information are independent. -/
def iidPrefix (Y : State G) : ℕ → State G
  | 0 => Y
  | n+1 => sum (AddMonoidHom.id G) (iidPrefix Y n) Y

theorem iidPrefix_diminishing (Y : State G) (n : ℕ) :
    h (iidPrefix Y (n+2))-h (iidPrefix Y (n+1)) ≤ h (iidPrefix Y (n+1))-h (iidPrefix Y n) := by
  let U := iidPrefix Y n
  exact diminishing U.law Y.law Y.law U.value Y.value Y.value U.side Y.side Y.side

/-- Inequality (12), first half, with no abstract real sequence or
monotonicity assumptions. s(t) is the entropy of t genuine iid draws
for t at least one. -/
theorem eq12_prefix (Y : State G) (L : ℕ) :
    (L:ℝ)*(h (iidPrefix Y L)-h (iidPrefix Y (L-1))) ≤ h (iidPrefix Y L)-h Y := by
  let s := fun t => h (iidPrefix Y (t-1))
  have ad : ∀ i, 1 ≤ i → i < L → s (i+2)-s (i+1) ≤ s (i+1)-s i := by
    intro i hi _
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    simpa [s] using iidPrefix_diminishing Y j
  have h0 : s 1 = h Y := rfl
  have h1 : s (L+1) ≤ h Y + (s (L+1)-h Y) := by linarith
  have hq := (eq12 s (h Y) (s (L+1)-h Y) h0 (last_increment s ad) h1).1
  simpa [s] using hq

#print axioms SlopesFinite.State.eq12_prefix
end
end SlopesFinite.State

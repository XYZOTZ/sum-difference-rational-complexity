import Mathlib

/-! Slopes §8: logarithmic step, explicit constants, and injection of a
grid with no short difference ratio. Positive characteristic is allowed. -/
set_option autoImplicit false
namespace DotComb.Slopes
open Finset

theorem many_steps (a : Nat → ℝ) (l n : Nat) (u : ℝ) (hu : 0<u)
    (h : ∀ j, l≤j → j<l+n → u*a j < a (j+1)) (hn : 0<n) :
    u^n*a l < a (l+n) := by
  cases n with
  | zero => omega
  | succ n =>
    induction n with
    | zero => simpa using h l le_rfl (by omega)
    | succ n ih =>
      have prev := ih (fun j hj hi => h j hj (by omega)) (by omega)
      have last := h (l+(n+1)) (by omega) (by omega)
      calc
        _ = u*(u^(n+1)*a l) := by rw [pow_succ];ring
        _ < u*a (l+(n+1)) := mul_lt_mul_of_pos_left prev hu
        _ < _ := last

theorem good_adjacent (a : Nat → ℝ) (l : Nat) (hl : 0<l) (u : ℝ) (hu : 0<u)
    (h : a (2*l) ≤ u^l*a l) :
    ∃ j, l≤j ∧ j<2*l ∧ a (j+1) ≤ u*a j := by
  by_contra hn
  push Not at hn
  have hh := many_steps a l l u hu (fun j hj hi => hn j hj (by omega)) hl
  rw [← two_mul] at hh;linarith

theorem log_step (N : Nat → ℕ) (k l : Nat) (hl : 0<l)
    (pos : ∀ j, 0<N j)
    (dbl : N (2*l) ≤ (N l) ^ (2^(5*k+1))) :
    ∃ j, l≤j ∧ j<2*l ∧ Real.log (N (j+1):ℝ) ≤
        Real.exp (((5*k+1:Nat):ℝ)*Real.log 2 / l) * Real.log (N j:ℝ) := by
  let z := Real.exp (((5*k+1:Nat):ℝ)*Real.log 2 / l)
  apply good_adjacent (fun j => Real.log (N j:ℝ)) l hl z (Real.exp_pos _)
  have hl' : (l:ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  have e : z^l=(2:ℝ)^(5*k+1) := by
    dsimp [z]
    rw [←Real.exp_nat_mul, show (l:ℝ)*(((5*k+1:Nat):ℝ)*Real.log 2 / l)=
      ((5*k+1:Nat):ℝ)*Real.log 2 by field_simp,Real.exp_nat_mul,Real.exp_log (by norm_num)]
  have nl : 0 < (N (2*l):ℝ) := by exact_mod_cast pos (2*l)
  have db : (N (2*l):ℝ) ≤ (N l:ℝ)^(2^(5*k+1)) := by exact_mod_cast dbl
  rw [e]
  have norm := Real.log_le_log nl db
  rwa [Real.log_pow,Nat.cast_pow,Nat.cast_ofNat] at norm

def linear {F : Type*} [Field F] (s : F) (xy : F×F) := xy.1+s*xy.2

/-- The absence assumption is exactly what minimum ratio complexity >d
says after taking all numerators and denominators from the degree-d box. -/
theorem grid_inj {F : Type*} [Field F] {A B : Finset F} (s : F)
    (sub : ∀ x∈A,∀ y∈A,x-y∈B)
    (noratio : ∀ u∈B,∀ v∈B,v≠0 → s≠u/v) :
    Set.InjOn (linear s) (A.product A : Finset (F×F)) := by
  intro p hp q hq eqn
  obtain ⟨a,b⟩ := p;obtain ⟨x,y⟩ := q
  obtain ⟨aA,bA⟩ := mem_product.mp hp
  obtain ⟨xA,yA⟩ := mem_product.mp hq
  change a+s*b=x+s*y at eqn
  by_cases hy : y=b
  · subst y
    exact Prod.ext (add_right_cancel eqn) rfl
  · have hn : y-b≠0 := sub_ne_zero.mpr hy
    have eqDiv : s=(a-x)/(y-b) := (eq_div_iff hn).2 (by linear_combination -eqn)
    exact (noratio _ (sub _ aA _ xA) _ (sub _ yA _ bA) hn eqDiv).elim

theorem grid_image_card {F : Type*} [Field F] [DecidableEq F] (A B : Finset F) (s : F)
    (sub : ∀ x∈A,∀ y∈A,x-y∈B) (noratio : ∀ u∈B,∀ v∈B,v≠0 → s≠u/v) :
    ((A.product A).image (linear s)).card=A.card^2 := by
  rw [Finset.card_image_of_injOn (grid_inj s sub noratio)]
  change (A ×ˢ A).card = A.card^2
  rw [Finset.card_product,pow_two]

end DotComb.Slopes

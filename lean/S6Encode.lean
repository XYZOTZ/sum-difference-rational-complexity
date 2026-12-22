import Mathlib

/-! Coordinate blocks for doubling total degree. Exp k n is literally the
set of all nonnegative exponent vectors with total degree at most n. -/
set_option autoImplicit false
namespace DotComb.Slopes
open Finset
noncomputable section

abbrev Exp (k n : Nat) := {v : Fin k → Nat // ∑ i,v i ≤ n}

lemma coord_le {k n : Nat} (e : Exp k n) (i : Fin k) : e.val i ≤ n :=
  (single_le_sum (fun j _ => Nat.zero_le (e.val j)) (mem_univ i)).trans e.property

instance expFinite (k n : Nat) : Finite (Exp k n) := by
  let f (e : Exp k n) (i : Fin k) : Fin (n+1) := ⟨e.val i,by have := coord_le e i;omega⟩
  exact Finite.of_injective f (fun x y h => Subtype.ext (funext (fun i => congrArg Fin.val (congrFun h i))))

instance expFintype (k n : Nat) : Fintype (Exp k n) := Fintype.ofFinite _

def tokens {k n : Nat} (v : Exp k n) : Multiset (Option (Fin k)) :=
  (∑ i : Fin k,Multiset.replicate (v.val i) (some i)) + Multiset.replicate (n-∑ i,v.val i) none

lemma token_card {k n : Nat} (v : Exp k n) : (tokens v).card = n := by
  simp only [tokens,Multiset.card_add,Multiset.card_replicate,Multiset.card_sum]
  have := v.property;omega

lemma token_count {k n : Nat} (v : Exp k n) (i : Fin k) :
    (tokens v).count (some i) = v.val i := by
  let m : Multiset (Option (Fin k)) →+ ℕ := {toFun := fun w => w.count (some i), map_zero' := by simp, map_add' := by simp}
  change m (tokens v) = v.val i
  rw [tokens,map_add,map_sum]
  simp [m,Multiset.count_replicate]

def embedSym {k n : Nat} (v : Exp k n) : Sym (Option (Fin k)) n := ⟨tokens v,token_card v⟩

theorem degree_card (k n : Nat) : Fintype.card (Exp k n) ≤ (k+n).choose n := by
  have hinj : Function.Injective (@embedSym k n) := by
    intro x y h
    apply Subtype.ext; funext i
    have h' := congrArg (fun w : Sym (Option (Fin k)) n => w.val.count (some i)) h
    simpa only [embedSym,token_count] using h'
  have bound := Fintype.card_le_of_injective _ hinj
  rw [Sym.card_sym_eq_choose] at bound
  simpa [show k+1+n-1=k+n by omega] using bound

theorem coarse_count (k : Nat) : Fintype.card (Exp k (4*k)) ≤ 2^(5*k) := by
  have h := (degree_card k (4*k)).trans (Nat.choose_le_two_pow _ _)
  rwa [show k+4*k=5*k by omega] at h

theorem block_arithmetic (k l : Nat) (hp : 0<k) (hk : k≤l) :
    0<l/k ∧ k*(l/k)≤l ∧ l < 2*(k*(l/k)) := by
  have q := Nat.div_pos hk hp
  have lower := Nat.mul_div_le l k
  have rem := Nat.mod_lt l hp
  have eql := Nat.mod_add_div l k
  have sm := Nat.mul_le_mul_left k (show 1 ≤ l/k by omega)
  refine ⟨q,by omega,?_⟩
  simp only [Nat.mul_one] at sm;omega

/-- This integer estimate does not assert a field has characteristic zero. -/
theorem split_degrees {k l : Nat} (hp : 0<k) (hk : k≤l) (v : Exp k (2*l)) :
    (∑ i, v.val i % (l/k)) ≤ l ∧ (∑ i, v.val i / (l/k)) ≤ 4*k := by
  obtain ⟨qpos,qprod,dbl⟩:=block_arithmetic k l hp hk
  constructor
  · calc _ ≤ ∑ _ : Fin k,l/k := sum_le_sum (fun i _ => (Nat.mod_lt _ qpos).le)
         _ ≤ _ := by simpa using qprod
  · have scale : (l/k) * (∑ i, v.val i / (l/k)) ≤ 2*l := by
      rw [mul_sum]
      exact (sum_le_sum (fun i _ => by simpa [Nat.mul_comm] using Nat.mul_div_le (v.val i) (l/k))).trans v.property
    have big : 2*l ≤ (l/k)*(4*k) := by nlinarith
    exact Nat.le_of_mul_le_mul_left (scale.trans big) qpos

/-- Euclidean splitting of ordinary coefficients, without reducing mod the
characteristic first. Both pieces include their boundary ±B. -/
theorem split_integer (B : ℤ) (pos : 0<B) (z : ℤ) (hb : |z|≤B^2) :
    ∃ u v : ℤ, |u|≤B ∧ |v|≤B ∧ z=u+B*v := by
  refine ⟨z%B,z/B,?_,?_,?_⟩
  · rw [abs_of_nonneg (Int.emod_nonneg _ (by omega))]; exact (Int.emod_lt_of_pos _ pos).le
  · obtain ⟨h₁,h₂⟩:=abs_le.mp hb
    apply abs_le.mpr
    constructor
    · apply (Int.le_ediv_iff_mul_le pos).2; nlinarith
    · apply Int.le_of_lt_add_one
      apply (Int.ediv_lt_iff_lt_mul pos).2
      nlinarith
  · exact (Int.emod_add_mul_ediv z B).symm

end
end DotComb.Slopes

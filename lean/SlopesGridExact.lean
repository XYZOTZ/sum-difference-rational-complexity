import SlopesWorstGridTest

/-! Optional new finite-size refinement not needed for (17). For a reciprocal
source slope on the denominator grid the *exact* cardinality is known, even
when p is composite. This does not alter the limit in (17). -/
namespace DotLean.WorstGrid
open Finset SlopesFinite DotComb.Slopes DotComb.GridEntropy
noncomputable section

theorem full_integer_interval (p m : ℕ) (hp : 0<p) (hm : p≤ m) (n : ℕ)
    (hn : n < (p+1)*(m-1)+1) :
    ∃ v : Sample m, p*v.1.val+v.2.val=n := by
  have mp : 0 < m := lt_of_lt_of_le hp hm
  by_cases h : n/p < m
  · refine ⟨(⟨n/p,h⟩,⟨n%p,(Nat.mod_lt n hp).trans_le hm⟩),?_⟩
    exact Nat.div_add_mod n p
  · have low : (m-1)*p ≤ n := (Nat.le_div_iff_mul_le hp).mp (by omega : m-1≤n/p)
    rw [Nat.mul_comm] at low
    have high : n ≤ p*(m-1)+(m-1) := by simpa [Nat.add_mul] using (Nat.le_of_lt_succ hn)
    have hy : n-p*(m-1) < m := by omega
    refine ⟨(⟨m-1,by omega⟩,⟨n-p*(m-1),hy⟩),?_⟩
    change p*(m-1)+(n-p*(m-1))=n
    omega

/-- No-overlap/gap count for the *known* slope 1/p, exact for p≤ m. -/
theorem reciprocal_card_exact (p m : ℕ) (hp : 0<p) (hm : p≤ m) :
    (support (proj (some (1/(p:ℚ))) ∘ (xy : Sample m → ℚ×ℚ))).card =
      (p+1)*(m-1)+1 := by
  classical
  letI : DecidableEq ℚ := Classical.decEq ℚ
  let f (n : ℕ) := (n:ℚ)/(p:ℚ)
  let L := (p+1)*(m-1)+1
  have p0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have val (v : Sample m) : proj (some (1/(p:ℚ))) (xy v) = f (p*v.1.val+v.2.val) := by
    dsimp [proj,xy,f]
    push_cast;field_simp
  have eq : support (proj (some (1/(p:ℚ))) ∘ (xy : Sample m → ℚ×ℚ)) =
       (range L).image f := by
    ext z
    constructor
    · intro hz
      obtain ⟨v,rfl⟩ := (mem_support _ _).mp hz
      refine mem_image.mpr ⟨_,mem_range.mpr ?_,(val v).symm⟩
      let a := v.1.val
      let b := v.2.val
      have h1 : a ≤ m-1 := by have := v.1.isLt;dsimp [a];omega
      have h2 : b ≤ m-1 := by have := v.2.isLt;dsimp [b];omega
      change p*a+b < (p+1)*(m-1)+1
      have lo := Nat.add_le_add (Nat.mul_le_mul_left p h1) h2
      rw [Nat.add_mul,one_mul]
      omega
    · intro hz
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
      obtain ⟨v,e⟩ := full_integer_interval p m hp hm n (mem_range.mp hn)
      exact (mem_support _ _).mpr ⟨v,(val v).trans (congrArg f e)⟩
  have inj : Function.Injective f := by
    intro x y h
    change (x:ℚ)/(p:ℚ)=(y:ℚ)/(p:ℚ) at h
    exact_mod_cast (div_left_inj' p0).mp h
  rw [eq,card_image_of_injective _ inj,card_range]

theorem one_one_den_grid (T : ℕ) (ht : 0<T) :
    let p := Worst.p T (0:Fin 1)
    let m := Worst.M (k:=1) T 1
    let t := Worst.s (k:=1) T 1
    Function.Injective (proj (some t) ∘ (xy : Sample m → ℚ×ℚ)) ∧
    (support (proj (some (1/(p:ℚ))) ∘ (xy : Sample m → ℚ×ℚ))).card = m*m := by
  dsimp only
  refine ⟨grid_injective _ (Worst.exact_denominator _ _ (by decide)),?_⟩
  have eq : Worst.M (k:=1) T 1 = Worst.p T (0:Fin 1) := by simp [Worst.M]
  rw [eq,reciprocal_card_exact _ _ (Nat.zero_lt_of_lt (Worst.p_large ht _)) le_rfl]
  obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt (Worst.p_large ht (0:Fin 1))))
  rw [hl]
  simp only [Nat.succ_sub_one,Nat.succ_eq_add_one];ring

end
end DotLean.WorstGrid

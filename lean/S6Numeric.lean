import S6Steps
/-! §8 endpoint constants; no decimal approximations to log 2 are needed. -/
set_option autoImplicit false
namespace DotComb.Slopes

lemma floor_bounds (k d : Nat) (hd : 8*(k+1)≤d) :
    let l := (d-1)/2
    0<l ∧ k≤l ∧ 2*l<d ∧ d≤2*l+2 ∧ 4*k+3≤l := by dsimp only;omega

theorem ratio_lower (c h h' : ℝ) (k d : Nat) (hd : 8*(k+1)≤d)
    (pos : 0<h) (c0 : 0≤c) (test : 2*h ≤ c*h')
    (small : h' ≤ Real.exp (((5*k+1:Nat):ℝ)*Real.log 2 / (((d-1)/2 : Nat):ℝ)) * h) :
    2-21*((k:ℝ)+1)/d ≤ c := by
  let l := (d-1)/2
  obtain ⟨lp,_,_,du,big⟩ := floor_bounds k d hd
  have lp' : 0 < (l:ℝ) := by exact_mod_cast lp
  have dp' : 0 < (d:ℝ) := by exact_mod_cast (show 0<d by omega)
  let t := ((5*k+1:Nat):ℝ)*Real.log 2 / l
  have ce : 2≤c*Real.exp t := by
    apply le_of_mul_le_mul_right (a:=h) _ pos
    calc 2*h ≤ c*h' := test
         _ ≤ c*(Real.exp t*h) := mul_le_mul_of_nonneg_left small c0
         _ = _ := by ring
  have cdown : 2*Real.exp (-t) ≤ c := by
    rw [Real.exp_neg]
    calc _ ≤ (c*Real.exp t)*(Real.exp t)⁻¹ :=
            mul_le_mul_of_nonneg_right ce (inv_nonneg.mpr (Real.exp_pos _).le)
         _ = _ := by field_simp
  have lin := Real.add_one_le_exp (-t)
  have logle : Real.log 2 ≤ 1 := by have z:=Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2);linarith
  have fac : (0:ℝ) ≤ (5*k+1:Nat) := by positivity
  have times := mul_le_mul_of_nonneg_left logle fac
  have tbound : t ≤ ((5*k+1:Nat):ℝ)/l := div_le_div_of_nonneg_right (by simpa using times) lp'.le
  have dl : (d:ℝ)≤2*(l:ℝ)+2 := by exact_mod_cast du
  have low : (4:ℝ)*k+3≤l := by exact_mod_cast big
  have kn : (0:ℝ)≤ k := Nat.cast_nonneg _
  have scale : 2*(((5*k+1:Nat):ℝ)/l) ≤ 21*((k:ℝ)+1)/d := by
    rw [←mul_div_assoc,div_le_div_iff₀ lp' dp']
    push_cast
    have x := mul_le_mul_of_nonneg_left dl (show 0≤2*((5:ℝ)*k+1) by positivity)
    nlinarith only [x,low,lp'.le,kn,mul_nonneg kn lp'.le]
  linarith only [tbound,scale,cdown,lin]

/-- The non-asymptotic lower bound alone gives 2 in the D=∞ case. -/
theorem unbounded_lower (c K : ℝ) (K0 : 0≤K) (bound : ∀ n : Nat,0<n → 2-K/n≤c) :
    2≤c := by
  by_contra! h
  have pos : 0<2-c := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (K/(2-c)+1)
  have n0 : 0<(n:ℝ) := by have := div_nonneg K0 pos.le;linarith
  have z := bound n (by exact_mod_cast n0)
  have sm := (div_lt_iff₀ pos).mp (show K/(2-c)<(n:ℝ) by linarith)
  have := (div_lt_iff₀ n0).mpr (show K < (2-c)*n by linarith only [sm, mul_comm (n:ℝ) (2-c)])
  linarith

end DotComb.Slopes

import SlopesLemmaE
/-! Arbitrary nonnegative finite probability tables: zero-probability input
atoms are allowed, and the conclusion is expressed on their original,
untrimmed product spaces. No positivity or full-support assumption remains. -/
namespace SlopesFinite.ZeroMass
open ReuseEntropy
open scoped BigOperators
noncomputable section
variable {A B X S J G : Type} [Fintype A] [Fintype B] [Fintype J] [DecidableEq J]

def rawFiber (q : A → ℝ) (x : A → X) (v : X) : ℝ := by
  classical
  exact ∑ w, if x w = v then q w else 0

def rawCp (q : A → ℝ) (x : A → X) (s : A → S) (w : A) :=
  rawFiber q (pair x s) (pair x s w) / rawFiber q s (s w)

/-- Zero-mass atoms contribute zero; values of the quotient at an empty
conditioning cell therefore impose no convention on positive-mass atoms. -/
def rawH (q : A → ℝ) (x : A → X) (s : A → S) :=
  ∑ w, (-q w) * Real.log (rawCp q x s w)

theorem sum_embed (e : A ↪ B) (g : B → ℝ) (zero : ∀ y, y ∉ Set.range e → g y = 0) :
    ∑ i, g (e i) = ∑ j, g j := by
  classical
  let t := embedCompl e
  have h := t.sum_comp g
  rw [Fintype.sum_sum_type] at h
  have hc : (∑ u : {j : B // j ∉ Set.range e}, g (t (.inr u))) = 0 :=
    Finset.sum_eq_zero (fun u _ => zero u.val u.property)
  rw [hc,add_zero] at h
  exact h

theorem raw_fiber_trim (p : Law A) (q : B → ℝ) (e : A ↪ B)
    (hw : ∀ w, p.wt w = q (e w)) (hz : ∀ y, y ∉ Set.range e → q y = 0)
    (x : B → X) (a : X) : fiber p (x ∘ e) a = rawFiber q x a := by
  classical
  unfold fiber rawFiber
  simp only [Function.comp_apply,hw]
  exact sum_embed e (fun y => if x y = a then q y else 0) (by intro y hy; simp [hz y hy])

theorem raw_H_trim (p : Law A) (q : B → ℝ) (e : A ↪ B)
    (hw : ∀ w, p.wt w = q (e w)) (hz : ∀ y, y ∉ Set.range e → q y = 0)
    (x : B → X) (s : B → S) : H p (x ∘ e) (s ∘ e) = rawH q x s := by
  have hh (w : A) : cp p (x ∘ e) (s ∘ e) w = rawCp q x s (e w) := by
    change fiber p ((pair x s) ∘ e) _ / fiber p (s ∘ e) _ = _
    rw [raw_fiber_trim p q e hw hz,raw_fiber_trim p q e hw hz]
    rfl
  unfold H rawH
  simp only [hh, hw]
  exact sum_embed e (fun y => (-q y)*Real.log (rawCp q x s y)) (by intro y hy; simp [hz y hy])

abbrev Active (q : A → ℝ) := {w : A // 0 < q w}
noncomputable instance activeFintype (q : A → ℝ) : Fintype (Active q) :=
  Fintype.ofFinite _

def incl (q : A → ℝ) : Active q ↪ A := ⟨Subtype.val,Subtype.val_injective⟩
omit [Fintype A] in
theorem zero_off (q : A → ℝ) (nn : ∀ i, 0 ≤ q i) (i : A) (h : i ∉ Set.range (incl q)) :
    q i = 0 := by
  by_contra ne
  exact h ⟨⟨i,lt_of_le_of_ne (nn i) (Ne.symm ne)⟩,rfl⟩

def trimmed (q : A → ℝ) (nn : ∀ i, 0 ≤ q i) (norm : ∑ i, q i = 1) : Law (Active q) where
  wt := fun w => q w.val
  pos := fun w => w.property
  total := (sum_embed (incl q) q (zero_off q nn)).trans norm

def incl2 (q : A → ℝ) : (Active q × Active q) ↪ A × A where
  toFun w := (w.1.val,w.2.val)
  inj' := by intro w v h; exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

def inclPi (q : A → ℝ) : (J → Active q) ↪ (J → A) where
  toFun w j := (w j).val
  inj' := by intro w v h; exact funext fun i => Subtype.ext (congrFun h i)

variable [AddCommGroup G]
/-- (11) on the *original finite spaces*, allowing zero atom weights.
The only probability premises are nonnegativity and total mass one. -/
theorem lemmaE_nonnegative (q : A → ℝ) (nn : ∀ i, 0 ≤ q i) (norm : ∑ i, q i = 1)
    (z : A → G) (s : A → S) (b : J → G →+ G) (L : ℕ) (α : Fin L → G →+ G)
    (hL : 1 ≤ L) (slot : (Fin (L+1) ⊕ Fin L × Fin L) ↪ J)
    (ids : ∀ i, b (slot (.inl i)) = AddMonoidHom.id G)
    (rows : ∀ i j, b (slot (.inr (i,j))) = α i) :
    rawH (fun w : A × A => q w.1 * q w.2) (fun w => z w.1 + ∑ i, α i (z w.2)) (IndependentBlocks.split s s) ≤
      rawH q z s + 2*(rawH (fun w : J → A => ∏ j, q (w j))
        (fun w => ∑ j, b j (z (w j))) (fun w j => s (w j)) - rawH q z s) := by
  let p := trimmed q nn norm
  have hp : ∀ w : A × A, w ∉ Set.range (incl2 q) → q w.1*q w.2 = 0 := by
    intro w h
    by_contra ne
    have hh := mul_ne_zero_iff.mp ne
    exact h ⟨(⟨w.1,lt_of_le_of_ne (nn _) hh.1.symm⟩,⟨w.2,lt_of_le_of_ne (nn _) hh.2.symm⟩),rfl⟩
  have hj : ∀ w : J → A, w ∉ Set.range (inclPi (J := J) q) → (∏ j, q (w j)) = 0 := by
    classical
    intro w h
    by_contra ne
    have hh := Finset.prod_ne_zero_iff.mp ne
    exact h ⟨fun j => ⟨w j, lt_of_le_of_ne (nn _) (hh j (Finset.mem_univ j)).symm⟩,rfl⟩
  have hbase := raw_H_trim p q (incl q) (fun _ => rfl) (zero_off q nn) z s
  have htwo := raw_H_trim (IndependentBlocks.prod p p) (fun w : A × A => q w.1*q w.2) (incl2 q)
    (fun _ => rfl) hp (fun w => z w.1 + ∑ i, α i (z w.2)) (IndependentBlocks.split s s)
  have hlist := raw_H_trim (piLaw (fun _ : J => p)) (fun w : J → A => ∏ i, q (w i)) (inclPi q)
    (fun _ => rfl) hj (fun w => ∑ i, b i (z (w i))) (fun w i => s (w i))
  rw [← hbase,← htwo,← hlist]
  exact lemmaE p (z ∘ incl q) (s ∘ incl q) b L α hL slot ids rows

#print axioms SlopesFinite.ZeroMass.lemmaE_nonnegative
end
end SlopesFinite.ZeroMass

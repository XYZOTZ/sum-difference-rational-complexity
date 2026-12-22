import SlopesPrefixArrays
import SlopesSharedRegress

/-! Main E construction. The head contains both the distinguished original
and the one fresh input; each row is its own independent array. -/
namespace SlopesFinite.Grid
open ReuseEntropy IndependentBlocks
open scoped BigOperators
noncomputable section
variable {A G S : Type} [Fintype A] [AddCommGroup G] {L : ℕ}

abbrev Rows (A : Type) (L : ℕ) := Fin L → Fin L → A
abbrev Sample (A : Type) (L : ℕ) := (A × A) × Rows A L
def rowLaw (p : Law A) (L : ℕ) := piLaw (fun _ : Fin L => p)
def rowsLaw (p : Law A) (L : ℕ) := piLaw (fun _ : Fin L => rowLaw p L)
def law (p : Law A) (L : ℕ) := prod (prod p p) (rowsLaw p L)
def D (z : A → G) (s : A → S) (L : ℕ) : Diagram (Sample A L) G S L where
  y₀ := fun t => (z t.1.1,s t.1.1)
  y' := fun t => (z t.1.2,s t.1.2)
  block := fun i j t => (z (t.2 i j),s (t.2 i j))
def rs (s : A → S) (u : Fin L → A) := fun j => s (u j)
def cs (s : A → S) (u : Rows A L) := fun i => rs s (u i)
def rz (z : A → G) (u : Rows A L) := fun i j => z (u i j)

theorem dropRows (p : Law A) (z : A → G) (s : A → S) (α : Fin L → G →+ G) :
    let d := D z s L
    ∀ w, cp (law p L) (d.target α) (pair d.c d.rows) w = cp (law p L) (d.target α) d.side₂ w := by
  let x := fun (u : A × A) => z u.1 + ∑ i, α i (z u.2)
  let k := split s s
  let rr := rowsLaw p L
  dsimp only
  intro w
  calc
    _ = cp (prod (prod p p) rr) (fun v => x v.1) (split k (pair (cs s) (rz z))) w := by
      apply cp_side
      intro t
      change ((k t.1,cs s t.2),rz z t.2) = ((k w.1,cs s w.2),rz z w.2) ↔ (k t.1,cs s t.2,rz z t.2) = (k w.1,cs s w.2,rz z w.2)
      simp only [Prod.mk.injEq]; tauto
    _ = cp (prod p p) x k w.1 := cp_left _ _ _ _ _ _
    _ = cp (prod (prod p p) rr) (fun v => x v.1) (split k (fun _ => ())) w :=
      (cp_left _ _ _ _ _ _).symm
    _ = _ := by
      apply cp_side
      intro t
      change (k t.1,()) = (k w.1,()) ↔ k t.1 = k w.1
      simp

omit [AddCommGroup G] in
theorem headPrime (p : Law A) (z : A → G) (s : A → S) :
    let d := D z s L
    NoExtra (law p L) d.z₀ d.c d.z' := by
  let k := split s s
  let zp := fun (u : A × A) => z u.2
  let z0 := fun (u : A × A) => z u.1
  let rr := rowsLaw p L
  dsimp only
  intro w
  calc
    _ = cp (prod (prod p p) rr) (fun u => z0 u.1) (split (pair k zp) (cs s)) w := by
      apply cp_side
      intro t
      change ((k t.1,cs s t.2),zp t.1) = ((k w.1,cs s w.2),zp w.1) ↔ ((k t.1,zp t.1),cs s t.2) = ((k w.1,zp w.1),cs s w.2)
      simp only [Prod.mk.injEq]; tauto
    _ = cp (prod p p) z0 (pair k zp) w.1 := cp_left _ _ _ _ _ _
    _ = cp (prod p p) z0 k w.1 := noExtraRight p p z s s z _
    _ = _ := (cp_left (prod p p) rr z0 k (cs s) w).symm

/-- Posterior for two possibly different independent blocks factors at
every observed pair even when many support cells are empty. -/
theorem cp_split {B X Y C K : Type} [Fintype B] (p : Law A) (q : Law B)
    (x : A → X) (y : B → Y) (c : A → C) (k : B → K) (w : A × B) :
    cp (prod p q) (split x y) (split c k) w = cp p x c w.1 * cp q y k w.2 := by
  have hf : fiber (prod p q) (pair (split x y) (split c k)) (pair (split x y) (split c k) w) =
    fiber (prod p q) (split (pair x c) (pair y k)) (pair x c w.1,pair y k w.2) := by
    apply fiber_event
    intro t
    simp [pair,split,and_assoc,and_left_comm]
  unfold cp
  rw [hf,fiber_split]
  change _ / fiber (prod p q) (split c k) (c w.1,k w.2) = _
  rw [fiber_split]
  ring

theorem rowFactors (p : Law A) (z : A → G) (s : A → S) (α : Fin L → G →+ G) :
    let d := D z s L
    Factors (law p L) d.z₀ (d.v α) (pair d.c d.z') := by
  dsimp only
  intro w
  let d := D z s L
  let rr := rowsLaw p L
  let r := rowLaw p L
  let k := fun (t : A × A) => ((s t.1,s t.2),z t.2)
  let X := fun (t : A × A) => z t.1
  let F := fun (i : Fin L) (u : Fin L → A) => α i ((∑ j, z (u j)) + z w.1.2)
  let rows := fun (u : Rows A L) i => F i (u i)
  let side := split k (cs (L := L) s)
  have same (t v : Sample A L) : pair d.c d.z' t = pair d.c d.z' v ↔ side t = side v := by
    change (((s t.1.1,s t.1.2),cs s t.2),z t.1.2) = (((s v.1.1,s v.1.2),cs s v.2),z v.1.2) ↔ (((s t.1.1,s t.1.2),z t.1.2),cs s t.2) = (((s v.1.1,s v.1.2),z v.1.2),cs s v.2)
    simp only [Prod.mk.injEq]; tauto
  have eh (t : Sample A L) (ht : side t = side w) : z t.1.2 = z w.1.2 :=
    congrArg (fun x => x.1.2) ht
  have hx : cp (law p L) (pair d.z₀ (fun t i => d.v α i t)) (pair d.c d.z') w =
      cp (law p L) (split X rows) side w := by
    rw [cp_side _ _ _ side w (fun t => same t w)]
    apply cp_recode_at
    intro t ht
    simp [d,D,Diagram.z₀,Diagram.v,Diagram.raw,Diagram.z',pair,split,X,rows,F,eh t ht]
  have hrow (i : Fin L) : cp (law p L) (d.v α i) (pair d.c d.z') w =
      cp r (F i) (rs s) (w.2 i) := by
    rw [cp_side _ _ _ side w (fun t => same t w)]
    calc
      _ = cp (law p L) (fun t => F i (t.2 i)) side w := by
        apply cp_recode_at
        intro t ht
        simp [d,D,Diagram.v,Diagram.raw,Diagram.z',F,eh t ht]
      _ = cp rr (fun u => F i (u i)) (cs s) w.2 := cp_right (prod p p) rr (fun u => F i (u i)) k (cs s) w
      _ = _ := cp_pi_coordinate _ _ _ _ _
  have hhead : cp (law p L) d.z₀ (pair d.c d.z') w = cp (prod p p) X k w.1 := by
    rw [cp_side _ _ _ side w (fun t => same t w)]
    exact cp_left (prod p p) rr X k (cs s) w
  change cp (law p L) (pair d.z₀ (fun t i => d.v α i t)) (pair d.c d.z') w = cp (law p L) d.z₀ (pair d.c d.z') w * ∏ i, cp (law p L) (d.v α i) (pair d.c d.z') w
  rw [hx,hhead]
  simp_rw [hrow]
  change cp (prod (prod p p) rr) (split X rows) (split k (cs s)) w = _
  rw [cp_split]
  congr 1
  exact cp_piLaw _ _ _ _

#print axioms SlopesFinite.Grid.rowFactors
end
end SlopesFinite.Grid

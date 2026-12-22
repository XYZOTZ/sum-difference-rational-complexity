import S9FamilyBridge
import SlopesFamilyCertificate
import SlopesWorstGridTest
import SlopesFixedOrder
/-! §9 formula (17), for all admissible rational configurations and both exponents;
no family assumptions. Gives absolute constants for the stated sharp order. -/
set_option autoImplicit false
namespace DotComb.Worst
open Filter Topology SlopesFinite DotComb.Slopes
noncomputable section

theorem family_ok {k d : ℕ} (hk : 0<k) (hd : 0<d) :
    ∀ᶠ T in atTop,admissible d (SlopesFinite.Worst.r (k:=k) T) (SlopesFinite.Worst.s (k:=k) T d) := by
  filter_upwards [SlopesFinite.Worst.family_certificate hk hd] with T hT
  obtain ⟨hc,hi,hr,hs0,hs1,hsi⟩:=hT
  exact of_distinct hi (fun i => (hr i).1) (fun i => (hr i).2) hs0 hs1 hsi hc

theorem eq17 {k d : ℕ} (hk : 0<k) (hd : 0<d) (kind : Bool) :
    1/(5+360*((k:ℝ)+1)*d) ≤ sInf (gaps kind k d) ∧
    sInf (gaps kind k d) ≤ 2/((k:ℝ)*d+1) := by
  apply both_inf hk (fun T => SlopesFinite.Worst.r (k:=k) T)
    (fun T => SlopesFinite.Worst.s (k:=k) T d) (family_ok hk hd) _ kind
  exact Eventually.of_forall (fun T => by
    rw [genuine_rate]
    exact DotLean.WorstGrid.both_exponent_lower k T d hd)

theorem eq17_entropy {k d : ℕ} (hk : 0<k) (hd : 0<d) :
    1/(5+360*((k:ℝ)+1)*d) ≤ sInf (gaps true k d) ∧
    sInf (gaps true k d) ≤ 2/((k:ℝ)*d+1) := eq17 hk hd true

theorem eq17_cardinality {k d : ℕ} (hk : 0<k) (hd : 0<d) :
    1/(5+360*((k:ℝ)+1)*d) ≤ sInf (gaps false k d) ∧
    sInf (gaps false k d) ≤ 2/((k:ℝ)*d+1) := eq17 hk hd false

theorem sharp_order {k d : ℕ} (hk : 0<k) (hd : 0<d) (kind : Bool) :
    1/(725*((k:ℝ)*d)) ≤ sInf (gaps kind k d) ∧ sInf (gaps kind k d) ≤ 2/((k:ℝ)*d) := by
  have z:=eq17 hk hd kind
  exact DotLean.OrderAudit.absolute_order_of_17 hk hd z.1 z.2
end
end DotComb.Worst
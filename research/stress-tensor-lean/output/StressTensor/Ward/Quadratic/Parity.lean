module

public import StressTensor.Ward.Estimate
public import StressTensor.Affine.Cube
public import StressTensor.Affine.Readout
public import StressTensor.Affine.Exchange.Gain
import Mathlib.Tactic.Abel

/-! The truncated cell with a quadratic velocity and its matching
linear gain changes sign under central inversion. The assertion is
pointwise after the detector noise has been integrated out. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward.Quadratic

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)

open StressTensor.Affine
open UniqueCFT.Report.Spatial (Cube)
open UniqueCFT.Mixing (SpinLocal shiftReading)

variable {s : ℕ} {o : Site} {u : Variation}

private theorem at_origin (ν : CriticalState) (hs : Odd s) (M : ℝ)
    (h : Ward.InversionOdd 0 u) (σ : SpinConfiguration) :
    cell ν (domain s M) (strength ν s) u.1 u.2 (label _ s 0) (origin _ s 0) (σ ∘ Neg.neg) =
      -cell ν (domain s M) (strength ν s) u.1 u.2 (label _ s 0) (origin _ s 0) σ := by
  have hd (i : Site) : i ∈ domain s M ↔ -i ∈ domain s M :=
    (Cube.negative.mem_box _ i).symm
  have hu : (fun i => -u.1 (-i)) = (-1 : ℝ) • u.1 := by
    funext i
    simp only [Pi.smul_apply, neg_one_smul]
    exact congrArg Neg.neg (by simpa only [zero_add, zero_sub] using h.1 i)
  have hg : (fun i => u.2 (-i)) = (-1 : ℝ) • u.2 := by
    funext i
    simpa only [Pi.smul_apply, neg_one_smul, zero_add, zero_sub] using h.2 i
  have e := (inversion_covariance ν (strength ν s) u.1 u.2 (domain s M) hd).centered
    (label _ s 0) (label _ s 0) (gridEquiv Cube.negative hs M)
    (visible_cube Cube.negative M hs) (origin _ s 0) σ
  have ho : gridEquiv Cube.negative hs M (origin _ s 0) = origin _ s 0 :=
    Subtype.ext (Contact.site_zero Cube.negative)
  rw [hu, hg, ho, cell_smul, neg_one_smul, Pi.neg_apply] at e
  exact e

private theorem translate_cell (ν : CriticalState) (s : ℕ) (o : Site) (D : Finset Site)
    (u : Variation) (σ : SpinConfiguration) :
    cell ν D (strength ν s) (fun i => u.1 (i+o)) (fun i => u.2 (i+o))
      (label _ s 0) (origin _ s 0) (fun i => σ (i+o)) =
    cell ν (translate o D) (strength ν s) u.1 u.2 (label _ s o) (origin _ s o) σ := by
  have e := (shift_covariance ν (strength ν s) (fun i => u.1 (i+o)) (fun i => u.2 (i+o))
    D o).centered (label D s 0) (label (translate o D) s o) (shiftLabel D s o)
      (visible_shift D s o) (origin D s 0) σ
  simp only [sub_add_cancel] at e
  exact e

theorem cell_inversion (ν : CriticalState) (hs : Odd s) (M : ℝ)
    (h : Ward.InversionOdd o u) :
    Affine.Exchange.InversionOdd o (cell ν (translate o (domain s M)) (strength ν s)
      u.1 u.2 (label _ s o) (origin _ s o)) := by
  let v : Variation := (fun i => u.1 (i+o), fun i => u.2 (i+o))
  have hv : Ward.InversionOdd 0 v := by
    constructor
    · intro y
      simp only [v, zero_add, zero_sub, add_comm _ o, ← sub_eq_add_neg, h.1]
    · intro y
      simp only [v, zero_add, zero_sub, add_comm _ o, ← sub_eq_add_neg, h.2]
  intro σ
  have he : (fun i => σ (o + (o - (i + o)))) = (fun i => σ (i+o)) ∘ Neg.neg := by
    funext i
    exact congrArg σ (by abel)
  rw [← translate_cell, ← translate_cell, he]
  exact at_origin ν hs M hv _

/-- The odd branch uses one extra power of the radius ratio.
No condition on the parity of the exterior magnetic product is needed. -/
theorem odd_gain (ν : CriticalState) {b R : ℕ} {K p : ℝ} (g : Exchange.Gain ν b K p)
    (hs : Odd s) {M : ℝ} (h : Ward.InversionOdd o u)
    (hr : 0 < ⌊(s : ℝ) * M⌋₊) (hsep : b * ⌊(s : ℝ) * M⌋₊ ≤ R)
    {T : Finset Site} {G : SpinConfiguration → ℝ} (hg : SpinLocal T G)
    (hT : ∀ i ∈ T, R ≤ latticeRadius (i-o)) :
    let F := cell ν (translate o (domain s M)) (strength ν s)
      u.1 u.2 (label _ s o) (origin _ s o)
    |Exchange.pairing ν F G| ≤ K * ((⌊(s : ℝ) * M⌋₊ : ℝ) / R) ^ (p+1) *
      UniqueCFT.Report.Response.size ν F * UniqueCFT.Report.Response.size ν G :=
  g.odd o _ R hr hsep T hT _ G (cell_local _ _ _ _ _ _ _) hg (cell_flip _ _ _ _ _ _)
    (cell_inversion ν hs M h)

end StressTensor.Ward.Quadratic
end

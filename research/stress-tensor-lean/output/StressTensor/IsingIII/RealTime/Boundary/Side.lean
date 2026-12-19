module

public import StressTensor.IsingIII.RealTime.Transverse.Line

/-! Give the last heat gap its own complex parameter. In each open
half of the disk the stress can be factored through a fixed smaller
gap. On the circle the variable factorization costs at most three
powers of the distance to the imaginary axis. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Boundary

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)
open scoped InnerProductSpace ComplexConjugate SchwartzMap
open Transverse
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    (D : Source h p ha) (M : Unit.Model μ R p) (y : Place) (i j : Fin 3)
    (B : GNS.space R →L[ℂ] GNS.space R) (ξ η : GNS.space R)
    {H r d δ s t : ℝ} {w k : ℂ}

def right (hH : 0 < H) (r : ℝ) (hδ : 0 < δ) (w k : ℂ) :=
  ⟪ξ, D.gap M y i j hH hδ (E R (w - δ) (B (E R (k + r) η)))⟫_ℂ

def left (H : ℝ) (hr : 0 < r) (hδ : 0 < δ) (w k : ℂ) :=
  ⟪ξ, E R (H+w) (B (E R (-w-δ) (D.gap M y i j hδ hr (E R (k+w) η))))⟫_ℂ

/-- Only off-axis values are used in the circle argument. -/
def side (hH : 0 < H) (hr : 0 < r) (w k : ℂ) :=
  if hp : 0 < w.re then right D M y i j B ξ η hH r hp w k
  else if hn : 0 < -w.re then left D M y i j B ξ η H hr hn w k else 0

variable (hH : 0 < H) (hr : 0 < r)

theorem side_right (hδ : 0 < δ) (hw : δ ≤ w.re) (k : ℂ) :
    side D M y i j B ξ η hH hr w k = right D M y i j B ξ η hH r hδ w k := by
  have hp := hδ.trans_le hw
  rw [side, dite_eq_left hp, right, right, D.gap_shorten M y i j hH hp hH hδ le_rfl hw,
    sub_self, (timeHeat R).zero, E_cut hw le_rfl]

theorem side_left (hδ : 0 < δ) (hw : δ ≤ -w.re) (k : ℂ) :
    side D M y i j B ξ η hH hr w k = left D M y i j B ξ η H hr hδ w k := by
  have hn := hδ.trans_le hw
  have he (x : GNS.space R) : D.gap M y i j hn hr x =
      (timeHeat R).T (-w.re - δ) (D.gap M y i j hδ hr x) := by
    apply ext_inner_left ℂ
    intro z
    rw [D.gap_shorten M y i j hn hr hδ hr hw le_rfl, sub_self, (timeHeat R).zero]
    exact heat_inner (spectrum R) (sub_nonneg.mpr hw) z _
  rw [side, dite_eq_right (not_lt.mpr (by linarith only [hn])), dite_eq_left hn, left, left,
    he, E_cut' hw (show -w.re ≤ (-w).re from le_rfl)]

theorem side_bound (hR : r ≤ H) (hwr : ‖w‖ ≤ r) (hw : w.re ≠ 0) (k : ℂ) :
    ‖side D M y i j B ξ η hH hr w k‖ ≤
      (‖ξ‖ * ‖B‖ * D.cost * ‖η‖) * (|w.re|^3)⁻¹ := by
  have ha := (Complex.abs_re_le_norm w).trans hwr
  have hc := D.cost_pos
  rcases lt_or_gt_of_ne hw with hn | hp
  · have hs := neg_pos.mpr hn
    rw [abs_of_neg hn] at ha ⊢
    have hb := D.gap_bound M y i j hs hr
    rw [min_eq_left ha] at hb
    rw [side_left D M y i j B ξ η hH hr hs le_rfl, left]
    refine (norm_inner_le_norm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left ((E_contract _ _).trans
      ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((E_contract _ _).trans
        (((D.gap M y i j hs hr).le_of_opNorm_le hb _).trans
          (mul_le_mul_of_nonneg_left (E_contract _ _) (by positivity)))) (norm_nonneg _))))
        (norm_nonneg _)).trans_eq ?_
    ring
  · rw [abs_of_pos hp] at ha ⊢
    have hb := D.gap_bound M y i j hH hp
    rw [min_eq_right (ha.trans hR)] at hb
    rw [side_right D M y i j B ξ η hH hr hp le_rfl, right]
    refine (norm_inner_le_norm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (((D.gap M y i j hH hp).le_of_opNorm_le hb _).trans
        (mul_le_mul_of_nonneg_left ((E_contract _ _).trans ((B.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (E_contract _ _) (norm_nonneg _)))) (by positivity)))
      (norm_nonneg _)).trans_eq ?_
    ring

theorem side_real {K : ℝ} (hk : r < K) (hd : r < d) (hR : r < H) {F : ℂ → ℂ}
    (G : Glued D M y i j B ξ η hH (K+r) d F) (hwr : ‖w‖ ≤ r) (hw : w.re ≠ 0) :
    F w = side D M y i j B ξ η hH hr w K := by
  have ht := (Complex.abs_im_le_norm w).trans_lt (hwr.trans_lt hd)
  have ha := (Complex.abs_re_le_norm w).trans hwr
  rcases lt_or_gt_of_ne hw with hn | hp
  · have hs := neg_pos.mpr hn
    rw [abs_of_neg hn] at ha
    rw [side_left D M y i j B ξ η hH hr hs le_rfl, left,
      G.negative_le hs hr le_rfl (ha.trans_lt hR) (by linarith) ht, negative,
      Complex.ofReal_add, show (K : ℂ) + r + w - r = K+w by ring]
  · rw [side_right D M y i j B ξ η hH hr hp le_rfl, right, G.positive_le hp le_rfl ht,
      positive, ← Complex.ofReal_add, E_real]

end StressTensor.IsingIII.RealTime.Boundary
end

module

public import UniqueCFT.Conformal.Radial.Profile
public import UniqueCFT.Conformal.Radial.Packet
public import UniqueCFT.Conformal.Radial.LineGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! High radial energies on one physical grid. Summing the error over
all sites leaves a strictly positive power of the contraction factor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Set Rigidity.Quadrature

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r s d ρ : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)

theorem node_mem {N : ℕ} (hN : 0 < N) (i : Fin 3 → Fin N) :
    ∀ j, node i j ∈ Icc 0 1 := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  intro j
  unfold node
  exact ⟨by positivity, (div_le_one hp).mpr (by exact_mod_cast (i j).isLt.le)⟩

namespace LocalFunctional

variable (h : LocalFunctional μ F ρ) (M : LowModes hcf.1)

theorem high_site {T : Ambient μ →L[ℝ] F}
    (hT : ∀ x ∈ localSpace μ (inside (r+2)), h.value x = T x)
    (hr : 0 < r) (hr' : r ≤ ρ) (hs : 0 < s) (hs' : s ≤ r)
    {c : Point} (hc : ∀ j, c j ∈ Icc 0 1) (w : Space μ) :
    ‖h.value (place hμ hcf.1 c s w.val) -
      ∑ d ∈ M.levels, s^d • h.profile hμ hcf.1 d r (M.part d w) c‖ ≤
      ‖T‖ * ((s/r)^(3+M.gap) * ‖w‖) := by
  let q := s/r
  let t := -Real.log q
  have hq := div_pos hs hr
  have hq' := (div_le_one hr).mpr hs'
  have ht : 0 ≤ t := neg_nonneg.mpr (Real.log_nonpos hq.le hq')
  let L := readAt hμ hcf.1 T c r
  have he (v : Space μ) : h.value (place hμ hcf.1 c s v.val) = L (S hcf.1 t v) := by
    have hv := h.read_shrink hμ hcf c hr hr' hq hq' v
    rw [mul_div_cancel₀ _ hr.ne'] at hv
    exact hv.trans (h.readAt_eq hμ hcf.1 hT hr (add_le_add le_rfl (cube_bound hc)) _)
  have hl (d : ℝ) (hd : d ∈ M.levels) :
      s^d • h.profile hμ hcf.1 d r (M.part d w) c =
        L (Real.exp (-t*d) • M.part d w) := by
    rw [← h.read_profile hμ hcf (M.mode d hd w) hr hr' hs (hs'.trans hr') c,he,
      M.mode d hd w t ht]
  rw [he,Finset.sum_congr rfl hl,← map_sum,← map_sub]
  refine (L.le_of_opNorm_le (readAt_norm _ _ _ _ _) _).trans
    (mul_le_mul_of_nonneg_left ((M.error t ht w).trans_eq ?_) (norm_nonneg _))
  dsimp only [t,q]
  rw [neg_neg,← Real.rpow_def_of_pos hq]

theorem high_grid {T : Ambient μ →L[ℝ] F}
    (hT : ∀ x ∈ localSpace μ (inside (r+2)), h.value x = T x)
    (hr : 0 < r) (hr' : r ≤ ρ) {N m : ℕ} (hN : 0 < N) (hs' : packetRadius m/N ≤ r)
    (w : Space μ) :
    ‖h.packet hμ hcf.1 N m w -
      ∑ d ∈ M.levels, (packetRadius m/N)^d •
        ∑ i : Fin 3 → Fin N, h.profile hμ hcf.1 d r (M.part d w) (node i)‖ ≤
      (‖T‖ * (r⁻¹)^3) * (packetRadius m)^3 * ‖w‖ * ((packetRadius m/N)/r)^M.gap := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hs := div_pos (packetRadius_pos m) hN'
  simp_rw [Finset.smul_sum]
  rw [packet,Finset.sum_comm (s := M.levels),← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
    h.high_site hμ hcf M hT hr hr' hs hs' (node_mem hN i) w).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Real.rpow_add (div_pos hs hr),
    Real.rpow_ofNat]
  field_simp

end LocalFunctional
end UniqueCFT.Radial
end

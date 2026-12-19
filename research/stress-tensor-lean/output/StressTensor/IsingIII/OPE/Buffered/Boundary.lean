module

public import StressTensor.IsingIII.OPE.Buffered.Calibration
public import StressTensor.IsingIII.OPE.Buffered.Local
import StressTensor.IsingIII.OPE.Direction
import StressTensor.IsingIII.OPE.Sphere
import StressTensor.Shear.Fusion.Main
import StressTensor.KernelScale.Rectangles
import Mathlib.Tactic.Linarith

/-! Upgrade convergence on the inner shell to an essential bound on
every exterior with a prescribed minimum gap. The threshold is common
to all centers and directions, including coincident directions. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open KernelScale (space)
open Joint
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ C d ρ ε : ℝ} {p : NormalizationTest} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {ha : IsVanishingMesh a}
    (D : RealTime.Source h p ha)
    {ℓ : ℝ × ℝ} {T : StressInsertion}

/-- The L² estimate is used only at radius d/4. Its projection is
essentially small at d, hence also on every smaller exterior record. -/
theorem orthogonal_bound (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ (x e f : Point 2), radius e = 1 → radius f = 1 →
      e ⬝ᵥ f = 0 → ∀ ρ : ℝ, d ≤ ρ → ∀ᵐ ω ∂(Probe.law μ p).toMeasure,
        |shellError D.data Δ (-(3*Δ) / (Real.pi*C)) ρ x e f s ω| ≤ ε := by
  have hl := Probe.full h p
  have hμ := hl.isSubsequentialScalingLimit ha
  have hcf := Probe.conformal h p
  have hframe := Shear.Fusion.family_frame hμ hcf (D := D.data) h hl
    (Probe.representative_family h p) (Probe.magnetic h p)
  obtain ⟨B,hB,hcap⟩ := uniform_projection hl hμ hd
  have h₄ : 0 < d / 4 := by linarith
  have hsmall := eventually_shellError_lt hcf hframe (source_fusion D hℓ hT)
    h₄ (div_pos hε hB)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (half_pos h₄)), hsmall] with s hs hsd hb x e f he hf hef ρ hρ
  have hi := error_local (c := -(3*Δ) / (Real.pi*C)) hμ hcf.1 D.coherent x he hf hs
    (show 2*s < d / 4 by linarith only [show s < d / 4 / 2 from hsd])
  have houter := hcap x _ hi
  rw [project_error D.coherent x e f h₄ (by linarith : d/4 < d)] at houter
  have hbound := houter.mono fun _ hω => hω.trans ((lt_div_iff₀' hB).mp (hb x e f he hf hef)).le
  rcases hρ.eq_or_lt with rfl | hlt
  · exact hbound
  rw [← project_error D.coherent x e f hd hlt]
  exact KernelScale.projection_bound hbound

theorem shellError_sub (c ρ : ℝ) (x e f v : Point 2) (s : ℝ) :
    shellError D.data Δ c ρ x e v s - shellError D.data Δ c ρ x f v s =
      shellError D.data Δ c ρ x e f s := by
  have hsub (A B : Tensor) :
      D.data.stress x ρ A - D.data.stress x ρ B = D.data.stress x ρ (A - B) := by
    rw [sub_eq_iff_eq_add, ← D.stress_add, sub_add_cancel]
  unfold shellError
  rw [sub_sub_sub_comm, ← smul_sub, sub_sub_sub_cancel_right, ← smul_sub, hsub,
    Primary.shear, Primary.shear, sub_sub_sub_cancel_right]
  rfl

/-- Uniform essential bound at half-separation s. The exceptional set
may depend on the two directions, the center, and the projection radius. -/
theorem boundary_bound (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ (x e f : Point 2), radius e = 1 → radius f = 1 →
      ∀ ρ : ℝ, d ≤ ρ → ∀ᵐ ω ∂(Probe.law μ p).toMeasure,
        |shellError D.data Δ (-(3*Δ) / (Real.pi*C)) ρ x e f s ω| ≤ ε := by
  filter_upwards [orthogonal_bound D hℓ hT hd (half_pos hε)] with s hs x e f he hf ρ hρ
  obtain ⟨v,hv,hev,hfv⟩ := common_perpendicular he f
  rw [← shellError_sub D _ _ x e f v s]
  filter_upwards [hs x e v he hv hev ρ hρ, hs x f v hf hv hfv ρ hρ,
    Lp.coeFn_sub (shellError D.data Δ (-(3*Δ) / (Real.pi*C)) ρ x e v s)
      (shellError D.data Δ (-(3*Δ) / (Real.pi*C)) ρ x f v s)] with ω he' hf' hω
  rw [hω, Pi.sub_apply]
  exact (abs_sub _ _).trans ((add_le_add he' hf').trans_eq (add_halves ε))

end StressTensor.IsingIII.OPE.Buffered
end

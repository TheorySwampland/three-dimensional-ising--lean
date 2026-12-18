module

public import StressTensor.Separation.Projection
public import StressTensor.Separation.TopJet
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-! A moving inner state can be differentiated before the spectral
expansion. A derivative on an outer state with displacement proportional
to the radius contributes only higher orders. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open Filter UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def realJet (m : ℕ) (f : ℝ → E) := (m.factorial : ℝ)⁻¹ • iteratedDeriv m f 0

theorem jet_linear {m : ℕ} {f : ℝ → E} (hf : ContDiffAt ℝ m f 0) (L : E →L[ℝ] ℂ) :
    jet m (fun t => L (f t)) = L (realJet m f) := by
  change iteratedDeriv m (L ∘ f) 0 / (m.factorial : ℂ) = _
  rw [realJet, map_smul, iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_left hf le_rfl]
  simp [Complex.real_smul, div_eq_inv_mul]

theorem jet_const_mul {m : ℕ} {f : ℝ → ℂ} (hf : ContDiffAt ℝ m f 0) (c : ℂ) :
    jet m (fun t => c * f t) = c * jet m f := by
  rw [← radial_taylor (contDiffAt_const.mul hf), ← radial_taylor hf]
  exact radial_const_mul _ _ _

theorem jet_add {m : ℕ} {f g : ℝ → ℂ} (hf : ContDiffAt ℝ m f 0) (hg : ContDiffAt ℝ m g 0) :
    jet m (fun t => f t + g t) = jet m f + jet m g := by
  rw [← radial_taylor (hf.add hg), ← radial_taylor hf, ← radial_taylor hg]
  exact radial_add _ _ _

theorem jet_sum {ι : Type*} {m : ℕ} {s : Finset ι} {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, ContDiffAt ℝ m (f i) 0) :
    jet m (fun r => ∑ i ∈ s, f i r) = ∑ i ∈ s, jet m (f i) := by
  rw [← radial_taylor (ContDiffAt.sum hf), radial_sum _ _ f]
  exact Finset.sum_congr rfl fun i hi => radial_taylor (hf i hi)

theorem jet_congr {m : ℕ} {f g : ℝ → ℂ} (h : f =ᶠ[𝓝 0] g) : jet m f = jet m g := by
  rw [jet, jet, h.iteratedDeriv_eq]

theorem realJet_scale {m : ℕ} {f : ℝ → E} (hf : ContDiffAt ℝ m f 0) (r : ℝ) :
    realJet m (fun t => f (t * r)) = r^m • realJet m f := by
  have he := iteratedDeriv_on_line hf r
  simp only [smul_eq_mul] at he
  rw [realJet, realJet, he, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, smul_comm]
  simp

theorem scaled_line {m : ℕ} {Y : ℂ → E} {r : ℝ} (hy : ContDiffAt ℝ m Y r)
    (θ : ℝ) : ContDiffAt ℝ m (fun t : ℝ => Y ((r : ℂ) + t * wave 1 θ)) 0 := by
  apply ContDiffAt.comp _ (g := Y) (f := fun t : ℝ => (r : ℂ) + t * wave 1 θ)
  · simpa using hy
  exact contDiffAt_const.add (Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const)

theorem realJet_line {m : ℕ} {Y : ℂ → E} (hy : ContDiffAt ℝ m Y 0) (θ : ℝ) :
    ContinuousAt (fun r : ℝ => realJet m (fun t : ℝ => Y ((r : ℂ) + t * wave 1 θ))) 0 := by
  have he : (fun r : ℝ => realJet m (fun t : ℝ => Y ((r : ℂ) + t * wave 1 θ))) =ᶠ[𝓝 0]
      fun r => (m.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ m Y (r : ℂ) (fun _ => wave 1 θ) := by
    have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto
    filter_upwards [ht.eventually (hy.eventually (by simp))] with r hr
    have h : ContDiffAt ℝ m (fun z : ℂ => Y ((r : ℂ) + z)) 0 :=
      ContDiffAt.comp 0 (g := Y) (f := fun z : ℂ => (r : ℂ) + z)
        (by simpa using hr) (contDiffAt_const.add contDiffAt_id)
    rw [realJet, show (fun t : ℝ => Y ((r : ℂ) + t * wave 1 θ)) =
        (fun t : ℝ => Y ((r : ℂ) + t • wave 1 θ)) by simp [Complex.real_smul]]
    rw [iteratedDeriv_on_line h]
    simp [iteratedFDeriv_comp_add_left]
  apply ContinuousAt.congr _ he.symm
  have hh := (hy.continuousAt_iteratedFDeriv (k := m) le_rfl)
  have hh' : ContinuousAt (fun r : ℝ => iteratedFDeriv ℝ m Y (r : ℂ)) 0 := by
    have hh0 : ContinuousAt (iteratedFDeriv ℝ m Y) (((0:ℝ) : ℂ)) := by simpa using hh
    exact hh0.comp Complex.continuous_ofReal.continuousAt
  apply ContinuousAt.const_smul
  exact (continuous_eval_const (fun _ : Fin m => wave 1 θ)).continuousAt.comp hh'

end StressTensor.Separation
end

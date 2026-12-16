module

public import UniqueCFT.Lattice.Report.Spatial.Action
import NonzeroQFT.Magnetization

/-! Cube coordinates preserve the central observation and its annulus.
Rotating a spin configuration and then reading the normalized magnetic
field is the inverse rigid action on the original field. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Spatial

open Coupling QFTInfra.Foundation QFTModel.Ising3D
open Annulus (core zone)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (rawMagnetization_apply_eq_tsum)
open scoped Classical

variable {G : Type} [Group G] [Fintype G] (D : Action G)
    {s : Finset Site} {u v a : ℝ}

namespace Action

theorem sample_mul (g h : G) (X : TemperedField) :
    (D.motion (g*h)).rigid.sample X =
      (D.motion g).rigid.sample ((D.motion h).rigid.sample X) := by
  ext f
  rw [Rigid.sample_apply,Rigid.sample_apply,Rigid.sample_apply]
  exact congrArg X (SchwartzMap.ext fun x => by simp only [Rigid.pull_apply,D.mul])

theorem sample_one (X : TemperedField) : (D.motion 1).rigid.sample X = X := by
  ext f
  rw [Rigid.sample_apply]
  exact congrArg X (SchwartzMap.ext fun x => by rw [Rigid.pull_apply,D.one])

theorem sample_inv (g : G) (X : TemperedField) :
    (D.motion g⁻¹).rigid.sample X = (D.motion g).rigid.sample.symm X := by
  apply (D.motion g).rigid.sample.injective
  rw [← D.sample_mul,mul_inv_cancel,D.sample_one,MeasurableEquiv.apply_symm_apply]

theorem sample_neg (g : G) (X : TemperedField) :
    (D.motion g).rigid.sample (-X) = -(D.motion g).rigid.sample X := rfl

theorem continuous (g : G) : Continuous (D.motion g).rigid.sample :=
  (ContinuousLinearMap.precomp ℝ (D.motion g).rigid.pull :
    TemperedField →L[ℝ] TemperedField).continuous

theorem supports (g : G) {f : RealTest} (hf : tsupport ⇑f ⊆ Metric.ball 0 u) :
    tsupport ⇑((D.motion g).rigid.pull f) ⊆ Metric.ball 0 u := by
  let r := (D.motion g).rigid
  rw [show ⇑(r.pull f) = ⇑f ∘ ⇑r.motion from funext (r.pull_apply _),tsupport_comp_eq_preimage]
  intro x hx
  have he : (D.motion g).rigid.motion x ∈ Metric.ball 0 u := hf hx
  simpa only [Metric.mem_ball,dist_zero_right,D.norm] using he

def Stable (s : Finset Site) := ∀ g i, (D.motion g).site i ∈ s ↔ i ∈ s

theorem core_stable (u a : ℝ) : D.Stable (core u a) := by
  intro g i
  have he := D.norm g (latticePoint 1 i)
  rw [(D.motion g).point,Annulus.physical_norm zero_lt_one,
    Annulus.physical_norm zero_lt_one,one_mul,one_mul] at he
  rw [Annulus.mem_core,Annulus.mem_core,Nat.cast_injective (R := ℝ) he]

theorem zone_stable (u v a : ℝ) : D.Stable (zone u v a) := by
  intro g i
  rw [Annulus.zone,Finset.mem_sdiff,Finset.mem_sdiff,D.core_stable v a g,D.core_stable u a g]

theorem field (ν : CriticalState) (p : NormalizationTest) (g : G) (ha : 0 < a)
    (σ : SpinConfiguration) :
    normalizedMagnetization ν p a (fun i => σ ((D.motion g).site i)) =
      (D.motion g⁻¹).rigid.sample (normalizedMagnetization ν p a σ) := by
  rw [D.sample_inv]
  apply (D.motion g).rigid.sample.injective
  rw [MeasurableEquiv.apply_symm_apply]
  ext f
  rw [Rigid.sample_apply]
  change (normalization ν p a)⁻¹ * rawMagnetization a (fun i => σ ((D.motion g).site i))
      ((D.motion g).rigid.pull f) = (normalization ν p a)⁻¹ * rawMagnetization a σ f
  have ht (τ : SpinConfiguration) (h : RealTest) : rawMagnetization a τ h =
      ∑' i, a^3 * spinValue τ i * h (latticePoint a i) :=
    rawMagnetization_apply_eq_tsum ha τ h
  rw [ht,ht]
  apply congrArg ((normalization ν p a)⁻¹ * ·)
  rw [← (D.motion g).site.tsum_eq (fun i => a^3 * spinValue σ i * f (latticePoint a i))]
  refine tsum_congr fun i => ?_
  rw [Rigid.pull_apply,(D.motion g).point]
  rfl

end Action
end UniqueCFT.Report.Spatial
end

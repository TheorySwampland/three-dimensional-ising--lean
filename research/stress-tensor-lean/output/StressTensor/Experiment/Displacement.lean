module

public import StressTensor.Experiment.Centered
public import StressTensor.Experiment.Perturb.Main
public import StressTensor.Experiment.Scale.Main
public import StressTensor.Experiment.Cover.Move
public import StressTensor.Sampling
import StressTensor.Contact.CoarseScale

/-! Transport of a scalar tensor measurement by a physical translation
and a positive dilation. Translation at a non-lattice point leaves a
small displacement, controlled at each fixed physical cell size. -/

@[expose] public section
noncomputable section
namespace StressTensor.Experiment

open Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Lower.Radial (transport transport_apply)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor}
    {μ : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ}
    {f : Fin 2 → RealTest} {ρ : RealTest} {A : Tensor}
    {L b ω r : ℝ} {d : ℝ → Point 2}

theorem approach_both (hr : 0 < r) :
    Tendsto (fun x : ℝ × ℝ => (x.1/r,x.2/r)) Ward.scales Ward.scales := by
  unfold Ward.scales
  intro U hU
  rw [mem_map, mem_curry_iff]
  exact ((Scale.mesh hr).eventually (mem_curry_iff.mp hU)).mono fun _ hh =>
    (Scale.mesh hr).eventually hh

theorem fine : Tendsto (fun x : ℝ × ℝ => x.2) Ward.scales (𝓝[>] 0) := by
  unfold Ward.scales
  intro U hU
  rw [mem_map,mem_curry_iff]
  exact Eventually.of_forall fun _ => hU

theorem tendsto_shift (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (hm : Affine.MassBound ν A) (hρ : HasCompactSupport ⇑ρ)
    (hf : IsCompactFamily f) (hd : Tendsto d (𝓝[>] 0) (𝓝 0))
    (ht : Converges ν z (fun y => ρ y • A) f L)
    (hb : 0 < b) (hω : 0 < ω) (hu : ω < 1) :
    Tendsto (fun x : ℝ × ℝ => sweep ν z (fun y => shift (d x.2) ρ y • A)
      (fun i => shift (d x.2) (f i)) b ω x) Ward.scales (𝓝 L) := by
  have he : Ward.Vanishes (fun h a =>
      sweep ν z (fun y => shift (d a) ρ y • A) (fun i => shift (d a) (f i)) b ω (h,a) -
      sweep ν z (fun y => ρ y • A) f b ω (h,a)) := by
    apply Ward.Vanishes.fixed
    filter_upwards [self_mem_nhdsWithin, ((Contact.coarse_cutoff_large hω).const_mul_atTop hb).eventually
      (eventually_ge_atTop 4)] with h hh hM
    exact Perturb.raw_shift hl hm hρ hf hh hM hd
  unfold Ward.Vanishes at he
  have ht' := he.add (ht b ω hb hω hu)
  rw [zero_add] at ht'
  exact ht'.congr fun _ => sub_add_cancel _ _

/-- In coordinates centered at x, one lattice step has length a. -/
def drift (x : Point 2) (r a : ℝ) : Point 2 :=
  r⁻¹ • (latticePoint (a*r) (roundSite (a*r) x) - x)

theorem drift_zero (x : Point 2) (hr : 0 < r) :
    Tendsto (drift x r) (𝓝[>] 0) (𝓝 0) := by
  have hp : Tendsto (fun a => latticePoint a (roundSite a x)) (𝓝[>] 0) (𝓝 x) :=
    sample_tendsto (x := ![x]) (p := sample ![x]) (fun _ => nearest _) 0
  have ht : Tendsto (fun a : ℝ => a*r) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa only [div_inv_eq_mul] using Scale.mesh (inv_pos.mpr hr)
  have hd := tendsto_const_nhds (x := r⁻¹) |>.smul ((hp.comp ht).sub_const x)
  rw [sub_self,smul_zero] at hd
  exact hd

theorem drift_eq (x y : Point 2) (a : ℝ) (hr : 0 < r) :
    r • (y + drift x r (a/r)) + x = r • y + latticePoint a (roundSite a x) := by
  rw [drift, div_mul_cancel₀ _ hr.ne', smul_add, smul_inv_smul₀ hr.ne', add_assoc,
    sub_add_cancel]

theorem shift_transport (Δ : ℝ) (x : Point 2) (a : ℝ) (hr : 0 < r) (g : RealTest) :
    shift (drift x r (a/r)) (transport Δ x r g) =
      transport Δ (latticePoint a (roundSite a x)) r g := by
  ext y
  rw [shift_apply,transport_apply Δ _ hr,transport_apply Δ _ hr,drift_eq x y a hr]

end StressTensor.Experiment
end

module

public import StressTensor.Orbit.Envelope
public import StressTensor.Spin.Main
import UniqueCFT.Lattice.TwoPoint.Test
import UniqueCFT.Analysis.Sampling

/-! Uniform integrability with moving orbit centers. Different continuous
variables may land on the same microscopic site. A fixed gap is needed
only for the two images of one and the same continuous variable. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT UniqueCFT.Sampling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState (spinCorrelation_nonneg)
open scoped Topology

variable {n m k : ℕ} {ν : CriticalState} {p : NormalizationTest}
    {mesh : ℕ → ℝ} {μ η : FieldLaw} {K : CorrelationKernel} {R L δ D : ℝ}
    {z : ℝ → NormalizationFactor} {A : WightmanFamily 2} {Δ : ℝ}

theorem probe_limit (h : IsMagneticCFTLimit ν z η A Δ)
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hK : RepresentsSeparatedMoments μ K)
    {x : Config 2 m} (hx : Function.Injective x) {u : ℕ → Fin m → Site}
    (hu : ∀ i, Tendsto (fun j => latticePoint (mesh j) (u j i)) atTop (𝓝 (x i))) :
    Tendsto (fun j => spinMomentDensity ν p (mesh j) (u j)) atTop (𝓝 (K m x)) := by
  apply tendsto_of_bracketing_samples (x := x) (u := u)
    (P := fun j => sampleTuple (mesh j)) (G := fun j => spinMomentDensity ν p (mesh j))
  · intro d ε hd hε
    exact separated_sample (ν := ν) hμ hK hx (Metric.ball_mem_nhds x hd) hε
  intro s hs v hv
  have hm : IsVanishingMesh (mesh ∘ s) := ⟨fun j => hμ.1.1 _, hμ.1.2.comp hs⟩
  exact Spin.StableAt.probe (magnetic_stable h hx) h.1.1 h.2.1.nonzero p hm
    (u := u ∘ s) (v := v) (fun i => (hu i).comp hs) (tendsto_pi_nhds.mp hv)

namespace Plan

def Good (q : Plan n m) (δ R : ℝ) (x : Config 2 n) : Prop :=
  ∀ i j, i ≠ j → q.loc x i ≠ q.loc x j ∧ ‖q.loc x j - q.loc x i‖ ≤ R ∧
    (q.vertex i = q.vertex j → δ ≤ ‖q.loc x j - q.loc x i‖)

def sampleSites (q : Plan n m) {a : ℝ} (P : Fin m → Grid a)
    (x : Config 2 n) (i : Fin m) : Site := (P i).site (q.loc x i)

theorem sample_measurable (q : Plan n m) {a : ℝ} (P : Fin m → Grid a) :
    Measurable (q.sampleSites P) :=
  Measurable.of_eval fun i => (P i).measurable.comp (q.measurable_loc i)

theorem moment_bound (q : Plan n (k * 2)) {a β C : ℝ} (hβ : 0 < β) (hC : 0 < C)
    (hδ : 0 < δ) (P : Fin (k * 2) → Grid a)
    (hp : ∀ (P Q : Grid a) (u v : Point 2), u ≠ v → ‖v-u‖ ≤ R →
      pair ν p P Q u v ≤ C * ‖v-u‖ ^ (-β))
    {x : Config 2 n} (hx : q.Good δ R x) :
    |spinMomentDensity ν p a (q.sampleSites P x)| ≤
      pairedSum k (fun i j => C * q.edge δ β R i j x) := by
  refine (spinMomentDensity_wick ν p a k _).trans (pairedSum_mono
    (fun _ _ => div_nonneg (spinCorrelation_nonneg ν _) (sq_nonneg _)) ?_)
  intro i j hij
  obtain ⟨hne,hr,hd⟩ := hx i j hij
  refine (hp (P i) (P j) _ _ hne hr).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  unfold edge
  split
  · exact Real.rpow_le_rpow_of_nonpos hδ (hd ‹_›) (neg_nonpos.mpr hβ.le)
  exact (power_apply _ _ hr).symm.le

theorem moment_tail (q : ℕ → Plan n (k * 2))
    (P : ∀ j, Fin (k * 2) → Grid (mesh j))
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hK : RepresentsSeparatedMoments μ K)
    (hδ : 0 < δ) (hR : 0 < R) {W : Config 2 n → ℝ}
    (hW : ∀ x, |W x| ≤ D)
    (hg : ∀ᶠ j in atTop, ∀ᵐ x ∂configurationVolume L n, W x ≠ 0 → (q j).Good δ R x) :
    Tail (configurationVolume L n) (fun j x =>
      W x * spinMomentDensity ν p (mesh j) ((q j).sampleSites (P j) x)) := by
  obtain ⟨β,C,hβ,hβ',hc,hp⟩ := pair_bound (ν := ν) hμ hK hR
  have hb := zero_lt_one.trans hβ
  refine ((wick_tail q hδ hb hβ' C R L).const_mul D).mono ?_
  filter_upwards [hp,hg] with j hj hu
  filter_upwards [hu] with x hx
  by_cases hw : W x = 0
  · rw [hw, zero_mul, abs_zero]
    exact abs_nonneg _
  rw [abs_mul, abs_mul]
  exact mul_le_mul ((hW x).trans (le_abs_self _))
    (((q j).moment_bound hb hc hδ (P j) hj (hx hw)).trans (le_abs_self _))
    (abs_nonneg _) (abs_nonneg _)

end Plan
end StressTensor.Orbit
end

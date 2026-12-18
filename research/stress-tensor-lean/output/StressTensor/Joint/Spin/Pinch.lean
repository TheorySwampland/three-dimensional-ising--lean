module

public import StressTensor.Joint.Spin
public import StressTensor.Joint.Probe.Basic
import NonzeroQFT.Magnetization
import UniqueCFT.Lattice.Observation.CellSupport

/-! Pinching arbitrary positive magnetic windows to a point. No relation
between the two rates of the mesh and the window is asserted: we take
the lattice limit of each fixed window first. -/

@[expose] public section
noncomputable section
namespace StressTensor.Joint

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Transfer UniqueCFT.Coupling UniqueCFT.Mixing
open UniqueCFT.Radial (Ambient)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (IsUnitBumpAt rawMagnetization_apply_eq_tsum)
open KernelScale (space)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {p : NormalizationTest}
    {μ₀ μ : FieldLaw} {R : WightmanFamily 2} {Δ ρ ε : ℝ} {x : Point 2}
    {V : Point 2 → ℝ → Ambient μ} {a : ℕ → ℝ} {o : ℕ → Site}

private theorem bump_local {f : RealTest} (w : Realization ν p a μ)
    (ho : Tendsto (fun j => latticePoint (a j) (o j)) atTop (𝓝 x))
    (hρ : 0 < ρ) (hf : IsUnitBumpAt f x (ρ / 2)) (z : ℝ → NormalizationFactor) :
    ∀ᶠ j in atTop, SpinLocal (Kernel.inner a o ρ j)
      (fun σ => (z (a j) : ℝ) * rawMagnetization (a j) σ f) := by
  filter_upwards [Metric.tendsto_nhds.mp ho _ (half_pos hρ)] with j hj
  intro σ τ h
  apply congrArg ((z (a j) : ℝ) * ·)
  have he (s : SpinConfiguration) : rawMagnetization (a j) s f =
      ∑' y, a j ^ 3 * spinValue s y * f (latticePoint (a j) y) :=
    rawMagnetization_apply_eq_tsum (w.limit.1.1 j) s f
  rw [he, he]
  apply tsum_congr
  intro y
  by_cases hzero : f (latticePoint (a j) y) = 0
  · simp only [hzero, mul_zero]
  have hy : y ∈ Kernel.inner a o ρ j := Kernel.mem_inner.mpr (Average.inside (w.limit.1.1 j) hf hj y hzero)
  simp only [spinValue, h y hy]

/-- The outer projection of a fixed insert is still a local vector. -/
theorem bump_project_local (h : IsMagneticCFTLimit ν z μ₀ R Δ)
    (hl : IsFullScalingLimit ν p μ) (hs : IsScaleCovariant μ Δ)
    {f : RealTest} {F : Ambient μ} (hρ : 0 < ρ) (hf : IsUnitBumpAt f x (ρ / 2))
    (hF : F =ᵐ[μ.toMeasure] fun ω => probeScale μ₀ p * ω f) :
    (space μ (exterior x ρ)).starProjection F ∈ space μ (Metric.ball x (2 * ρ)) := by
  obtain ⟨a,w,o,ho⟩ := reference (ν := ν) hl x
  obtain ⟨u,v,hu,hv,ht⟩ := physical_limit w h.1.1 h.2.1.nonzero hf.hasCompactSupport
  have he : v = F := Lp.ext (hv.trans hF.symm)
  subst v
  have hc := Kernel.cubic w hs
  have hout := hc.outside ho hρ (u := u) (x := F) ht
  have hin := hc.inside ho (mul_pos two_pos hρ) hout
  have hi : ∀ᶠ j in atTop,
      shell (o j) (layer ρ (a j)) ⊆ Kernel.inner a o (2 * ρ) j := by
    filter_upwards [w.limit.1.2.eventually_lt_const hρ] with j hj i hi
    rw [Kernel.mem_inner, mem_shell.mp hi, layer]
    apply Nat.le_floor
    rw [le_div_iff₀ (w.limit.1.1 j)]
    push_cast
    have hp := (le_div_iff₀ (w.limit.1.1 j)).mp
      (Nat.floor_le (div_nonneg hρ.le (w.limit.1.1 j).le))
    linarith
  have eq := tendsto_nhds_unique (hin.congr' (hu.and ((bump_local w ho hρ hf z).and hi)
    |>.mono fun j ⟨hj,hj',hi'⟩ => by
      rw [Kernel.projection_shell w hj' hj (Finset.Subset.refl _) le_rfl]
      exact Submodule.starProjection_eq_self_iff.mpr (Kernel.spin_mono w hi'
        ((spinSpace (w.measure j) (shell (o j) (layer ρ (a j)))).starProjection_apply_mem _)))) hout
  exact (bulkMap μ).injective eq ▸
    (space μ (Metric.ball x (2 * ρ))).starProjection_apply_mem _

/-- Uniformity over the shape of a unit window after the mesh limit. -/
theorem bump_accuracy (h : IsMagneticCFTLimit ν z μ₀ R Δ)
    (hl : IsFullScalingLimit ν p μ) (hs : IsScaleCovariant μ Δ)
    (hv : MagneticFamily ν p μ z V) (x : Point 2) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ f : RealTest, IsUnitBumpAt f x δ → ∀ F : Ambient μ,
      (F =ᵐ[μ.toMeasure] fun ω => probeScale μ₀ p * ω f) →
      dist ((space μ (exterior x ρ)).starProjection F) (V x ρ) < ε := by
  obtain ⟨a,w,o,ho⟩ := reference (ν := ν) hl x
  obtain ⟨b,K,C,ζ,_,_,_,hζ,hb⟩ := Average.estimate ν
  obtain ⟨δ,hδ,_,hroom,herr⟩ := Average.choose_radius b C
    (Real.sqrt (ρ ^ (-2 * Δ))) hρ hζ (half_pos hε)
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro f hf F hF
  obtain ⟨u,v,hu,hv',ht⟩ := physical_limit w h.1.1 h.2.1.nonzero hf.hasCompactSupport
  have he : v = F := Lp.ext (hv'.trans hF.symm)
  subst v
  have hp := (Kernel.cubic w hs).outside ho hρ (u := u) (x := F) ht
  have hw := (hv x ρ hρ).2 w o ho
  have hlim := Average.error_limit h w.limit.1 hδ hρ hζ hf K C
  rw [dist_comm, ← (bulkMap μ).dist_map]
  refine lt_of_le_of_lt (le_of_tendsto (hw.dist hp) ?_) (half_lt_self hε)
  filter_upwards [hu, Average.mesh_room w.limit.1 hδ hρ hroom,
    Metric.tendsto_nhds.mp ho _ (half_pos hδ), hlim.eventually_lt_const herr]
    with j hj hr hj' herr'
  refine pull_close w hj (half_pos hε).le ?_
  intro H hH
  exact (hb z (w.limit.1.1 j) hr.1 hr.2 x f hf _ hj' _ H hH
    (fun _ hi => (Kernel.mem_outer.mp hi).2.le)).trans
      (mul_le_mul_of_nonneg_right herr'.le (integral_nonneg fun _ => abs_nonneg _))

/-- Any pinching sequence gives the same exterior magnetic representative. -/
theorem Pinches.forecast (h : IsMagneticCFTLimit ν z μ₀ R Δ)
    (hl : IsFullScalingLimit ν p μ) (hs : IsScaleCovariant μ Δ)
    (hv : MagneticFamily ν p μ z V) {f : ℕ → RealTest} (hf : Pinches x f) (hρ : 0 < ρ) :
    ∃ U : ℕ → Ambient μ, Tendsto U atTop (𝓝 (V x ρ)) ∧
      ∀ᶠ n in atTop, U n ∈ space μ (Metric.ball x (2 * ρ)) ∧
        ∃ F : Ambient μ, (F =ᵐ[μ.toMeasure] fun ω => probeScale μ₀ p * ω (f n)) ∧
          U n = (space μ (exterior x ρ)).starProjection F := by
  obtain ⟨_,w,_,_⟩ := reference (ν := ν) hl x
  have he (n : ℕ) : ∃ F : Ambient μ, IsUnitBumpAt (f n) x (ρ / 2) →
      F =ᵐ[μ.toMeasure] fun ω => probeScale μ₀ p * ω (f n) := by
    by_cases hf' : IsUnitBumpAt (f n) x (ρ / 2)
    · obtain ⟨_,v,_,hv',_⟩ := physical_limit w h.1.1 h.2.1.nonzero hf'.hasCompactSupport
      exact ⟨v, fun _ => hv'⟩
    exact ⟨0, fun hbad => (hf' hbad).elim⟩
  choose F hF using he
  refine ⟨fun n => (space μ (exterior x ρ)).starProjection (F n), ?_, ?_⟩
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨δ,hδ,he'⟩ := bump_accuracy h hl hs hv x hρ hε
    filter_upwards [hf δ hδ, hf _ (half_pos hρ)] with n hn hn'
    exact he' _ hn _ (hF n hn')
  filter_upwards [hf _ (half_pos hρ)] with n hn
  exact ⟨bump_project_local h hl hs hρ hn (hF n hn), F n, hF n hn, rfl⟩

end StressTensor.Joint
end

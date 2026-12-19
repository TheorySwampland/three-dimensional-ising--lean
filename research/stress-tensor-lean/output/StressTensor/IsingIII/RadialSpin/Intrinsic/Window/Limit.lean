module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Window.Scale
public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Heat
import StressTensor.IsingIII.RealTime.Kernel.Product

/-! Actual exterior words convert a damped vacuum limit into a strong
limit at energy three. The time cut used for an individual word can
be placed anywhere before its earliest reflected insertion. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open Filter QFTInfra.Foundation UniqueCFT UniqueCFT.Radial UniqueCFT.GNS.Spectrum
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.OPE.Buffered
open scoped Topology InnerProductSpace ComplexConjugate

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)

local notation "limitLaw" => IsFullScalingLimit.isSubsequentialScalingLimit (Probe.full h p) ha
local notation "scaleLaw" => Probe.scale h p

variable {ξ b : GNS.space R} {s : ℝ} {n : ℕ} {Y : Config 2 n}

theorem exterior_heat (hY : Y ∈ box n) (hs : 0 ≤ s)
    (hc : ∀ i, s < -(Y i 0)) (v : GNS.space R) :
    ⟪Magnetic.vector h (fun k => Wick.timeMirror.motion (Y k)), v⟫_ℂ =
      ⟪Magnetic.vector h (fun k => Wick.timeMirror.motion (Y k) - s • axis 0),
        (timeHeat R).T s v⟫_ℂ := by
  have ho : Magnetic.Ordered (fun k => Wick.timeMirror.motion (Y k) - s • axis 0) := by
    simp only [Magnetic.Ordered, Pi.sub_apply, Radial.Chart.mirror_apply, Matrix.cons_val_zero,
      Pi.smul_apply, smul_eq_mul, Radial.axis, Pi.single_eq_same, mul_one]
    exact ⟨fun k => sub_pos.mpr (hc k), fun _ _ hij => sub_lt_sub_right (box_strictMono hY hij) _⟩
  rw [← RealTime.Kernel.heat_inner R hs, Magnetic.heat_shift h ho hs]
  simp only [sub_add_cancel]

/-- Tests for the cubic contraction converge without any a priori
bound on an undamped vector at a point. -/
theorem cubic_test_limit {x : Sphere (Probe.law η p)}
    (hg : QuarterTurn.E R (DoubleCone.Vh h ξ) (toPhysical h p ha x))
    (hY : Y ∈ box n) (hs : 0 ≤ s) (hc : ∀ i, s < -(Y i 0))
    (hb : Tendsto (fun r => (timeHeat R).T s (contract h ξ r)) (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun r => ⟪embed (exterior h p ha Y), cubic scaleLaw x r⟫_ℂ)
      (𝓝[>] 0) (𝓝 ⟪Magnetic.vector h (fun k => Wick.timeMirror.motion (Y k) - s • axis 0), b⟫_ℂ) := by
  refine (tendsto_const_nhds.inner hb).congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 from one_pos))] with r hr hr'
  exact ((cubic_exterior h p ha hg hY hr (le_of_lt hr')).trans
    (exterior_heat h hY hs hc _)).symm

/-- The unit-damped limit detects the energy-three projection of the
original window. All lower components vanish. -/
theorem contraction_limit {x : Sphere (Probe.law η p)}
    (hg : QuarterTurn.E R (DoubleCone.Vh h ξ) (toPhysical h p ha x))
    (hb : Tendsto (fun r => (timeHeat R).T 1 (contract h ξ r)) (𝓝[>] 0) (𝓝 b)) :
    (∀ d : ℝ, d < 3 → extend (component scaleLaw d) x = 0) ∧
    Tendsto (cubic scaleLaw x) (𝓝[>] 0) (𝓝 (extend (component scaleLaw 3) x)) ∧
    Energy scaleLaw 3 (extend (component scaleLaw 3) x) ∧
    ∀ n, ∀ Y ∈ box n,
      ⟪embed (exterior h p ha Y), extend (component scaleLaw 3) x⟫_ℂ =
        ⟪Magnetic.vector h (fun k => Wick.timeMirror.motion (Y k) - axis 0), b⟫_ℂ := by
  have test {m : ℕ} {Z : Config 2 m} (hZ : Z ∈ box m) :
      Tendsto (fun r => ⟪embed (exterior h p ha Z), cubic scaleLaw x r⟫_ℂ)
        (𝓝[>] 0) (𝓝 ⟪Magnetic.vector h (fun k => Wick.timeMirror.motion (Z k) - axis 0), b⟫_ℂ) := by
    simpa only [one_smul] using cubic_test_limit h p ha hg hZ zero_le_one
      (fun i => one_lt_two.trans (box_time hZ i)) hb
  have ht : ∀ z : Site, ∃ l : ℂ,
      Tendsto (fun r => ⟪embed (outer h p ha z), cubic scaleLaw x r⟫_ℂ) (𝓝[>] 0) (𝓝 l) :=
    fun z => ⟨_, test z.2.property⟩
  have hl := cubic_limit limitLaw (Probe.conformal h p) (outer h p ha) (total h p ha) x ht
  refine ⟨cubic_lower limitLaw (Probe.conformal h p) (outer h p ha) (total h p ha) x ht,
    hl, projected_energy limitLaw (Probe.conformal h p) x 3, ?_⟩
  intro m Z hZ
  exact tendsto_nhds_unique (tendsto_const_nhds.inner hl) (test hZ)

end StressTensor.IsingIII.RadialSpin.Intrinsic
end

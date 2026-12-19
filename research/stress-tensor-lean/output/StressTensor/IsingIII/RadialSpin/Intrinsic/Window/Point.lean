module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Window.Limit
public import StressTensor.IsingIII.QuarterTurn.Transport

/-! Taking a point limit on the actual closed magnetic transport.
The projection is fixed by the damped vacuum vector. Multiplying the
mass of a window multiplies the projection by the same scalar. -/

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

open QuarterTurn (toSphere toSphere_apply)

/-- The radial energy-three projection of a transported vacuum window. -/
def point (x : (toSphere h p ha).domain) : Sphere (Probe.law η p) :=
  extend (component scaleLaw 3) (toSphere h p ha x)

theorem point_energy (x : (toSphere h p ha).domain) :
    Energy scaleLaw 3 (point h p ha x) :=
  projected_energy limitLaw (Probe.conformal h p) (toSphere h p ha x) 3

theorem point_limit (x : (toSphere h p ha).domain) {b : GNS.space R}
    (hb : Tendsto (fun r => (timeHeat R).T 1 (contract h x.val r)) (𝓝[>] 0) (𝓝 b)) :
    Tendsto (cubic scaleLaw (toSphere h p ha x)) (𝓝[>] 0) (𝓝 (point h p ha x)) :=
  (contraction_limit h p ha (toSphere_apply h p ha x) hb).2.1

theorem point_pair (x : (toSphere h p ha).domain) {b : GNS.space R}
    (hb : Tendsto (fun r => (timeHeat R).T 1 (contract h x.val r)) (𝓝[>] 0) (𝓝 b))
    {n : ℕ} {Y : Config 2 n} (hY : Y ∈ box n) :
    ⟪embed (exterior h p ha Y), point h p ha x⟫_ℂ =
      ⟪Magnetic.vector h (fun k => Wick.timeMirror.motion (Y k) - Radial.axis 0), b⟫_ℂ :=
  (contraction_limit h p ha (toSphere_apply h p ha x) hb).2.2.2 n Y hY

theorem point_pair_at (x : (toSphere h p ha).domain) {b b' : GNS.space R}
    (hb : Tendsto (fun r => (timeHeat R).T 1 (contract h x.val r)) (𝓝[>] 0) (𝓝 b))
    {n : ℕ} {Y : Config 2 n} (hY : Y ∈ box n) {s : ℝ} (hs : 0 ≤ s)
    (hc : ∀ i, s < -(Y i 0))
    (hb' : Tendsto (fun r => (timeHeat R).T s (contract h x.val r)) (𝓝[>] 0) (𝓝 b')) :
    ⟪embed (exterior h p ha Y), point h p ha x⟫_ℂ =
      ⟪Magnetic.vector h (fun k => Wick.timeMirror.motion (Y k) - s • Radial.axis 0), b'⟫_ℂ :=
  tendsto_nhds_unique (tendsto_const_nhds.inner (point_limit h p ha x hb))
    (cubic_test_limit h p ha (toSphere_apply h p ha x) hY hs hc hb')

theorem point_eq_smul (x y : (toSphere h p ha).domain) {b : GNS.space R} (c : ℂ)
    (hx : Tendsto (fun r => (timeHeat R).T 1 (contract h x.val r)) (𝓝[>] 0) (𝓝 (c • b)))
    (hy : Tendsto (fun r => (timeHeat R).T 1 (contract h y.val r)) (𝓝[>] 0) (𝓝 b)) :
    point h p ha x = c • point h p ha y := by
  apply detect (outer h p ha) (total h p ha)
  rintro ⟨n, Y, hY⟩
  refine (point_pair h p ha x hx hY).trans ?_
  rw [inner_smul_right]
  exact (congrArg (c * ·) (point_pair h p ha y hy hY).symm).trans
    (inner_smul_right (embed (exterior h p ha Y)) (point h p ha y) c).symm

/-- The transport of scaled vectors, when defined, has the strong limit
given by the original energy projection. Only the germ at zero is used. -/
theorem transported_limit (x : (toSphere h p ha).domain) {b : GNS.space R}
    (hb : Tendsto (fun r => (timeHeat R).T 1 (contract h x.val r)) (𝓝[>] 0) (𝓝 b))
    (u : ℝ → Sphere (Probe.law η p))
    (hu : ∀ᶠ r in 𝓝[>] (0 : ℝ), (contract h x.val r, u r) ∈ (toSphere h p ha).graph) :
    Tendsto u (𝓝[>] 0) (𝓝 (point h p ha x)) := by
  refine (point_limit h p ha x hb).congr' ?_
  filter_upwards [hu, self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 from one_pos))] with r hg hr hr'
  exact (contraction_eq h p ha (toSphere_apply h p ha x) hr (le_of_lt hr')
    ((QuarterTurn.toSphere_graph h p ha).mp hg)).symm

end StressTensor.IsingIII.RadialSpin.Intrinsic
end

module

public import StressTensor.Shear.Detect.Orbit
public import StressTensor.Shear.Detect.Extract
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Read a separated pair using a round sphere centered at its midpoint.
The primary identity at infinity permits this change of center even if
the new sphere extends beyond the original unit sphere.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Detect

open Filter UniqueCFT.Radial QFTInfra.Foundation Fusion Joint
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ τ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    (hcf : IsConformalField μ Δ) {D : ShellData μ} {u : Space μ}
    {x y c e : Point 2} {r : ℝ} {hm : Lower.Magnetic μ Δ} {f g : ℕ → RealTest}

theorem diameter (h : x ≠ y) :
    ∃ c e : Point 2, ∃ r > (0 : ℝ), radius e = 1 ∧ x = c + r • e ∧ y = c - r • e := by
  let v := (1/2 : ℝ) • (x-y)
  have hv : v ≠ 0 := smul_ne_zero (by norm_num : (1/2 : ℝ) ≠ 0) (sub_ne_zero.mpr h)
  have hr := UniqueCFT.radius_pos_of_ne v hv
  refine ⟨x-v,(radius v)⁻¹ • v,radius v,hr,?_,?_,?_⟩
  · rw [radius_scale (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']
  · rw [smul_inv_smul₀ hr.ne',sub_add_cancel]
  · rw [smul_inv_smul₀ hr.ne']
    funext i
    simp only [v,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring

theorem pair_inside (hr : 0 < r) (he : radius e = 1) (c : Point 2) :
    c + r • e ∈ insideAt c (2*r) ∧ c - r • e ∈ insideAt c (2*r) := by
  constructor
  · change radius (c + r • e - c) < 2*r
    rw [add_sub_cancel_left,radius_scale hr,he,mul_one]
    linarith
  · change radius (c - r • e - c) < 2*r
    rw [radius_sub,sub_sub_cancel,radius_scale hr,he,mul_one]
    linarith

theorem eventually_supported {U : Set (Point 2)} (hf : Pinches x f)
    (ho : IsOpen U) (hx : x ∈ U) :
    ∀ᶠ n in atTop, HasCompactSupport ⇑(f n) ∧ tsupport ⇑(f n) ⊆ U := by
  obtain ⟨δ,hδ,hU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  filter_upwards [hf δ hδ] with n hn
  exact ⟨hn.hasCompactSupport,(closure_minimal hn.support Metric.isClosed_closedBall).trans hU⟩

theorem eventually_local (hm : Lower.Magnetic μ Δ)
    (hf : Pinches x f) (hg : Pinches y g) (hx : x ∈ insideAt c r) (hy : y ∈ insideAt c r) :
    ∀ᶠ n in atTop, hm.vector (f n) (g n) ∈ localSpace μ (insideAt c r) := by
  have ho : IsOpen (insideAt c r) := by
    apply isOpen_lt _ continuous_const
    unfold radius
    fun_prop
  filter_upwards [eventually_supported hf ho hx,eventually_supported hg ho hy] with n ha hb
  exact hm.vector_local ha.1 hb.1 ha.2 hb.2

theorem recenter (hp : UniqueCFT.Radial.Primary hμ hcf.1 3 u) (hr : 0 < r)
    {X : Ambient μ} (h₁ : X ∈ localSpace μ (inside 1)) (h₂ : X ∈ localSpace μ (insideAt c r)) :
    ⟪u.val,X⟫ = r^(3:ℝ) * ⟪place hμ hcf.1 c r u.val,X⟫ := by
  have ht := Primary.outer_local hμ hcf hp hr (le_max_right 1 (r + radius c)) h₂
  rw [Primary.outer_radius hμ hcf hp one_pos (le_max_left _ _) h₁,outerPair_apply,
    place_apply,shiftLp_zero,Real.log_one,neg_zero,move_zero,Real.one_rpow,one_mul] at ht
  exact ht

theorem vanishing (ht : PairTest hm D τ) (hf : PairFrame hμ hcf.1 D)
    (hn : ¬ Visible hcf.1 D) (hs : Sector hμ u) (hu : Mode hcf.1 3 u)
    (hx : x ∈ inside 1) (hy : y ∈ inside 1) (hne : x ≠ y)
    (ha : Pinches x f) (hb : Pinches y g) :
    Tendsto (fun n => ⟪u.val,hm.vector (f n) (g n)⟫) atTop (𝓝 0) := by
  obtain ⟨c,e,r,hr,he,rfl,rfl⟩ := diameter hne
  have hp : 0 < 2*r := mul_pos zero_lt_two hr
  have hg := place_outside hμ hcf.1 c hp (below_outside μ u.property)
  have hl := (ht c e r hr he _ hg f g ha hb).const_mul ((2*r)^(3:ℝ))
  rw [placed_orthogonal hcf hf hn he hs hu c hr,mul_zero,mul_zero] at hl
  refine hl.congr' ?_
  obtain ⟨hx',hy'⟩ := pair_inside hr he c
  rw [← insideAt_zero] at hx hy
  filter_upwards [eventually_local hm ha hb hx hy,eventually_local hm ha hb hx' hy'] with n h₁ h₂
  rw [insideAt_zero] at h₁
  exact (recenter hcf (hs.primary hu le_rfl) hp h₁ h₂).symm

end StressTensor.Shear.Detect

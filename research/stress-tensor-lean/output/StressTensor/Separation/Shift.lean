module

public import StressTensor.Separation.Polar

/-! Scaling the displacement keeps the colliding pair on a fixed annulus.
The differentiated inner vector is independent of the collision radius. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open Filter UniqueCFT.Radial Unitarity
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hcf : IsConformalField μ Δ}
    {V : ℂ → ℂ → ℂ} {H : ℂ → ℂ} {X Y : ℂ → Space μ}

def moved (r : ℝ) (z : ℂ) : ℂ := (r : ℂ) * (1 + z)

theorem moved_limit (r : ℝ) : Tendsto (moved r) (𝓝 0) (𝓝 (r : ℂ)) := by
  have h : Continuous (moved r) := by unfold moved; fun_prop
  simpa only [moved, add_zero, mul_one] using (h.continuousAt (x := 0)).tendsto

def innerJet (m : ℕ) (X : ℂ → Space μ) (θ : ℝ) : Space μ :=
  realJet m (fun t : ℝ => X (1 + (t : ℂ) * wave 1 θ))

theorem Polar.inner_smooth (h : Polar hμ hcf V H X Y) (m : ℕ) :
    ContDiffAt ℝ m (fun z : ℂ => X (1 + z)) 0 :=
  ContDiffAt.comp 0 (g := X) (f := fun z : ℂ => 1 + z)
    (by simpa using h.inner m) (contDiffAt_const.add contDiffAt_id)

theorem inner_map_smooth {m : ℕ} {X : ℂ → Space μ} (hx : ContDiffAt ℝ m X 1)
    (L : Space μ →L[ℝ] Space μ) (y : Space μ) :
    ContDiffAt ℝ m (fun z : ℂ => (⟪L (X (1 + z)),y⟫ : ℂ)) 0 := by
  have h : ContDiffAt ℝ m (fun z : ℂ => X (1 + z)) 0 :=
    ContDiffAt.comp 0 (g := X) (f := fun z : ℂ => 1 + z)
      (by simpa using hx) (contDiffAt_const.add contDiffAt_id)
  convert ((readout y).comp L).contDiff.contDiffAt.comp 0 h using 1
  exact funext fun _ => (readout_right _ _).symm

theorem inner_map_jet {m : ℕ} {X : ℂ → Space μ} (hx : ContDiffAt ℝ m X 1)
    (L : Space μ →L[ℝ] Space μ) (y : Space μ) (θ : ℝ) :
    jet m (fun t : ℝ => (⟪L (X (1 + (t : ℂ)*wave 1 θ)),y⟫ : ℂ)) =
      (⟪L (innerJet m X θ),y⟫ : ℂ) := by
  have h : ContDiffAt ℝ m (fun t : ℝ => X (1 + (t : ℂ)*wave 1 θ)) 0 := by
    simpa only [Complex.ofReal_one] using
      scaled_line (r := 1) (Y := X) (m := m) (by simpa using hx) θ
  simpa only [ContinuousLinearMap.comp_apply, readout_right, innerJet] using
    jet_linear h ((readout y).comp L)

theorem outer_map_smooth {m : ℕ} {r : ℝ} (hy : ContDiffAt ℝ m Y (r : ℂ)) (x : Space μ) :
    ContDiffAt ℝ m (fun z : ℂ => (⟪x,Y (moved r z)⟫ : ℂ)) 0 :=
  (readout x).contDiff.contDiffAt.comp 0 (ContDiffAt.comp 0 (g := Y) (f := moved r)
    (by simpa [moved] using hy) (by unfold moved; fun_prop))

theorem Polar.shifted_eq (h : Polar hμ hcf V H X Y) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, (fun z => power (2*Δ) r * shifted V r z) =ᶠ[𝓝 0]
      (fun z => (⟪S hcf.1 (-Real.log r) (X (1+z)),Y r⟫ : ℂ) +
        (⟪S hcf.1 (-Real.log r) (X 1), Y (moved r z)⟫ : ℂ)) := by
  filter_upwards [h.pairing] with r hr
  filter_upwards [annulus_near, (moved_limit r).eventually hr] with z hz hv
  rw [shifted, mul_add, hr.self_of_nhds _ hz]
  simpa only [mul_one, moved] using congrArg
    ((⟪S hcf.1 (-Real.log r) (X (1+z)),Y r⟫ : ℂ) + ·) (hv _ annulus_one)

theorem Polar.shifted_smooth (h : Polar hμ hcf V H X Y) (m : ℕ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ContDiffAt ℝ m (shifted V r) 0 := by
  filter_upwards [h.shifted_eq, real_radius.eventually ((h.outer m).eventually (by simp)),
    self_mem_nhdsWithin] with r he hr hrp
  have hn : power (2*Δ) r ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hrp _).ne'
  have hd := (inner_map_smooth (h.inner m) (S hcf.1 (-Real.log r)) (Y r)).add
    (outer_map_smooth hr (S hcf.1 (-Real.log r) (X 1)))
  have hd' := hd.congr_of_eventuallyEq he
  simpa only [← mul_assoc, inv_mul_cancel₀ hn, one_mul] using
    (contDiffAt_const (c := (power (2*Δ) r)⁻¹)).mul hd'

theorem Polar.shifted_jet (h : Polar hμ hcf V H X Y) (m : ℕ) (θ : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, power (2*Δ) r * jet m (ray (shifted V r) θ) =
      (⟪S hcf.1 (-Real.log r) (innerJet m X θ),Y r⟫ : ℂ) +
        jet m (fun t : ℝ => (⟪S hcf.1 (-Real.log r) (X 1),
          Y ((r : ℂ) * (1 + t * wave 1 θ))⟫ : ℂ)) := by
  filter_upwards [h.shifted_eq, h.shifted_smooth m,
    real_radius.eventually ((h.outer m).eventually (by simp))] with r he hs hr
  have ht : Tendsto (fun t : ℝ => (t : ℂ) * wave 1 θ) (𝓝 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.mul_const (wave 1 θ)
  rw [← jet_const_mul (ray_smooth hs θ)]
  refine Eq.trans (jet_congr (m := m) (ht.eventually he)) ?_
  have ha := ray_smooth (inner_map_smooth (h.inner m) (S hcf.1 (-Real.log r)) (Y r)) θ
  have hb := ray_smooth (outer_map_smooth hr (S hcf.1 (-Real.log r) (X 1))) θ
  exact (jet_add ha hb).trans (congrArg (· + _) (inner_map_jet (h.inner m)
    (S hcf.1 (-Real.log r)) (Y r) θ))

end StressTensor.Separation
end

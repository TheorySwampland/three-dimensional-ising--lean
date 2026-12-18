module
public import StressTensor.Route.Pair.Limit
import UniqueCFT.Analysis.HarmonicProfile
import UniqueCFT.Lattice.Observation.CellSupport
import IsingI.Harnack.Cut

/-! In a separated pair, the two microscopic spins may first be projected
onto disjoint small cubes. The projection onto a common larger cube is
unchanged. All estimates use the sup norm of the cubic lattice. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route.Pair

open Filter MeasureTheory QFTInfra.Foundation Submodule
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Mixing UniqueCFT.Transfer UniqueCFT.Coupling
open UniqueCFT.Entropy UniqueCFT.Entropy.Kosaki
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open IsingI.Harnack (radius_triangle radius_symm)
open Joint
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {z : ℝ → NormalizationFactor} {D : ShellData μ}
    {o u v : ℕ → Site} {x e : Point 2} {r ρ : ℝ}

theorem pair_replace (ν : CriticalState) {i k : Site} {A : Finset Site} {R : ℕ}
    {F G H : SpinConfiguration → ℝ} (hf : SpinLocal (stencil i) F)
    (hg : SpinLocal (stencil k) G) (hh : SpinLocal A H) (hR : 1 < R)
    (hsep : 2 * R ≤ latticeRadius (i-k))
    (hi : ∀ y ∈ A, R ≤ latticeRadius (y-i)) (hk : ∀ y ∈ A, R ≤ latticeRadius (y-k)) :
    (∫ σ, F σ * G σ * H σ ∂ν.val.toMeasure) =
      ∫ σ, Joint.forecast ν R i F σ * Joint.forecast ν R k G σ * H σ ∂ν.val.toMeasure := by
  have h₁ := replace_one ν hR hf (hg.product hh) (by
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · have h := radius_triangle i y k
      rw [radius_symm i y] at h
      have := mem_stencil.mp hy
      omega
    exact hi y hy)
  have h₂ := replace_one ν hR hg ((forecast_local ν R i F).product hh) (by
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · have h := radius_triangle i y k
      rw [radius_symm i y, mem_shell.mp hy] at h
      omega
    exact hk y hy)
  simp only [← mul_assoc] at h₁ h₂
  simp only [mul_comm (G _) (Joint.forecast ν R i F _),
    mul_comm (Joint.forecast ν R k G _) (Joint.forecast ν R i F _)] at h₂
  exact h₁.symm.trans h₂.symm

def joined (w : Realization ν p a μ) (z : ℝ → NormalizationFactor)
    (u v : ℕ → Site) (j : ℕ) :=
  Kernel.lift w j (Mirror.reading ν ((magnetic_local z (a j) (u j)).product
    (magnetic_local z (a j) (v j))))

theorem joined_ae (w : Realization ν p a μ) (z : ℝ → NormalizationFactor)
    (u v : ℕ → Site) (j : ℕ) :
    joined w z u v j =ᵐ[law μ] fun ω =>
      magnetic z (a j) (u j) (w.spin j ω) * magnetic z (a j) (v j) (w.spin j ω) :=
  Kernel.lift_ae w j (Mirror.reading_ae ν ((magnetic_local z (a j) (u j)).product
    (magnetic_local z (a j) (v j))))

/-- One-layer separation suffices for the exact equality of the two
projections, before any averaging over lattice spacings. -/
theorem shell_eq (w : Realization ν p a μ) (z : ℝ → NormalizationFactor)
    {j : ℕ} (hr : 1 < layer (r/16) (a j))
    (hsep : 2 * layer (r/16) (a j) ≤ latticeRadius (u j - v j))
    (hu : layer (r/16) (a j) + latticeRadius (u j - o j) ≤ layer ρ (a j))
    (hv : layer (r/16) (a j) + latticeRadius (v j - o j) ≤ layer ρ (a j)) :
    Kernel.forecast w o ρ j (joined w z u v j) =
      Kernel.forecast w o ρ j (product w z r u v j) := by
  let P := spinSpace (w.measure j) (Kernel.surface a o ρ j)
  refine eq_starProjection_of_mem_of_inner_eq_zero (P.starProjection_apply_mem _) ?_
  intro U hU
  obtain ⟨g,hg⟩ := recordSpace_read (measurable_record (w.measure j) (Kernel.surface a o ρ j)) U hU
  have hG : SpinLocal (Kernel.surface a o ρ j) (g ∘ readPattern (Kernel.surface a o ρ j)) :=
    fun σ τ he => congrArg g (reads_pattern _ σ τ he)
  have h₁ := (magnetic_local z (a j) (u j)).product (magnetic_local z (a j) (v j))
  have h₂ := (spinCap_local ν z (a j) r (u j)).product (spinCap_local ν z (a j) r (v j))
  have he : ⟪product w z r u v j, U⟫ = ⟪P.starProjection (product w z r u v j), U⟫ := by
    rw [← sub_eq_zero, ← inner_sub_left]
    exact starProjection_inner_eq_zero _ _ hU
  rw [inner_sub_left, ← he, sub_eq_zero,
    inner_of_sample (w.measure j) (Reads.measurable h₁) (Reads.measurable hG)
      (joined_ae w z u v j) hg,
    inner_of_sample (w.measure j) (Reads.measurable h₂) (Reads.measurable hG)
      (product_ae w z r u v j) hg]
  refine pair_replace ν (magnetic_local z (a j) (u j)) (magnetic_local z (a j) (v j))
    hG hr hsep ?_ ?_
  · intro y hy
    have h := radius_triangle y (u j) (o j)
    rw [mem_shell.mp hy] at h
    unfold layer at hu ⊢
    omega
  intro y hy
  have h := radius_triangle y (v j) (o j)
  rw [mem_shell.mp hy] at h
  unfold layer at hv ⊢
  omega

theorem small_shell (ha : IsVanishingMesh a) (hr : 0 < r)
    (ho : Tendsto (fun j => latticePoint (a j) (o j)) atTop (𝓝 x))
    {y : Point 2} (hy : dist y x ≤ r)
    (hu : Tendsto (fun j => latticePoint (a j) (u j)) atTop (𝓝 y)) :
    ∀ᶠ j in atTop, layer (r/16) (a j) + latticeRadius (u j - o j) ≤ ⌊2*r / a j⌋₊ := by
  have ht := (layer_tendsto ha (show 0 < r / 16 by positivity)).add (hu.dist ho)
  filter_upwards [ht.eventually_le_const (show r/16 + dist y x < 2*r by linarith)] with j hj
  rw [UniqueCFT.Observation.site_distance (ha.1 j)] at hj
  apply Nat.le_floor
  rw [le_div_iff₀' (ha.1 j), Nat.cast_add, mul_add]
  exact hj

theorem pair_spacing (ha : IsVanishingMesh a) (hr : 0 < r) (he : radius e = 1)
    (hu : Tendsto (fun j => latticePoint (a j) (u j)) atTop (𝓝 (x + r • e)))
    (hv : Tendsto (fun j => latticePoint (a j) (v j)) atTop (𝓝 (x - r • e))) :
    ∀ᶠ j in atTop, 2 * layer (r/16) (a j) ≤ latticeRadius (u j - v j) := by
  have hd : 2 * (r/16) < dist (x+r • e) (x-r • e) :=
    lt_of_lt_of_le (by linarith) (pair_distance x he hr)
  have ht := ((layer_tendsto ha (show 0 < r / 16 by positivity)).const_mul 2).eventually_lt
    (hu.dist hv) hd
  filter_upwards [ht] with j hj
  rw [UniqueCFT.Observation.site_distance (ha.1 j), mul_left_comm] at hj
  exact_mod_cast ((mul_lt_mul_iff_right₀ (ha.1 j)).mp hj).le

theorem pair_limit (w : Realization ν p a μ) (hc : Kernel.Cubic w)
    (hm : MagneticFamily ν p μ z D.magnetic) (hr : 0 < r) (he : radius e = 1)
    (hρ : 4*r ≤ ρ)
    (ho : Tendsto (fun j => latticePoint (a j) (o j)) atTop (𝓝 x))
    (hu : Tendsto (fun j => latticePoint (a j) (u j)) atTop (𝓝 (x + r • e)))
    (hv : Tendsto (fun j => latticePoint (a j) (v j)) atTop (𝓝 (x - r • e))) :
    Tendsto (fun j => Kernel.forecast w o ρ j (joined w z u v j)) atTop
      (𝓝 (bulkMap μ (D.pairForecast x e r ρ))) := by
  have hn : ‖r • e‖ ≤ r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le ((UniqueCFT.norm_le_euclidean_radius _).trans he.le)
  have hs := small_shell w.limit.1 hr ho (by
    rw [dist_eq_norm, add_sub_cancel_left]; exact hn : dist (x+r • e) x ≤ r) hu
  have ht := small_shell w.limit.1 hr ho (by
    rw [dist_comm, dist_eq_norm, sub_sub_cancel]; exact hn : dist (x-r • e) x ≤ r) hv
  have hp := product_limit w hm hr hu hv
  have hw : Kernel.Weak (bulkMap μ) (product w z r u v) (D.pairVector x e r) := by
    intro y
    have hi := (tendsto_const_nhds (x := bulkMap μ y)).inner (𝕜 := ℝ) hp
    rw [LinearIsometry.inner_map_map] at hi
    exact hi
  have hb := hp.norm.eventually_le_const (lt_add_one _)
  have hl : ∀ᶠ j in atTop, product w z r u v j ∈ spinSpace (w.measure j) (Kernel.inner a o (2*r) j) := by
    filter_upwards [hs,ht] with j h₁ h₂
    refine Kernel.mem_spin w (((spinCap_local ν z (a j) r (u j)).product
      (spinCap_local ν z (a j) r (v j))).mono ?_) (product_ae w z r u v j)
    intro y hy
    rw [Kernel.mem_inner]
    rcases Finset.mem_union.mp hy with hy | hy
    · exact (radius_triangle y (u j) (o j)).trans (by rw [mem_shell.mp hy]; exact h₁)
    exact (radius_triangle y (v j) (o j)).trans (by rw [mem_shell.mp hy]; exact h₂)
  refine (hc.shell ho (show 0 < 2*r by positivity) (by linarith : 2*r < ρ) hw hb hl).congr' ?_
  filter_upwards [hs,ht,layer_large w.limit.1 (show 0 < r/16 by positivity),
    pair_spacing w.limit.1 hr he hu hv] with j h₁ h₂ h₃ h₄
  have hm' : ⌊2*r / a j⌋₊ ≤ layer ρ (a j) :=
    (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith : 2*r ≤ ρ)
      (w.limit.1.1 j).le)).trans (Nat.le_succ _)
  exact (shell_eq w z h₃ h₄ (h₁.trans hm') (h₂.trans hm')).symm

end StressTensor.Route.Pair
end

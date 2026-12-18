module

public import StressTensor.Mirror.Witness

/-! Recover the true microscopic templates. A nonzero signed fusion
coefficient gives a positive normalized two-end limit for any growing
long pair. The two reflection comparisons carry growth to length zero. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror.Frame

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Transfer UniqueCFT.Coupling UniqueCFT.Mixing
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a b : ℕ → ℝ} {μ : FieldLaw}
    {Δ c σ ρ B κ δ : ℝ} {z : ℝ → NormalizationFactor}
    {hμ : IsSubsequentialScalingLimit ν p b μ}
    {k : Frame} {V : Point 2 → ℝ → Lp ℝ 2 μ.toMeasure}

def correlation (k : Frame) (ν : CriticalState) (h N : ℕ) : ℝ :=
  match k with
  | .axis => Route.facePair ν 0 N h h
  | .tilted => Route.axialPair ν 0 N h h

theorem inner_correlation (k : Frame) (h : ℕ) (r : Realization ν p a μ)
    (hr : 0 < ρ) (hsep : 2 * ρ < 1) :
    ∀ᶠ j in atTop,
    ⟪Kernel.lift r j (forecast ν (k.supported h) (ρ / a j)),
      Kernel.forecast r (Route.Pair.center a) ρ j (Kernel.lift r j
        (reading ν ((k.supported h).shift (Route.Pair.center a j))))⟫ =
      k.correlation ν h ⌊1 / a j⌋₊ := by
  filter_upwards [Route.Pair.eventually_inside r.limit.1 hr 1,
    Route.Pair.eventually_inside r.limit.1 hr h,
    Route.Pair.eventually_separated r.limit.1 hr hsep] with j hj hh hd
  cases k
  · exact Route.inner_Jface r (o := Route.Pair.center a) (N := ⌊1 / a j⌋₊) rfl hj hh hh hd
  exact Route.inner_J r (o := Route.Pair.center a) (N := ⌊1 / a j⌋₊) rfl hj hh hh hd

variable (hcf : IsConformalField μ Δ) {P : Native.Response hμ hcf.1}
    (hn : P.W Native.face ≠ 0)
    (hfu : Joint.ShellFusion (P.data V) Δ c) (hc : 0 < σ * c)
    (hv : Joint.MagneticFamily ν p μ z V)
    (hf : IsFullScalingLimit ν p μ) (hsign : σ = 1 ∨ σ = -1)
    (hl : ProfileLine (LocalCharacter hμ k) δ (k.vector P)) (hpar : Admissible B κ δ)
    {h : ℕ} (hg : Growth (magnitude ν (k.supported h)) B (threshold B κ))

include hn hfu hc hv hf hsign hl hpar hg

theorem correlation_limit (r : Realization ν p a μ) :
    Tendsto (fun j => k.correlation ν h ⌊1 / a j⌋₊ /
        magnitude ν (k.supported h) (1 / a j) ^ 2)
      atTop (𝓝 ((σ / ‖k.vector P 1‖)^2 *
        ⟪k.vector P (1/8), shiftLp hμ (UniqueCFT.Radial.axis 2) (k.vector P (1/8))⟫)) := by
  have hr : (0:ℝ) < 1/8 := by norm_num
  have h₁ := centered hcf hn hfu hc r hv hf hsign hl hpar hg hr
  have h₂ := moving hcf hn hfu hc r hv hf hsign hl hpar hg
    (o := Route.Pair.center a) (Route.Pair.unit_axis r.limit.1) hr
  have hi := h₁.inner (𝕜 := ℝ) h₂
  rw [LinearIsometry.inner_map_map, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, ← sq] at hi
  refine hi.congr' ?_
  filter_upwards [k.inner_correlation h r hr (by norm_num)] with j hj
  rw [relative, real_inner_smul_left, real_inner_smul_right, lifted, hj, sq]
  simp only [div_eq_mul_inv,
    mul_inv]
  ring

theorem correlation_lower :
    ∃ K > (0 : ℝ), ∀ᶠ t : ℝ in atTop,
      K * magnitude ν (k.supported h) (4*t) ^ 2 ≤ k.correlation ν h (Route.distance t) := by
  let L := (σ / ‖k.vector P 1‖)^2 *
    ⟪k.vector P (1/8), shiftLp hμ (UniqueCFT.Radial.axis 2) (k.vector P (1/8))⟫
  have hs : σ ≠ 0 := by rcases hsign with rfl | rfl <;> norm_num
  have hp : 0 < L := mul_pos
    (sq_pos_of_ne_zero (div_ne_zero hs (hl.positive one_pos).ne')) (k.vector_pair hcf P hn)
  refine ⟨L/2, half_pos hp, ?_⟩
  by_contra hb
  obtain ⟨t, ht, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hb)
  have ht' := ht.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
  obtain ⟨s, hs', ⟨r⟩⟩ := realization_of_radii (ν := ν) hf ht'
  have hlim := correlation_limit hcf hn hfu hc hv hf hsign hl hpar hg r
  have hpos := retained hf hcf.1 hl.line hpar (k.supported h) (k.character h) hg
  obtain ⟨j, hj, hjpos⟩ := ((hlim.eventually_const_lt (half_lt_self hp)).and
    ((ht'.comp hs').eventually hpos)).exists
  simp only [one_div, inv_inv] at hj
  exact hbad (s j) ((lt_div_iff₀ (pow_pos hjpos.1 2)).mp hj).le

omit hg in
theorem nearest :
    Growth (magnitude ν (k.supported 0)) B (threshold B κ) := by
  have hc' : c ≠ 0 := right_ne_zero_of_mul (ne_of_gt hc)
  obtain ⟨n, hn', hg'⟩ := growing hf hv hn hl hpar hfu hc'
  obtain ⟨K, hk, hp⟩ := correlation_lower hcf hn hfu hc hv hf hsign hl hpar hg'
  cases k
  · exact Route.growth_face hpar.one_lt hpar.threshold_pos hn' hg' hk hp
  exact Route.growth_diagonal hpar.one_lt hpar.threshold_pos hn' hg' hk hp

end StressTensor.Mirror.Frame
end

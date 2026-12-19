module

public import StressTensor.Cone.Point
public import StressTensor.Orbit.Loading

/-! At energy three, vanishing of the annular insertions forces every
same-orbit matrix sum to vanish. The estimates use only the two mode
equations, with no averaging of the states over additional mirrors. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Pseudo.Pair

open Filter Metric MeasureTheory UniqueCFT.Radial UniqueCFT.Sampling UniqueCFT.Transfer
open StressTensor.Cone StressTensor.Orbit StressTensor.Shear StressTensor.Separation
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (exp exp_pos)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a b : ℕ → ℝ} {μ : FieldLaw}
    {Δ t ε : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {x y u : Space μ} {k : ℕ} {z : Config 2 k} {d : Fin k → Fin 4}
    {r : Realization ν p b μ} {seed : Seed}

include hμ in
private theorem bounded (hx : Mode hcf.1 3 x) (hy : Mode hcf.1 3 y) (t : ℝ) :
    ∃ B : ℝ, ∀ᵐ ω ∂μ.toMeasure, |border hcf.1 t x y ω| ≤ B := by
  obtain ⟨C, hC, h⟩ := mode_bound hμ hcf.1 3
  refine ⟨(C * ‖x‖) * (C * ‖y‖), ?_⟩
  filter_upwards [move_ae hcf.1 t x.val,
    (sample_preserving hcf.1 t).quasiMeasurePreserving.ae (h x hx), h y hy] with ω he hu hv
  rw [border, abs_mul, he]
  exact mul_le_mul hu hv (abs_nonneg _) (mul_nonneg hC.le (norm_nonneg _))

private theorem bound (hL : Loading r seed) (hP : Products μ seed) (ht : 0 ≤ t)
    (hx : Mode hcf.1 3 x) (hy : Mode hcf.1 3 y)
    (hz : ∀ J : TemperedField → ℝ, Middle r Δ t J → MemLp J 2 μ.toMeasure →
      sandwich hcf.1 t x y J = 0)
    (hu : Mode hcf.1 Δ u) (hb : Color.Reads (Element.point hμ hcf.1 u))
    (hd : ∀ i, d i ≠ 0) (hw : ∀ i, z i ∈ region t)
    (ha : Pairwise fun i j => Apart (z i) (z j)) (he : 0 < ε) :
    |exp (-3*t) * matrix (Element.matrix hμ hcf.1 x y u) (List.ofFn fun i => (d i,z i,z i))| ≤
      ∑ _g : Fin k → Fin 4, exp (-3*t) * ε := by
  -- Pick the width of the center tests simultaneously for every orbit branch.
  have hev := eventually_all.mpr fun g : Fin k → Fin 4 =>
    point_estimate hμ hcf hx hy hu hb ht seed
      (configuration_injective (fun i => (hw i).1) ha hd g)
      (configuration_annulus (fun i => (hw i).2) d g) he
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hball, hpoint⟩ := (hpos.and
    (((small_balls (region_open t) hw).and hev).filter_mono nhdsWithin_le_nhds)).exists
  change 0 < δ at hδ
  let F := fun i => bump seed δ hδ (z i)
  let R := ‖z‖ + δ
  have hR : 0 < R := add_pos_of_nonneg_of_pos (norm_nonneg _) hδ
  have hwin : ∀ i, Window (d i) R ⇑(F i) := bump_window seed hδ hd hball
  have hf (i : Fin k) : tsupport ⇑(F i) ⊆ annulus t :=
    fun _ h => (hball i (bump_subset seed hδ _ h)).2
  -- The product limit is an allowed middle insertion at this fixed width.
  choose J _ hJ using fun i => hL (hwin i)
  obtain ⟨hmem, hprod⟩ := hP hR hwin hJ
  have hmid := Middle.prod (F := J) Finset.univ fun i _ =>
    (hJ i).middle (hwin i) hL hcf.1 (hf i)
  obtain ⟨s, _, hs, hs'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hmeas := border_measurable hcf.1 t x y
  obtain ⟨B, hB⟩ := bounded hμ hcf hx hy t
  have hlim := hprod s hs hs' _ hmeas ⟨B, hB⟩
  rw [border_integral, hz _ hmid hmem] at hlim
  let M := exp (-3*t) * matrix (Element.matrix hμ hcf.1 x y u)
    (List.ofFn fun i => (d i,z i,z i))
  have hh := (hlim.sub_const M).abs
  rw [zero_sub, abs_neg] at hh
  apply le_of_tendsto hh
  filter_upwards [hs'.eventually_le_const hδ] with n hn
  dsimp only [M]
  rw [integral_smoothSum hμ seed _ _ hwin hR hmeas hB, matrix_ofFn,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ => ?_)
  refine mass_estimate (w := UniqueCFT.productWeight F)
    (fun w => Finset.prod_nonneg fun i _ => bump_nonneg seed hδ _ _)
    (local_prod_mass (fun _ => bump_mass seed hδ _) (fun i => (hwin i).support))
    (integrable_smooth_branch hμ seed _ _ hwin hR hmeas hB g) ?_
  intro w hw'
  exact hpoint g _ (hs n) hn _ (configuration_dist hδ.le (bump_product_dist seed hδ hw') d g)

theorem paired_zero (hL : Loading r seed) (hP : Products μ seed) (ht : 0 ≤ t)
    (hx : Mode hcf.1 3 x) (hy : Mode hcf.1 3 y)
    (hz : ∀ J : TemperedField → ℝ, Middle r Δ t J → MemLp J 2 μ.toMeasure →
      sandwich hcf.1 t x y J = 0)
    (hu : Mode hcf.1 Δ u) (hb : Color.Reads (Element.point hμ hcf.1 u))
    (hd : ∀ i, d i ≠ 0) (hw : ∀ i, z i ∈ region t)
    (ha : Pairwise fun i j => Apart (z i) (z j)) :
    matrix (Element.matrix hμ hcf.1 x y u) (List.ofFn fun i => (d i,z i,z i)) = 0 := by
  obtain ⟨s, _, hs, hs'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have h0 : Tendsto (fun n => ∑ _g : Fin k → Fin 4, exp (-3*t) * s n) atTop (𝓝 0) := by
    simpa only [mul_zero, Finset.sum_const_zero] using tendsto_finsetSum
      (Finset.univ : Finset (Fin k → Fin 4)) (fun _ _ => hs'.const_mul (exp (-3*t)))
  have h := ge_of_tendsto h0 (.of_forall fun n =>
    bound hμ hcf hL hP ht hx hy hz hu hb hd hw ha (hs n))
  exact (mul_eq_zero.mp (abs_nonpos_iff.mp h)).resolve_left (exp_pos _).ne'

end StressTensor.IsingIII.RadialSpin.Pseudo.Pair
end

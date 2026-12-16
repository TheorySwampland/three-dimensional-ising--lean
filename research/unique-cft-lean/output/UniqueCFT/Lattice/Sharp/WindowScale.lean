module

public import UniqueCFT.Lattice.Sharp.Tile
import UniqueCFT.Lattice.Observation.CellSupport
import IsingI.Comparison
import NonGaussianQFT.Mirror.MMS

/-!
# Uniform comparison with the magnetic normalization

A small fixed cube lies in the region where the reference test is
strictly positive. Every pair of sites there dominates the axial
correlation at physical distance one. The resulting lower bound on
the normalization holds on the full positive mesh filter.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sharp

open Filter Metric QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius axialCorrelation spinCorrelation)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState
  (axial_antitone axial_le_spinCorrelation spinCorrelation_nonneg)

theorem tendsto_cube_count_right {h : ℝ} (hh : 0 < h) (x : Position) :
    Tendsto (fun a : ℝ => a ^ 3 * ((cubeSites a h x).card : ℝ))
      (𝓝[>] 0) (𝓝 (h ^ 3)) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro a ha
  let b n := if 0 < a n then a n else 1
  have he : b =ᶠ[atTop] a := by
    filter_upwards [ha.eventually self_mem_nhdsWithin] with n hn
    exact ite_eq_left (show 0 < a n from hn)
  have hb : IsVanishingMesh b := ⟨fun n => by unfold b; split <;> first | assumption | norm_num,
    (ha.mono_right nhdsWithin_le_nhds).congr' he.symm⟩
  apply (tendsto_cube_count hb hh x).congr'
  filter_upwards [he] with n hn
  simp only [hn, Function.comp_apply]

theorem cube_close {a h : ℝ} (ha : 0 < a) (hh : 0 < h) {x : Position} {i : Site}
    (hi : i ∈ cubeSites a h x) : dist (latticePoint a i) x ≤ h := by
  apply (dist_pi_le_iff hh.le).mpr
  intro j
  obtain ⟨hl, hu⟩ := (mem_cubeSites ha).mp hi j
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hl)]
  exact (sub_le_iff_le_add'.mpr hu.le)

private theorem cube_pair (ν : CriticalState) {a h : ℝ} (ha : 0 < a)
    (hh : 0 < h) (hs : h ≤ 1 / 6) {x : Position} {i j : Site}
    (hi : i ∈ cubeSites a h x) (hj : j ∈ cubeSites a h x) :
    axialCorrelation ν ⌊1 / a⌋₊ ≤ spinCorrelation ν (j - i) := by
  refine le_trans (axial_antitone ν (Nat.le_floor ?_)) (axial_le_spinCorrelation ν _)
  have hd : a * (latticeRadius (j - i) : ℝ) ≤ h + h := by
    rw [← Observation.site_distance ha]
    exact (dist_triangle_right _ _ x).trans (add_le_add (cube_close ha hh hj) (cube_close ha hh hi))
  have hn : (∑ k, ((j - i) k).natAbs) ≤ 3 * latticeRadius (j - i) := by
    refine (Finset.sum_le_sum fun k _ => show ((j - i) k).natAbs ≤ latticeRadius (j - i)
      from Finset.le_sup (f := fun k => ((j - i) k).natAbs) (Finset.mem_univ k)).trans_eq ?_
    simp
  refine (Nat.cast_le.mpr hn).trans ?_
  rw [le_div_iff₀' ha, Nat.cast_mul, Nat.cast_ofNat]
  linarith

private theorem positive_cube (p : NormalizationTest) :
    ∃ (x : Position) (h c : ℝ), 0 < h ∧ h ≤ 1 / 6 ∧ 0 < c ∧
      ∀ y, dist y x ≤ h → c ≤ p.test y := by
  obtain ⟨x, hx⟩ : ∃ x, p.test x ≠ 0 := by
    by_contra! h
    exact p.nonzero (SchwartzMap.ext h)
  obtain ⟨c, hc, hcx⟩ := exists_between ((p.nonnegative x).lt_of_ne hx.symm)
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp
    ((p.test.continuous.tendsto x).eventually_const_lt hcx)
  refine ⟨x, min (r / 2) (1 / 6), c, by positivity, min_le_right _ _, hc, ?_⟩
  exact fun y hy => (hb (hy.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr)))).le

theorem exists_axial_normalization (ν : CriticalState) (p : NormalizationTest) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ),
      axialCorrelation ν ⌊1 / a⌋₊ ≤ C * normalization ν p a ^ 2 := by
  obtain ⟨x, h, c, hh, hs, hc, hpos⟩ := positive_cube p
  let b := h ^ 3 / 2 * c
  have hb : 0 < b := by unfold b; positivity
  refine ⟨(b ^ 2)⁻¹, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, (tendsto_cube_count_right hh x).eventually_const_le
    (half_lt_self (pow_pos hh _))] with a ha ht
  change 0 < a at ha
  let U := cubeSites a h x
  let q := axialCorrelation ν ⌊1 / a⌋₊
  have hq : 0 ≤ q := (Overlap.axial_pos ν (1/a)).le
  let F (z : Site × Site) := (a ^ 3 * p.test (latticePoint a z.1)) *
    (a ^ 3 * p.test (latticePoint a z.2)) * spinCorrelation ν (z.2 - z.1)
  have hf : HasSum F (normalization ν p a ^ 2) := IsingI.normalization_sq_hasSum ν p ha
  rw [le_inv_mul_iff₀ (by positivity)]
  calc
    b ^ 2 * q ≤ ((a^3 * U.card) * c) ^ 2 * q :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le
        (mul_le_mul_of_nonneg_right ht hc.le) _) hq
    _ = ∑ _z ∈ U ×ˢ U, (a ^ 3 * c) * (a ^ 3 * c) * q := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul]
      ring
    _ ≤ ∑ z ∈ U ×ˢ U, F z := by
      refine Finset.sum_le_sum fun z hz => ?_
      obtain ⟨hi, hj⟩ := Finset.mem_product.mp hz
      have h₁ := hpos _ (cube_close ha hh hi)
      have h₂ := hpos _ (cube_close ha hh hj)
      have h₃ := cube_pair ν ha hh hs hi hj
      unfold F
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity))
        (mul_le_mul_of_nonneg_left h₂ (by positivity)) (by positivity)
        (mul_nonneg (by positivity) (hc.le.trans h₁))) h₃ hq
        (mul_nonneg (mul_nonneg (by positivity) (hc.le.trans h₁))
          (mul_nonneg (by positivity) (hc.le.trans h₂)))
    _ ≤ _ := (hf.summable.sum_le_tsum _ fun z _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (p.nonnegative _))
        (mul_nonneg (by positivity) (p.nonnegative _))) (spinCorrelation_nonneg ν _)).trans_eq
          hf.tsum_eq

end UniqueCFT.Sharp

end

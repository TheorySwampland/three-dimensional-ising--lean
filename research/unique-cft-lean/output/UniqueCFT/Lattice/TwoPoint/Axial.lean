module

public import UniqueCFT.Lattice.TwoPoint.Basic
import UniqueCFT.Lattice.TwoPoint.Test

/-! A squeeze at an axis point via the inner and outer sampling windows.
The inner window has ℓ¹ radius smaller than the axial distance, while
the outer window has one coordinate larger than that distance. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.TwoPoint

open Filter Metric QFTInfra.Foundation
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (spinCorrelation axialCorrelation)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState
  (axial_antitone axial_le_spinCorrelation spinCorrelation_le_axial)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel}

/-- Every site in the inner window gives an upper bound at distance n. -/
theorem axial_le_inner (ν : CriticalState) {b d s : ℝ} (hb : 0 < b)
    (hd : 0 < d) (hds : d < s) {n : ℕ} (hn : s - d / 2 ≤ b * n)
    {y : Site} (hy : dist (latticePoint b y) (Pi.single 0 (s - d)) < d / 8) :
    axialCorrelation ν n ≤ spinCorrelation ν y := by
  refine (axial_antitone ν ?_).trans (axial_le_spinCorrelation ν y)
  have hc (i : Fin 3) :
      |b * (y i : ℝ) - (Pi.single 0 (s - d) : Point 2) i| < d / 8 :=
    (Real.dist_eq _ _).symm.trans_lt ((dist_le_pi_dist _ _ i).trans_lt hy)
  have h₀ : |b * (y 0 : ℝ)| < s - d + d / 8 := by
    have h : |b * (y 0 : ℝ) - (s - d)| < d / 8 := by simpa using hc 0
    rw [abs_lt] at h ⊢
    constructor <;> linarith
  have h₁ : |b * (y 1 : ℝ)| < d / 8 := by simpa using hc 1
  have h₂ : |b * (y 2 : ℝ)| < d / 8 := by simpa using hc 2
  rw [← Nat.cast_le (α := ℝ), ← mul_le_mul_iff_right₀ hb, Fin.sum_univ_three]
  simp only [Nat.cast_add, mul_add, mul_natAbs hb]
  linarith only [hn, hd, h₀, h₁, h₂]

/-- Every site in the outer window gives a lower bound at distance n. -/
theorem outer_le_axial (ν : CriticalState) {b d s : ℝ} (hb : 0 < b)
    (hd : 0 < d) {n : ℕ} (hn : b * n ≤ s + d / 2)
    {y : Site} (hy : dist (latticePoint b y) (Pi.single 0 (s + d)) < d / 8) :
    spinCorrelation ν y ≤ axialCorrelation ν n := by
  refine (spinCorrelation_le_axial ν y 0).trans (axial_antitone ν ?_)
  have h₀ : |b * (y 0 : ℝ) - (s + d)| < d / 8 := by
    have h := (dist_le_pi_dist _ _ 0).trans_lt hy
    simpa only [Real.dist_eq, Pi.single_eq_same, latticePoint] using h
  rw [← Nat.cast_le (α := ℝ), ← mul_le_mul_iff_right₀ hb, mul_natAbs hb]
  refine le_trans ?_ (le_abs_self _)
  linarith only [hn, hd, (abs_lt.mp h₀).1]

private theorem shifts (hK : RepresentsSeparatedMoments μ K)
    {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d < s ∧
      K 2 ![0, Pi.single 0 (s - d)] < K 2 ![0, Pi.single 0 s] + ε ∧
      K 2 ![0, Pi.single 0 s] - ε < K 2 ![0, Pi.single 0 (s + d)] := by
  have hn : (Pi.single 0 s : Point 2) ≠ 0 := by
    intro he
    have he' := congrFun he 0
    simp [hs.ne'] at he'
  have hc : Continuous (fun t : ℝ => (Pi.single 0 t : Point 2)) := by
    apply continuous_pi
    intro i
    by_cases hi : i = 0
    · simp [hi]; exact continuous_id
    · simp [hi]; exact continuous_const
  have ht := (continuousAt_pair hK hn).tendsto.comp (hc.tendsto s)
  have hzero : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hm : Tendsto (fun d => s - d) (𝓝[>] (0 : ℝ)) (𝓝 s) := by
    simpa using hzero.const_sub s
  have hp : Tendsto (fun d => s + d) (𝓝[>] (0 : ℝ)) (𝓝 s) := by
    simpa using hzero.const_add s
  obtain ⟨d, hd, hm', hp'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hs)).and
    (((ht.comp hm).eventually_lt_const (lt_add_of_pos_right _ hε)).and
      ((ht.comp hp).eventually_const_lt (sub_lt_self _ hε)))).exists
  exact ⟨d, hd.1, hd.2, hm', hp'⟩

private theorem axis_ne_zero {s : ℝ} (hs : 0 < s) : (Pi.single 0 s : Point 2) ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [hs.ne'] at this

/-- The axis limit needs neither a power bound nor dilation covariance.
Both comparison windows are separated from the origin. -/
theorem axial_limit (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) :
    AxialLimit ν p a (fun s => K 2 ![0, Pi.single 0 s]) := by
  intro s hs n hn
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d, hd, hds, hin, hout⟩ := shifts hK hs (half_pos hε)
  have hδ : 0 < d / 8 := by positivity
  have hi := two_point_sample hμ hK (axis_ne_zero (sub_pos.mpr hds)) hδ (half_pos hε)
  have ho := two_point_sample hμ hK (axis_ne_zero (add_pos hs hd)) hδ (half_pos hε)
  filter_upwards [hi, ho, hn.eventually_const_le (sub_lt_self s (half_pos hd)),
    hn.eventually_le_const (lt_add_of_pos_right s (half_pos hd))] with j hj hk hlow hupp
  obtain ⟨y, hy, hyl⟩ := hj.1
  obtain ⟨z, hz, hzu⟩ := hk.2
  have ht := (div_le_div_of_nonneg_right (axial_le_inner ν (hμ.1.1 j) hd hds hlow hy)
    (sq_nonneg _)).trans_lt hyl
  have hb := hzu.trans_le (div_le_div_of_nonneg_right (outer_le_axial ν (hμ.1.1 j) hd hupp hz)
    (sq_nonneg _))
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hin, hout, ht, hb]

end UniqueCFT.TwoPoint
end


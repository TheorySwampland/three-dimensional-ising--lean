module

public import StressTensor.Affine.Norm.Scalar.Single
import StressTensor.Affine.Norm.Sum
import StressTensor.Affine.Partition.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The scalar field is divided by its uniform bound and split by
a finite lattice partition. Since the score sees only observed sites,
the scalar field can be arbitrary outside the domain. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Norm.Scalar

open Filter MeasureTheory QFTModel.Ising3D UniqueCFT.Observation UniqueCFT.Transfer
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open StressTensor.Affine.Partition (weight weight_nonneg weight_le weight_zero)

variable (ν : CriticalState) (D : Finset Site) (b : Site → ℝ)

theorem score_congr {u v : Site → ℝ} (h : ∀ i ∈ D, u i = v i) :
    score ν D b 0 u = score ν D b 0 v := by
  have he : direction D b 0 u = direction D b 0 v := by
    funext ω
    ext i
    simp only [direction, record, rawDirection, change, WithLp.ofLp_toLp, h i.val i.property]
  rw [score, score, he]

theorem score_sum (J : Finset Site) (u : Site → Site → ℝ) (y : Space D) :
    score ν D b 0 (∑ x ∈ J, u x) y = ∑ x ∈ J, score ν D b 0 (u x) y := by
  induction J using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Norm.score_null ν D b y
  | @insert x J hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ih]
    simpa only [add_zero] using score_add ν D b 0 (u x) 0 (∑ z ∈ J, u z) y

theorem sum_scaled {ρ : Measure (Space D)} {C L : ℝ} (hL : 0 ≤ L)
    (J : Finset Site) (u : Site → Site → ℝ) (γ : Site → ℝ)
    (he : ∀ i ∈ D, L * ∑ x ∈ J, u x i = γ i)
    (hb : ∀ x ∈ J, L2Bound ρ (score ν D b 0 (u x)) C) :
    L2Bound ρ (score ν D b 0 γ) (L * (J.card * C)) := by
  have hu : score ν D b 0 (L • ∑ x ∈ J, u x) = score ν D b 0 γ := by
    apply score_congr
    intro i hi
    rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, he i hi]
  have h := (L2Bound.sum J (X := fun x => score ν D b 0 (u x)) (e := fun _ => C) hb).const_mul L
  rw [abs_of_nonneg hL, Finset.sum_const, nsmul_eq_mul] at h
  rw [← hu]
  refine h.congr (.of_forall fun y => ?_)
  simpa only [smul_zero, score_sum] using
    (score_smul ν D b 0 (∑ x ∈ J, u x) L y).symm

theorem global_of_single {ν : CriticalState} {dmax : ℝ} (h : SingleBound ν dmax) :
    GlobalBound ν dmax := by
  obtain ⟨l, C, hl, hC, hc⟩ := h
  refine ⟨(16/l+3)^3*C, by positivity, ?_⟩
  filter_upwards [hc, Partition.mesh hl] with s hs hg
  intro M hM o D hD b hb T L hL γ hγ
  obtain ⟨w, hw, hw₁, hw₂⟩ := hg
  obtain ⟨J, hJ, hsum, _⟩ := Partition.cover hl hM hw hw₁ o
  let u (x i : Site) := if i ∈ D then weight w x i * (L⁻¹ * γ i) else 0
  have he (i : Site) (hi : i ∈ D) : L * ∑ x ∈ J, u x i = γ i := by
    simp only [u, ite_eq_left hi, ← Finset.sum_mul, hsum i (hD i hi), one_mul]
    rcases hL.eq_or_lt with hz | hp
    · have hi' : γ i = 0 := abs_nonpos_iff.mp ((hγ i hi).trans_eq hz.symm)
      rw [hi', mul_zero, mul_zero]
    exact mul_inv_cancel_left₀ hp.ne' _
  have hu (x i : Site) : |u x i| ≤ 1 := by
    by_cases hi : i ∈ D
    · unfold u
      rw [ite_eq_left hi, abs_mul, abs_of_nonneg (weight_nonneg ..)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (weight_le hw x i)).trans ?_
      rcases hL.eq_or_lt with hz | hp
      · simp [← hz]
      rw [abs_mul, abs_inv, abs_of_pos hp, inv_mul_le_iff₀ hp, mul_one]
      exact hγ i hi
    simp [u, hi]
  have hz (x i : Site) (hi : l*s/2 ≤ (latticeRadius (i-x) : ℝ)) : u x i = 0 := by
    have hi' : (w:ℝ) ≤ latticeRadius (i-x) := by linarith only [hi, hw₂, hw]
    simp [u, weight_zero hw x i hi']
  have hh := sum_scaled ν D b hL J u γ he (fun x _ => hs D b hb x T (u x) (hu x) (hz x))
  refine hh.mono ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJ hC.le) hL).trans_eq
    (by ring)

theorem global_bound {dmax : ℝ} (hd : 0 < dmax) : GlobalBound ν dmax :=
  global_of_single (single_bound ν hd)

end StressTensor.Affine.Norm.Scalar
end

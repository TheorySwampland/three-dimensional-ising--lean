module

public import UniqueCFT.Model.Report.Projection.Extension
public import UniqueCFT.Conformal.Radial.Affine
public import UniqueCFT.Lattice.Report.Projection.Signed

/-! Translate a bounded local discrepancy to the report at the
origin. Subtracting the uniform letter probability makes the
resulting kernel perturbation sum to zero pointwise. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open QFTModel.Ising3D QFTInfra.Foundation MeasureTheory Filter Coupling Lift
open QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial (localSpace localSpace_mono shift_ae exists_bounded_local)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {i : P.menu.I}
    {μ : FieldLaw} {n : ℕ} {hn : 0 < n} {Δ : ℝ} {K : Kernel P.menu.A}
    {a : ℕ → ℝ} {d : Lp ℝ 2 μ.toMeasure}

theorem translate_to_origin (hμ : IsSubsequentialScalingLimit ν p a μ) (z : Site) {R : ℝ}
    (hd : d ∈ localSpace μ (Metric.ball (latticePoint 1 z) R)) :
    shiftLp hμ (latticePoint 1 (-z)) d ∈ localSpace μ (Metric.ball 0 R) := by
  refine localSpace_mono μ ?_ (shiftLp_local hμ _ hd)
  rintro _ ⟨x,hx,rfl⟩
  have he : latticePoint 1 (-z) = -latticePoint 1 z := by
    funext j
    simp [latticePoint]
  change dist (x + latticePoint 1 (-z)) 0 < R
  rw [he,dist_zero_right,← sub_eq_add_neg,← dist_eq_norm]
  exact hx

theorem centered_signed (h : Fixed P i μ n hn Δ K)
    (hμ : IsSubsequentialScalingLimit ν p a μ) (z : Site)
    (hd : d ∈ localSpace μ (Metric.ball (latticePoint 1 z) (P.menu.radius i)))
    (hb : ∃ B : ℝ, ∀ᵐ X ∂μ.toMeasure, |d X| ≤ B) :
    ∃ L : Signed P i, ∀ᵐ X ∂μ.toMeasure, ∀ y,
      L.val y X = shiftLp hμ (latticePoint 1 (-z)) d X *
        ((K X).mass y - (Fintype.card P.menu.A : ℝ)⁻¹) := by
  obtain ⟨B,hB⟩ := hb
  let v := latticePoint 1 (-z)
  have hs : ∀ᵐ X ∂μ.toMeasure, |shiftLp hμ v d X| ≤ B := by
    filter_upwards [shift_ae hμ v d,
      (shift_preserving hμ v).quasiMeasurePreserving.ae hB] with X hX hX'
    rw [hX]
    exact hX'
  obtain ⟨f,hf,⟨C,hC⟩,he⟩ :=
    exists_bounded_local (translate_to_origin hμ z hd) ⟨B,hs⟩
  obtain ⟨r,_,hr,hL⟩ := h.support
  let b := (Fintype.card P.menu.A : ℝ)⁻¹
  let L : Signed P i :=
    { val := fun y X => f X * ((K X).mass y - b)
      localAt := fun y => hf.mul (((hL y).mono
        (localField_mono (Metric.ball_subset_ball hr.le)) le_rfl).sub measurable_const)
      bounded := by
        refine ⟨C * (1 + |b|),fun y X => ?_⟩
        rw [abs_mul]
        refine mul_le_mul (hC X) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hC X))
        refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
        rw [abs_of_pos ((K X).positive y)]
        exact (K X).le_one y
      zero := by
        intro X
        have hcard : (Fintype.card P.menu.A : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr (K X).nonempty).ne'
        rw [← Finset.mul_sum,Finset.sum_sub_distrib,(K X).total,Finset.sum_const,
          Finset.card_univ,nsmul_eq_mul,mul_inv_cancel₀ hcard,sub_self,mul_zero] }
  refine ⟨L,?_⟩
  filter_upwards [he] with X hX
  intro y
  rw [hX]

end UniqueCFT.Report.Projection
end

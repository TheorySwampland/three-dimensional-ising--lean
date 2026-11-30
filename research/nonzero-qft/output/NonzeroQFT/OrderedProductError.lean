module

public import NonzeroQFT.OrderedProduct
public import NonzeroQFT.InsertionSpectrumCutoff
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The real right-to-left telescope uses the insertion tail only on actual suffix vectors. -/

@[expose] public section
noncomputable section

open Set Hilbert6.Spectral.Unbounded
open scoped InnerProductSpace

namespace NonzeroQFT

open ConstructiveQFT.Model.Ising3D.ScalingLimit

local notation "Z" => (Fin 3 → ℂ)

section

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- A one-insertion error contracts through the real displacement in the same factor.
The tail estimate is evaluated on the exact suffix, before any truncated prefix acts. -/
theorem norm_orderedApply_comp_sub_le {n : ℕ}
    (S : Fin n → H →L[ℂ] H) (hS : ∀ j, ‖S j‖ ≤ 1)
    (B : H →L[ℂ] H) (Ω : H) (u : Fin (n + 1) → H) (a : Fin n → H)
    (hbase : u (Fin.last n) = Ω) (hstep : ∀ j : Fin n, u j.castSucc = S j (a j))
    {R ε : ℝ} (hR : 1 ≤ R) (hε : 0 ≤ ε) (hB : ‖B‖ ≤ R)
    (htail : ∀ j : Fin n, ‖a j - B (u j.succ)‖ ≤ R * ε) :
    ‖orderedApply (fun j => (S j).comp B) Ω - u 0‖ ≤ (n : ℝ) * R ^ n * ε := by
  apply norm_orderedApply_sub_le _ Ω u hbase hR hε
  · intro j
    exact ((S j).opNorm_comp_le B).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hS j)).trans hB)
  · intro j
    rw [ContinuousLinearMap.comp_apply, hstep j, ← map_sub]
    calc
      _ ≤ ‖S j‖ * ‖B (u j.succ) - a j‖ := (S j).le_opNorm _
      _ ≤ ‖B (u j.succ) - a j‖ := mul_le_of_le_one_left (norm_nonneg _) (hS j)
      _ ≤ R * ε := (norm_sub_rev ..).trans_le (htail j)

end

/-- The universal double-exponential factor in the real cutoff tail (A36). -/
def orderedCutoffTailRate (B R : ℝ) : ℝ :=
  Real.exp (-(Real.log 2 / 2) * Real.exp (R ^ 2 / (16 * B)))

theorem orderedCutoffTailRate_nonneg (B R : ℝ) : 0 ≤ orderedCutoffTailRate B R :=
  Real.exp_nonneg _

theorem orderedCutoffTailRate_antitone {B R S : ℝ} (hB : 0 < B) (hR : 0 ≤ R) (hRS : R ≤ S) :
    orderedCutoffTailRate B S ≤ orderedCutoffTailRate B R := by
  unfold orderedCutoffTailRate
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (by
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith)
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (pow_le_pow_left₀ hR hRS 2) (by positivity))

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

/-- The single-cutoff error of an entire real ordered product. -/
theorem norm_orderedSpectralCutoff_sub_reference_le {n : ℕ}
    (hA : IsSelfAdjoint A) (S : Fin n → H →L[ℂ] H) (hS : ∀ j, ‖S j‖ ≤ 1)
    (Ω : H) (u : Fin (n + 1) → H) (a : Fin n → H)
    (hbase : u (Fin.last n) = Ω) (hstep : ∀ j : Fin n, u j.castSucc = S j (a j))
    {B R : ℝ} (hR : 1 ≤ R) (hBR : Real.sqrt B ≤ R)
    (htail : ∀ j : Fin n, ‖a j - insertionSpectralCutoff hA R (u j.succ)‖ ≤
      Real.sqrt B * orderedCutoffTailRate B R) :
    ‖orderedApply (fun j => (S j).comp (insertionSpectralCutoff hA R)) Ω - u 0‖ ≤
      (n : ℝ) * R ^ n * orderedCutoffTailRate B R := by
  apply norm_orderedApply_comp_sub_le S hS _ Ω u a hbase hstep hR (orderedCutoffTailRate_nonneg _ _)
    (norm_insertionSpectralCutoff_le hA (zero_le_one.trans hR))
  exact fun j => (htail j).trans (mul_le_mul_of_nonneg_right hBR (orderedCutoffTailRate_nonneg _ _))

/-- A39 for an ordered product of bounded spectral cutoffs and contractions. -/
theorem norm_orderedSpectralCutoff_double_sub_le {n : ℕ}
    (hA : IsSelfAdjoint A) (S : Fin n → H →L[ℂ] H) (hS : ∀ j, ‖S j‖ ≤ 1)
    (Ω : H) (u : Fin (n + 1) → H) (a : Fin n → H)
    (hbase : u (Fin.last n) = Ω) (hstep : ∀ j : Fin n, u j.castSucc = S j (a j))
    {B R : ℝ} (hB : 0 < B) (hR : 1 ≤ R) (hBR : Real.sqrt B ≤ R)
    (htail : ∀ r : ℝ, R ≤ r → ∀ j : Fin n,
      ‖a j - insertionSpectralCutoff hA r (u j.succ)‖ ≤
        Real.sqrt B * orderedCutoffTailRate B r) :
    ‖orderedApply (fun j => (S j).comp (insertionSpectralCutoff hA (2 * R))) Ω -
      orderedApply (fun j => (S j).comp (insertionSpectralCutoff hA R)) Ω‖ ≤
        (2 * (n : ℝ)) * (2 * R) ^ n * orderedCutoffTailRate B R := by
  let V (r : ℝ) := orderedApply (fun j => (S j).comp (insertionSpectralCutoff hA r)) Ω
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hR2 : R ≤ 2 * R := by linarith
  have h1 := norm_orderedSpectralCutoff_sub_reference_le hA S hS Ω u a hbase hstep hR hBR (htail R le_rfl)
  have h2 := norm_orderedSpectralCutoff_sub_reference_le hA S hS Ω u a hbase hstep
    (hR.trans hR2) (hBR.trans hR2) (htail (2 * R) hR2)
  have hnorm : ‖V (2 * R) - V R‖ ≤ ‖V (2 * R) - u 0‖ + ‖V R - u 0‖ := by
    simpa only [dist_eq_norm, norm_sub_rev (u 0)] using dist_triangle (V (2 * R)) (u 0) (V R)
  refine hnorm.trans ((add_le_add h2 h1).trans ?_)
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hrate := orderedCutoffTailRate_antitone hB hR0 hR2
  calc
    _ ≤ (n : ℝ) * (2 * R) ^ n * orderedCutoffTailRate B R +
        (n : ℝ) * (2 * R) ^ n * orderedCutoffTailRate B R :=
      add_le_add (mul_le_mul_of_nonneg_left hrate (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hR0 hR2 n) hn) (orderedCutoffTailRate_nonneg _ _))
    _ = _ := by ring

omit [CompleteSpace H] in
theorem orderedPointFactors_comp {n : ℕ} (Q : Z → H →L[ℂ] H) (t : ℝ)
    (z : Fin (n + 1) → Z) (B : H →L[ℂ] H) (j : Fin (n + 1)) :
    orderedPointFactors Q B t z j =
      (orderedPointFactors Q (ContinuousLinearMap.id ℂ H) t z j).comp B := by
  refine Fin.cases ?_ (fun k => ?_) j <;> simp [orderedPointFactors]

omit [CompleteSpace H] in
theorem orderedMomentFactors_comp {n : ℕ} (Q : Z → H →L[ℂ] H) (t : ℝ)
    (z : Fin n → Z) (B : H →L[ℂ] H) (j : Fin (n + 1)) :
    orderedMomentFactors Q B t z j =
      (orderedMomentFactors Q (ContinuousLinearMap.id ℂ H) t z j).comp B := by
  refine Fin.cases ?_ (fun k => ?_) j <;> simp [orderedMomentFactors]

/-- The vector form of A39, for a real configuration satisfying the suffix identities. -/
theorem norm_orderedPointCutoff_double_sub_le {n : ℕ}
    (hA : IsSelfAdjoint A) (Q : Z → H →L[ℂ] H)
    (hQ : ∀ z, 0 < coordinateTubeMargin 0 z → ‖Q z‖ ≤ 1)
    (Ω : H) {t : ℝ} {z : Fin (n + 1) → Z} (hz : z ∈ orderedPointTube n t)
    (u : Fin (n + 2) → H) (a : Fin (n + 1) → H)
    (hbase : u (Fin.last (n + 1)) = Ω)
    (hstep : ∀ j : Fin (n + 1),
      u j.castSucc = orderedPointFactors Q (ContinuousLinearMap.id ℂ H) t z j (a j))
    {B R : ℝ} (hB : 0 < B) (hR : 1 ≤ R) (hBR : Real.sqrt B ≤ R)
    (htail : ∀ r : ℝ, R ≤ r → ∀ j : Fin (n + 1),
      ‖a j - insertionSpectralCutoff hA r (u j.succ)‖ ≤
        Real.sqrt B * orderedCutoffTailRate B r) :
    ‖orderedPointCutoff Q (insertionSpectralCutoff hA (2 * R)) Ω t z -
      orderedPointCutoff Q (insertionSpectralCutoff hA R) Ω t z‖ ≤
        (2 * ((n + 1 : ℕ) : ℝ)) * (2 * R) ^ (n + 1) * orderedCutoffTailRate B R := by
  have hlinks := norm_orderedPointFactors_le Q hQ (ContinuousLinearMap.id ℂ H)
    ContinuousLinearMap.norm_id_le hz
  have hfac (C : H →L[ℂ] H) : orderedPointFactors Q C t z = fun j =>
      (orderedPointFactors Q (ContinuousLinearMap.id ℂ H) t z j).comp C :=
    funext (orderedPointFactors_comp Q t z C)
  simp only [orderedPointCutoff]
  rw [hfac (insertionSpectralCutoff hA (2 * R)), hfac (insertionSpectralCutoff hA R)]
  exact norm_orderedSpectralCutoff_double_sub_le hA _ hlinks Ω u a hbase hstep hB hR hBR htail

/-- The scalar form of A39, paired with the vacuum after estimating the real product. -/
theorem norm_orderedMomentCutoff_double_sub_le {n : ℕ}
    (hA : IsSelfAdjoint A) (Q : Z → H →L[ℂ] H)
    (hQ : ∀ z, 0 < coordinateTubeMargin 0 z → ‖Q z‖ ≤ 1)
    (Ω : H) {t : ℝ} {z : Fin n → Z} (hz : z ∈ orderedGapTube n t)
    (u : Fin (n + 2) → H) (a : Fin (n + 1) → H)
    (hbase : u (Fin.last (n + 1)) = Ω)
    (hstep : ∀ j : Fin (n + 1),
      u j.castSucc = orderedMomentFactors Q (ContinuousLinearMap.id ℂ H) t z j (a j))
    {B R : ℝ} (hB : 0 < B) (hR : 1 ≤ R) (hBR : Real.sqrt B ≤ R)
    (htail : ∀ r : ℝ, R ≤ r → ∀ j : Fin (n + 1),
      ‖a j - insertionSpectralCutoff hA r (u j.succ)‖ ≤
        Real.sqrt B * orderedCutoffTailRate B r) :
    ‖orderedMomentCutoff Q (insertionSpectralCutoff hA (2 * R)) Ω t z -
      orderedMomentCutoff Q (insertionSpectralCutoff hA R) Ω t z‖ ≤
        ‖Ω‖ * ((2 * ((n + 1 : ℕ) : ℝ)) * (2 * R) ^ (n + 1) * orderedCutoffTailRate B R) := by
  have hlinks := norm_orderedMomentFactors_le Q hQ (ContinuousLinearMap.id ℂ H)
    ContinuousLinearMap.norm_id_le hz
  have h := norm_orderedSpectralCutoff_double_sub_le hA _ hlinks Ω u a hbase hstep hB hR hBR htail
  have hfac (C : H →L[ℂ] H) : orderedMomentFactors Q C t z = fun j =>
      (orderedMomentFactors Q (ContinuousLinearMap.id ℂ H) t z j).comp C :=
    funext (orderedMomentFactors_comp Q t z C)
  simp only [orderedMomentCutoff, ← inner_sub_right]
  rw [hfac (insertionSpectralCutoff hA (2 * R)), hfac (insertionSpectralCutoff hA R)]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

end

end NonzeroQFT

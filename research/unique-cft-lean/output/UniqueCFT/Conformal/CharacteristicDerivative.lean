module

public import UniqueCFT.Conformal.CharacteristicTest
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Directional derivatives of the real characteristic functional with a
polynomial weight. At order k, the integrable majorant for the next
derivative is the absolute value of the product with one new factor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology Real

/-- Finiteness of all absolute mixed moments of real smearings. -/
def IntegrableFieldProducts (μ : FieldLaw) : Prop :=
  ∀ (n : ℕ) (f : Fin n → RealTest),
    Integrable (fun ω : TemperedField => ∏ i, ω (f i)) μ.toMeasure

/-- The kth derivative of cosine as a phase shift. -/
def cosineJet (k : ℕ) (x : ℝ) : ℝ :=
  Real.cos (x + k * (π / 2))

theorem cosineJet_succ (k : ℕ) (x : ℝ) :
    cosineJet (k + 1) x = -Real.sin (x + k * (π / 2)) := by
  simp only [cosineJet, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc,
    Real.cos_add_pi_div_two]

theorem cosineJet_zero_of_even {k : ℕ} (hk : Even k) : cosineJet k 0 ≠ 0 := by
  obtain ⟨m, rfl⟩ := hk
  rw [cosineJet, zero_add, Nat.cast_add,
    show ((m : ℝ) + m) * (π / 2) = m * π by ring, Real.cos_nat_mul_pi]
  exact pow_ne_zero _ (by norm_num)

theorem continuous_cosineJet (k : ℕ) : Continuous (cosineJet k) := by
  unfold cosineJet
  fun_prop

theorem hasDerivAt_cosineJet (k : ℕ) (x : ℝ) :
    HasDerivAt (cosineJet k) (cosineJet (k + 1) x) x := by
  rw [cosineJet_succ]
  unfold cosineJet
  simpa only [Function.comp_def, mul_one] using
    ((hasDerivAt_id' x).add_const ((k : ℝ) * (π / 2))).cos

variable {μ : FieldLaw} {n : ℕ}

/-- A phase-shifted cosine with one product of smearings as its weight. -/
def weightedCosine (μ : FieldLaw) (k : ℕ) (u : RealTest) (f : Fin n → RealTest) : ℝ :=
  ∫ ω : TemperedField, cosineJet k (ω u) * ∏ i, ω (f i) ∂μ.toMeasure

theorem IntegrableFieldProducts.weighted (hμ : IntegrableFieldProducts μ)
    (k : ℕ) (u : RealTest) (f : Fin n → RealTest) :
    Integrable (fun ω : TemperedField => cosineJet k (ω u) * ∏ i, ω (f i)) μ.toMeasure := by
  have hc : Continuous (fun ω : TemperedField => cosineJet k (ω u) * ∏ i, ω (f i)) :=
    ((continuous_cosineJet k).comp (continuous_eval_const u)).mul
      (continuous_finsetProd _ fun i _ => continuous_eval_const (f i))
  refine (hμ n f).norm.mono' hc.measurable.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [norm_mul, Real.norm_eq_abs (cosineJet _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)

/-- Differentiating the source inserts one further smearing. -/
theorem hasDerivAt_weightedCosine (hμ : IntegrableFieldProducts μ)
    (k : ℕ) (u v : RealTest) (f : Fin n → RealTest) :
    HasDerivAt (fun t : ℝ => weightedCosine μ k (u + t • v) f)
      (weightedCosine μ (k + 1) u (Fin.cons v f)) 0 := by
  let F := fun (t : ℝ) (ω : TemperedField) => cosineJet k (ω (u + t • v)) * ∏ i, ω (f i)
  let vf : Fin (n + 1) → RealTest := Fin.cons v f
  let D := fun (t : ℝ) (ω : TemperedField) =>
    cosineJet (k + 1) (ω (u + t • v)) * ∏ i, ω (vf i)
  let B := fun ω : TemperedField => ‖∏ i, ω (vf i)‖
  have hd (ω : TemperedField) (t : ℝ) : HasDerivAt (fun s => F s ω) (D t ω) t := by
    have hl : HasDerivAt (fun s : ℝ => ω (u + s • v)) (ω v) t := by
      simp only [map_add, map_smul, smul_eq_mul]
      simpa using ((hasDerivAt_id' t).mul_const (ω v)).const_add (ω u)
    have h := ((hasDerivAt_cosineJet k _).comp t hl).mul_const (∏ i, ω (f i))
    simpa only [F, D, vf, Function.comp_def, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, mul_assoc] using h
  have hb (ω : TemperedField) (t : ℝ) : ‖D t ω‖ ≤ B ω := by
    dsimp only [D, B]
    rw [norm_mul, Real.norm_eq_abs (cosineJet _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (bound := B) (μ := μ.toMeasure)
    (s := Set.univ) (x₀ := (0 : ℝ)) Filter.univ_mem
    (Eventually.of_forall fun t => (hμ.weighted k (u + t • v) f).1)
    (hμ.weighted k (u + (0 : ℝ) • v) f)
    (hμ.weighted (k + 1) (u + (0 : ℝ) • v) vf).1
    (Eventually.of_forall fun ω t _ => hb ω t) (hμ _ vf).norm
    (Eventually.of_forall fun ω t _ => hd ω t)
  simpa only [D, F, vf, zero_smul, add_zero, weightedCosine] using hder.2

/-- Separate one affine weight before differentiating the characteristic source. -/
theorem weightedCosine_cons_add_smul (hμ : IntegrableFieldProducts μ)
    (k : ℕ) (u v w : RealTest) (t : ℝ) (f : Fin n → RealTest) :
    weightedCosine μ k u (Fin.cons (v + t • w) f) =
      weightedCosine μ k u (Fin.cons v f) + t * weightedCosine μ k u (Fin.cons w f) := by
  unfold weightedCosine
  rw [← integral_const_mul, ← integral_add (hμ.weighted k u (Fin.cons v f))
    ((hμ.weighted k u (Fin.cons w f)).const_mul t)]
  apply integral_congr_ae
  refine Eventually.of_forall fun ω => ?_
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, map_add, map_smul, smul_eq_mul]
  ring

/-- Two consecutive insertions can be exchanged. -/
theorem weightedCosine_swap (μ : FieldLaw) (k : ℕ) (u v w : RealTest) (f : Fin n → RealTest) :
    weightedCosine μ k u (Fin.cons v (Fin.cons w f)) =
      weightedCosine μ k u (Fin.cons w (Fin.cons v f)) := by
  apply integral_congr_ae
  refine Eventually.of_forall fun ω => ?_
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

/-- The product rule for one varying source and one varying insertion. -/
theorem hasDerivAt_weightedCosine_cons (hμ : IntegrableFieldProducts μ)
    (k : ℕ) (u v w z : RealTest) (f : Fin n → RealTest) :
    HasDerivAt (fun t : ℝ => weightedCosine μ k (u + t • v) (Fin.cons (w + t • z) f))
      (weightedCosine μ (k + 1) u (Fin.cons w (Fin.cons v f)) +
        weightedCosine μ k u (Fin.cons z f)) 0 := by
  simp_rw [weightedCosine_cons_add_smul hμ]
  have h₁ := hasDerivAt_weightedCosine hμ k u v (Fin.cons w f)
  have h₂ := (hasDerivAt_id' (0 : ℝ)).fun_mul (hasDerivAt_weightedCosine hμ k u v (Fin.cons z f))
  rw [weightedCosine_swap μ (k + 1) u w v f]
  simpa only [zero_smul, add_zero, one_mul, zero_mul] using h₁.fun_add h₂

end UniqueCFT
end

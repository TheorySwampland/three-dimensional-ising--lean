module

public import IsingI.Record.Basic
public import NonGaussianQFT.Sliding.Actual
import NonzeroQFT.AtlasUpperCubeGeometry
import NonzeroQFT.BalancedSusceptibility

/-!
# Choosing a cutoff for a source of arbitrary width

The critical two-point function bounds the mixed bubble on every finite
free subgraph. Beyond the reference radius each additional unit shell
costs at most a constant times the susceptibility mass divided by the radius.
-/

@[expose] public section
noncomputable section
namespace IsingI.Magnetic

open ConstructiveQFT.Model.Ising3D.ScalingLimit Record

/-- Reference field at the susceptibility scale. -/
def baseField (ν : CriticalState) (R : ℕ) : ℝ :=
  (Real.sqrt ((R : ℝ) ^ 3 * boxSusceptibility ν R))⁻¹

/-- Reference magnetization, written in terms of the box susceptibility. -/
def amplitude (ν : CriticalState) (R : ℕ) : ℝ :=
  Real.sqrt (boxSusceptibility ν R / (R : ℝ) ^ 3)

/-- Bubble divided by the square-susceptibility mass. -/
def loss (ν : CriticalState) (R : ℕ) : ℝ := bubble ν R / mass ν R

variable (ν : CriticalState) {R : ℕ}

theorem amplitude_pos (hR : 0 < R) : 0 < amplitude ν R := by
  have := ν.boxSusceptibility_pos R
  unfold amplitude
  positivity

theorem baseField_pos (hR : 0 < R) : 0 < baseField ν R := by
  have := ν.boxSusceptibility_pos R
  unfold baseField
  positivity

theorem amplitude_sq (hR : 0 < R) :
    amplitude ν R ^ 2 = boxSusceptibility ν R / (R : ℝ) ^ 3 :=
  Real.sq_sqrt (div_nonneg (ν.boxSusceptibility_pos R).le (by positivity))

theorem baseField_mul_susceptibility (hR : 0 < R) :
    baseField ν R * boxSusceptibility ν R = amplitude ν R := by
  have hχ := ν.boxSusceptibility_pos R
  have hb := baseField_pos ν hR
  have ha := amplitude_pos ν hR
  apply (sq_eq_sq₀ (by positivity) ha.le).mp
  rw [mul_pow, amplitude_sq ν hR, baseField, inv_pow, Real.sq_sqrt (by positivity)]
  field_simp

theorem mass_eq_amplitude (hR : 0 < R) :
    mass ν R = amplitude ν R ^ 2 * boxSusceptibility ν R := by
  rw [mass, amplitude_sq ν hR]
  ring

/-- Cauchy–Schwarz on the whole cube is enough for the lower bound. -/
theorem loss_lower (hR : 0 < R) : 1 / 27 ≤ loss ν R := by
  have hR' : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hcs : boxSusceptibility ν R ^ 2 ≤ ((box R).card : ℝ) * bubble ν R := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      boxSusceptibility, bubble] using
      Finset.sum_mul_sq_le_sq_mul_sq (box R) (fun _ => (1 : ℝ)) (spinCorrelation ν)
  have hc : ((box R).card : ℝ) ≤ 27 * (R : ℝ) ^ 3 := by
    rw [box_card_cast]
    calc
      _ ≤ (3 * (R : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := by ring
  have h := hcs.trans (mul_le_mul_of_nonneg_right hc (bubble_nonneg ν R))
  rw [loss, le_div_iff₀ (mass_pos ν hR), mass, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [h]

theorem loss_pos (hR : 0 < R) : 0 < loss ν R :=
  lt_of_lt_of_le (by norm_num) (loss_lower ν hR)

/-- Form of sliding infrared comparison convenient for unit shells. -/
theorem exists_axial_cutoff :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, 0 < R → ∀ n : ℕ, R ≤ n →
      (n : ℝ) * axialCorrelation ν n ≤ K * boxSusceptibility ν R / (R : ℝ) ^ 2 := by
  obtain ⟨E, hE, h⟩ := ν.axial_sliding
  refine ⟨27 * E, by positivity, fun R hR n hn => (h R hR n hn).trans ?_⟩
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (ν.selectionMMS.axial_cube_le R hR) hE.le]

private theorem shell_le {A : ℝ} {n : ℕ}
    (h : (↑(n+1) : ℝ) * axialCorrelation ν (n+1) ≤ A) :
    bubble ν (n+1) ≤ bubble ν n + 26 * A ^ 2 := by
  have hq : 0 ≤ axialCorrelation ν (n+1) := ν.spinCorrelation_nonneg _
  have hsub : box n ⊆ box (n+1) := fun x hx => mem_box_iff_latticeRadius_le.mpr
    ((mem_box_iff_latticeRadius_le.mp hx).trans n.le_succ)
  have he : bubble ν (n+1) =
      (∑ x ∈ susceptibilityShell (n+1), spinCorrelation ν x ^ 2) + bubble ν n := by
    unfold bubble susceptibilityShell
    rw [Nat.add_sub_cancel, Finset.sum_sdiff hsub]
  rw [he, add_comm]
  apply add_le_add_right
  have hc : ((susceptibilityShell (n+1)).card : ℝ) ≤ 26 * (↑(n+1) : ℝ) ^ 2 := by
    rw [card_susceptibilityShell_succ]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  calc
    _ ≤ ∑ _x ∈ susceptibilityShell (n+1), axialCorrelation ν (n+1) ^ 2 := by
      apply Finset.sum_le_sum
      intro x hx
      exact pow_le_pow_left₀ (ν.spinCorrelation_nonneg x)
        ((ν.selectionMMS.upper x).trans_eq
          (congrArg _ (mem_susceptibilityShell_succ_iff.mp hx))) _
    _ = ((susceptibilityShell (n+1)).card : ℝ) * axialCorrelation ν (n+1) ^ 2 := by simp
    _ ≤ 26 * (↑(n+1) : ℝ) ^ 2 * axialCorrelation ν (n+1) ^ 2 :=
      mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = 26 * ((↑(n+1) : ℝ) * axialCorrelation ν (n+1)) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) (by norm_num)

/-- The mixed bubble costs linearly in the number of added shells. -/
theorem bubble_add_le {A : ℝ} (h : ∀ n : ℕ, R ≤ n → (n : ℝ) * axialCorrelation ν n ≤ A)
    (k : ℕ) : bubble ν (R+k) ≤ bubble ν R + 26 * A ^ 2 * (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, Nat.cast_succ]
    exact (shell_le ν (h _ (by omega : R ≤ R + k + 1))).trans (by linarith only [ih])

/-- A near/far split uniform over the source. The cutoff is
`R + floor (R * sqrt (d / χ_R))`, where `d` is the field susceptibility
per unit source mass. It is valid even when the response vanishes. -/
theorem exists_cutoff :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 0 < R → ∀ d : ℝ, 0 ≤ d → ∃ L : ℕ, R ≤ L ∧
      bubble ν L + axialCorrelation ν (L+1) * d ≤
        C * mass ν R * (loss ν R + Real.sqrt (d / boxSusceptibility ν R)) := by
  obtain ⟨K, hK, hax⟩ := exists_axial_cutoff ν
  refine ⟨1 + 26 * K ^ 2 + K, by positivity, fun R hR d hd => ?_⟩
  let χ := boxSusceptibility ν R
  let s := Real.sqrt (d / χ)
  let A := K * χ / (R : ℝ) ^ 2
  let k := ⌊(R : ℝ) * s⌋₊
  let L := R + k
  have hp : 0 < χ := ν.boxSusceptibility_pos R
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hA : 0 < A := by unfold A; positivity
  have hm := mass_pos ν hR
  have hw := loss_pos ν hR
  have hn : (k : ℝ) ≤ (R : ℝ) * s := Nat.floor_le (by positivity)
  have hn' : (R : ℝ) * s ≤ (↑(L+1) : ℝ) := by
    have h : (R : ℝ) * s < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    simp only [L, Nat.cast_succ, Nat.cast_add]
    linarith
  have ha (n : ℕ) (hn : R ≤ n) : (n : ℝ) * axialCorrelation ν n ≤ A := hax R hR n hn
  have hq : 0 ≤ axialCorrelation ν (L+1) := ν.spinCorrelation_nonneg _
  have hq' : (R : ℝ) * s * axialCorrelation ν (L+1) ≤ A :=
    (mul_le_mul_of_nonneg_right hn' hq).trans (ha _ (by unfold L; omega))
  have he : χ * s ^ 2 = d := by
    rw [show s = Real.sqrt (d / χ) from rfl, Real.sq_sqrt (div_nonneg hd hp.le),
      mul_div_cancel₀ _ hp.ne']
  have hfar : axialCorrelation ν (L+1) * d ≤ K * mass ν R * s := by
    calc
      _ = ((R : ℝ) * s * axialCorrelation ν (L+1)) * (χ * s / R) := by
        rw [← he]
        field_simp
      _ ≤ A * (χ * s / R) := mul_le_mul_of_nonneg_right hq' (by positivity)
      _ = _ := by unfold A χ mass; ring
  have hnear : bubble ν L ≤ bubble ν R + 26 * K ^ 2 * mass ν R * s := by
    refine (bubble_add_le ν ha k).trans ?_
    apply add_le_add_right
    calc
      _ ≤ 26 * A ^ 2 * ((R : ℝ) * s) := mul_le_mul_of_nonneg_left hn (by positivity)
      _ = _ := by unfold A χ mass; field_simp
  have hb : bubble ν R = mass ν R * loss ν R := by
    rw [loss, mul_div_cancel₀ _ hm.ne']
  refine ⟨L, Nat.le_add_right _ _, (add_le_add hnear hfar).trans ?_⟩
  rw [hb]
  change _ ≤ _ * _ * (loss ν R + s)
  linarith only [mul_nonneg hm.le hs, mul_nonneg (mul_nonneg hK.le hm.le) hw.le,
    mul_nonneg (mul_nonneg (sq_nonneg K) hm.le) hw.le]

end IsingI.Magnetic
end

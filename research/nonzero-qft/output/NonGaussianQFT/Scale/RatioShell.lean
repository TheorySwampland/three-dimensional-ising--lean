module

public import NonzeroQFT.BalancedSusceptibility
import NonzeroQFT.BalancedLowerActual
import NonzeroQFT.ContactKernel

/-! From a surface bound to the lower scale comparison for susceptibility.
Once the susceptibility per radius has dropped too far, each doubling of the
radius forces a further drop. The critical linear lower bound excludes this. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.SelectionMMS

variable {ν : CriticalState}

private theorem box_subset {r R : ℕ} (hr : r ≤ R) : box r ⊆ box R :=
  fun _ hx => mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hx).trans hr)

/-- The entire shell outside the inner cube is bounded by the axial
correlation at the inner radius times the volume of the larger cube. -/
theorem susceptibility_annulus_le (m : SelectionMMS ν) {R L : ℕ} (hR : 0 < R) (hL : 1 ≤ L) :
    boxSusceptibility ν (L * R) - boxSusceptibility ν R ≤
      (2 * (L : ℝ) + 1)^3 * (R : ℝ)^3 * axialCorrelation ν R := by
  have hsub := box_subset (show R ≤ L * R by simpa using Nat.mul_le_mul_right R hL)
  have hq : 0 ≤ axialCorrelation ν R := ν.spinCorrelation_nonneg _
  rw [boxSusceptibility, boxSusceptibility, ← Finset.sum_sdiff hsub, add_sub_cancel_right]
  calc
    _ ≤ ∑ _x ∈ box (L * R) \ box R, axialCorrelation ν R := by
      refine Finset.sum_le_sum fun x hx => (m.upper x).trans (m.antitone ?_)
      exact (lt_of_not_ge (mt mem_box_iff_latticeRadius_le.mpr (Finset.mem_sdiff.mp hx).2)).le
    _ = ((box (L * R) \ box R).card : ℝ) * axialCorrelation ν R := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans
        (card_box_mul_le L R hR)) hq

/-- A uniform positive lower bound prevents the ratio from shrinking by
one quarter at every subsequent doubling. Each such drop costs at least
one twenty-fourth, so finitely many iterations suffice. -/
private theorem no_doubling_decay (a : ℕ → ℝ) {R : ℕ} (hR : 0 < R)
    (ha : ∀ n : ℕ, 0 < n → 1 / 6 ≤ a n)
    (hstep : ∀ n : ℕ, R ≤ n → a n ≤ a R → a (2 * n) ≤ 3 / 4 * a n) : False := by
  have hiter (k : ℕ) : ∃ n : ℕ, R ≤ n ∧ a n + (k : ℝ) / 24 ≤ a R := by
    induction k with
    | zero => exact ⟨R, le_rfl, by simp⟩
    | succ k ih =>
      obtain ⟨n, hn, hk⟩ := ih
      have hle : a n ≤ a R := by linarith [Nat.cast_nonneg (α := ℝ) k]
      refine ⟨2 * n, by omega, ?_⟩
      rw [Nat.cast_succ]
      linarith only [hk, hstep n hn hle, ha n (hR.trans_le hn)]
  obtain ⟨k, hk⟩ := exists_nat_gt (24 * a R)
  obtain ⟨n, hn, hle⟩ := hiter k
  linarith only [ha n (hR.trans_le hn), hk, hle]

/-- If the susceptibility per radius at `t` is much larger, the surface
bound makes the next annulus carry at most half the current box mass. -/
private theorem double_step (m : SelectionMMS ν) {C : ℝ} {t n : ℕ}
    (ht : 0 < t) (hn : 0 < n)
    (hsurf : (n : ℝ)^6 * axialCorrelation ν n ≤
      C * (n : ℝ)^2 * boxSusceptibility ν n ^ 2 * (t : ℝ) / boxSusceptibility ν t)
    (hgap : 250 * C * (boxSusceptibility ν n / (n : ℝ)) ≤
      boxSusceptibility ν t / (t : ℝ)) :
    boxSusceptibility ν (2 * n) / ((2 * n : ℕ) : ℝ) ≤
      3 / 4 * (boxSusceptibility ν n / (n : ℝ)) := by
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hχt : 0 < boxSusceptibility ν t :=
    (by positivity : (0 : ℝ) < t / 6).trans_le (boxSusceptibility_linear_lower_critical ν t)
  have hχn : 0 ≤ boxSusceptibility ν n :=
    Finset.sum_nonneg fun x _ => ν.spinCorrelation_nonneg x
  have hs := (le_div_iff₀ hχt).mp hsurf
  rw [← mul_div_assoc, div_le_div_iff₀ hn' ht'] at hgap
  have hhalf : 125 * (n : ℝ)^3 * axialCorrelation ν n ≤ boxSusceptibility ν n / 2 := by
    apply (mul_le_mul_iff_right₀ (show 0 < (n : ℝ)^3 * boxSusceptibility ν t by positivity)).mp
    have hg := mul_le_mul_of_nonneg_right hgap
      (show 0 ≤ (n : ℝ)^2 * boxSusceptibility ν n by positivity)
    linarith only [hg, hs]
  have hann := m.susceptibility_annulus_le hn (show 1 ≤ (2 : ℕ) by decide)
  norm_num at hann
  push_cast
  field_simp
  linarith only [hann, hhalf]

/-- The susceptibility divided by radius is increasing up to a fixed factor. -/
theorem exists_susceptibility_linear_ratio (m : SelectionMMS ν)
    (hsurf : ∃ C : ℝ, 0 < C ∧ ∀ R t : ℕ, 32 ≤ R → 0 < t → t ≤ R →
      (R : ℝ)^6 * axialCorrelation ν R ≤
        C * (R : ℝ)^2 * boxSusceptibility ν R ^ 2 * (t : ℝ) / boxSusceptibility ν t) :
    ∃ K : ℝ, 0 < K ∧ ∀ t R : ℕ, 0 < t → t ≤ R →
      boxSusceptibility ν t / (t : ℝ) ≤ K * (boxSusceptibility ν R / (R : ℝ)) := by
  obtain ⟨C, hC, hsurf⟩ := hsurf
  refine ⟨250 * C + 32, by positivity, ?_⟩
  intro t R ht htR
  have hR := ht.trans_le htR
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hχR : 0 ≤ boxSusceptibility ν R :=
    Finset.sum_nonneg fun x _ => ν.spinCorrelation_nonneg x
  by_cases hlarge : 32 ≤ R
  · let a := fun n : ℕ => boxSusceptibility ν n / (n : ℝ)
    by_contra! hbad
    refine no_doubling_decay a hR ?_ ?_
    · intro n hn
      apply (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr
      linarith only [boxSusceptibility_linear_lower_critical ν n]
    · intro n hn hle
      apply m.double_step ht (hR.trans_le hn) (hsurf n t (hlarge.trans hn) ht (htR.trans hn))
      calc
        _ ≤ 250 * C * a R := mul_le_mul_of_nonneg_left hle (by positivity)
        _ ≤ (250 * C + 32) * a R :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hχR hR'.le)
        _ ≤ _ := hbad.le
  · have hmono : boxSusceptibility ν t ≤ boxSusceptibility ν R :=
      Finset.sum_le_sum_of_subset_of_nonneg (box_subset htR) fun x _ _ => ν.spinCorrelation_nonneg x
    have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht
    have hsmall : (R : ℝ) ≤ 32 := by exact_mod_cast (show R ≤ 32 by omega)
    calc
      _ ≤ boxSusceptibility ν R / (t : ℝ) :=
        div_le_div_of_nonneg_right hmono (by positivity)
      _ ≤ boxSusceptibility ν R := div_le_self hχR ht'
      _ = (R : ℝ) * (boxSusceptibility ν R / (R : ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hχR hR'.le)

/-- On dilating by a sufficiently large fixed integer, the annulus contains
at least the full mass of the original cube. The axial value at the inner
radius thus controls the average over the cube. -/
theorem exists_susceptibility_le_axial_of_ratio (m : SelectionMMS ν)
    (hratio : ∃ K : ℝ, 0 < K ∧ ∀ t R : ℕ, 0 < t → t ≤ R →
      boxSusceptibility ν t / (t : ℝ) ≤ K * (boxSusceptibility ν R / (R : ℝ))) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, 0 < R →
      boxSusceptibility ν R ≤ K * (R : ℝ)^3 * axialCorrelation ν R := by
  obtain ⟨K, hK, hratio⟩ := hratio
  obtain ⟨L, hL⟩ := exists_nat_ge (2 * K + 1)
  have hL' : 1 ≤ L := by exact_mod_cast (show (1 : ℝ) ≤ L by linarith)
  have hLp : 0 < (L : ℝ) := Nat.cast_pos.mpr hL'
  refine ⟨(2 * (L : ℝ) + 1)^3, by positivity, ?_⟩
  intro R hR
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hχR : 0 ≤ boxSusceptibility ν R :=
    Finset.sum_nonneg fun x _ => ν.spinCorrelation_nonneg x
  have hcomp := hratio R (L * R) hR (by simpa using Nat.mul_le_mul_right R hL')
  rw [Nat.cast_mul] at hcomp
  field_simp at hcomp
  have hdbl : 2 * boxSusceptibility ν R ≤ boxSusceptibility ν (L * R) := by
    apply (mul_le_mul_iff_right₀ hK).mp
    linarith only [hcomp, mul_le_mul_of_nonneg_right hL hχR, hχR]
  exact (show boxSusceptibility ν R ≤ boxSusceptibility ν (L * R) - boxSusceptibility ν R by
    linarith only [hdbl]).trans (m.susceptibility_annulus_le hR hL')

theorem exists_susceptibility_le_axial (m : SelectionMMS ν)
    (hsurf : ∃ C : ℝ, 0 < C ∧ ∀ R t : ℕ, 32 ≤ R → 0 < t → t ≤ R →
      (R : ℝ)^6 * axialCorrelation ν R ≤
        C * (R : ℝ)^2 * boxSusceptibility ν R ^ 2 * (t : ℝ) / boxSusceptibility ν t) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, 0 < R →
      boxSusceptibility ν R ≤ K * (R : ℝ)^3 * axialCorrelation ν R :=
  m.exists_susceptibility_le_axial_of_ratio (m.exists_susceptibility_linear_ratio hsurf)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.SelectionMMS

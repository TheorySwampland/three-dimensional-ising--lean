module

public import NonzeroQFT.AtlasUpperCubeGeometry
public import NonzeroQFT.PublishedInfrared

/-! Finite block estimates and their limits for the free lattice law. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter Set
open scoped Topology

/-- The normalized finite-volume kernel at the origin, retaining one on the diagonal. -/
def freeBoxPairKernel (β : ℝ) (n : ℕ) (x : Site) : ℝ :=
  if x = 0 then 1 else boxSpinProductMoment β n {0, x}

/-- The finite kernel is the ordinary pair observable, including coincident sites. -/
theorem freeBoxPairKernel_eq_boxExpectation (β : ℝ) (n : ℕ) (x : Site) :
    freeBoxPairKernel β n x =
      boxExpectation n β .free (fun σ => localSpin .free σ 0 * localSpin .free σ x) := by
  classical
  by_cases hx : x = 0
  · subst x
    have hzero : (0 : Site) ∈ box n := by
      simp [box, Int.neg_nonpos_of_nonneg (Int.natCast_nonneg n)]
    have hspin (σ : BoxConfig n) : localSpin .free σ 0 * localSpin .free σ 0 = 1 := by
      unfold localSpin
      rw [dite_eq_left hzero]
      split <;> norm_num
    simp only [freeBoxPairKernel, boxExpectation, hspin, one_mul]
    exact (div_self (freeBoxWeight_sum_pos β n).ne').symm
  · have hzero : (0 : Site) ∉ ({x} : Finset Site) := by
      simpa only [Finset.mem_singleton] using (Ne.symm hx)
    simp only [freeBoxPairKernel, ite_eq_right hx, boxSpinProductMoment,
      Finset.prod_insert hzero, Finset.prod_singleton]

/-- The origin-based box approximation to the normalized block spin second moment. -/
def freeBoxBlockAverage (β : ℝ) (n : ℕ) (B : Finset Site) : ℝ :=
  (1 / (B.card : ℝ) ^ 2) * ∑ a ∈ B, ∑ b ∈ B, freeBoxPairKernel β n (b - a)

/-- The normalized block second moment in the translation-invariant free limit. -/
def freeBlockAverage (β : ℝ) (B : Finset Site) : ℝ :=
  (1 / (B.card : ℝ) ^ 2) * ∑ a ∈ B, ∑ b ∈ B, freeSpinCorrelation β (b - a)

theorem continuous_freeBoxBlockAverage (n : ℕ) (B : Finset Site) :
    Continuous (fun β => freeBoxBlockAverage β n B) := by
  apply continuous_const.mul
  apply continuous_finsetSum
  intro a _
  apply continuous_finsetSum
  intro b _
  by_cases h : b - a = 0
  · simp only [freeBoxPairKernel, ite_eq_left h]
    exact continuous_const
  · simpa only [freeBoxPairKernel, ite_eq_right h] using
      continuous_boxSpinProductMoment n {0, b - a}

theorem tendsto_freeBoxPairKernel_atTop {β : ℝ} (hβ : 0 ≤ β) (x : Site) :
    Tendsto (fun n => freeBoxPairKernel β n x) atTop (𝓝 (freeSpinCorrelation β x)) := by
  by_cases hx : x = 0
  · simp only [freeBoxPairKernel, freeSpinCorrelation, ite_eq_left hx]
    exact tendsto_const_nhds
  · simpa only [freeBoxPairKernel, freeSpinCorrelation, ite_eq_right hx] using
      tendsto_boxSpinProductMoment_atTop hβ {0, x}

/-- Finite-volume estimates on a fixed block pass to the infinite-volume free state. -/
theorem tendsto_freeBoxBlockAverage_atTop {β : ℝ} (hβ : 0 ≤ β) (B : Finset Site) :
    Tendsto (fun n => freeBoxBlockAverage β n B) atTop (𝓝 (freeBlockAverage β B)) := by
  exact (tendsto_finsetSum B fun a _ => tendsto_finsetSum B fun b _ =>
    tendsto_freeBoxPairKernel_atTop hβ (b - a)).const_mul _

/-- Each fixed block average is left-continuous in inverse temperature. -/
theorem tendsto_freeBlockAverage_from_below (β : ℝ) (B : Finset Site) :
    Tendsto (fun α => freeBlockAverage α B) (𝓝[Ioo 0 β] β) (𝓝 (freeBlockAverage β B)) := by
  exact (tendsto_finsetSum B fun a _ => tendsto_finsetSum B fun b _ =>
    tendsto_freeSpinCorrelation_from_below β (b - a)).const_mul _

/-- An inverse-temperature factor in a finite-block estimate survives at the
positive limiting temperature. -/
theorem freeBlockAverage_le_of_subcritical {β H : ℝ} (hβ : 0 < β) (B : Finset Site)
    (hB : ∀ α ∈ Ioo 0 β, freeBlockAverage α B ≤ H / α) :
    freeBlockAverage β B ≤ H / β := by
  let l := 𝓝[Ioo (0 : ℝ) β] β
  have : l.NeBot := by
    change (𝓝[Ioo (0 : ℝ) β] β).NeBot
    rw [nhdsWithin_Ioo_eq_nhdsLT hβ]
    exact nhdsLT_neBot_of_exists_lt ⟨0, hβ⟩
  have hH : Tendsto (fun α : ℝ => H / α) l (𝓝 (H / β)) :=
    tendsto_const_nhds.div (show Tendsto id l (𝓝 β) from nhdsWithin_le_nhds) hβ.ne'
  apply le_of_tendsto_of_tendsto (tendsto_freeBlockAverage_from_below β B) hH
  filter_upwards [(show Ioo (0 : ℝ) β ∈ l from self_mem_nhdsWithin)] with α hα
  exact hB α hα

/-- An inverse-side-length estimate for the enlarged centered block gives a
quadratic upper bound for the unaveraged susceptibility on the smaller cube. -/
theorem boxSusceptibility_le_quadratic_of_block_average (ν : CriticalState) {C : ℝ} (hC : 0 ≤ C)
    (hblock : ∀ r : ℕ, 0 < r →
      freeBlockAverage criticalBeta (box (2 * r)) ≤ C / (4 * (r : ℝ) + 1))
    (r : ℕ) (hr : 0 < r) : boxSusceptibility ν r ≤ (200 * C) * (r : ℝ) ^ 2 := by
  let a : ℝ := 2 * (r : ℝ) + 1
  let b : ℝ := 4 * (r : ℝ) + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hcarda : ((box r).card : ℝ) = a ^ 3 := box_card_cast r
  have hcardb : ((box (2 * r)).card : ℝ) = b ^ 3 := by
    rw [box_card_cast]
    push_cast
    dsimp [b]
    ring
  have hsum := box_card_mul_sum_le_sum_pair_displacement r (spinCorrelation ν) ν.spinCorrelation_nonneg
  change ((box r).card : ℝ) * boxSusceptibility ν r ≤ _ at hsum
  have hblock' := hblock r hr
  rw [freeBlockAverage, hcardb] at hblock'
  simp only [freeSpinCorrelation_critical_eq ν, one_div, ← div_eq_inv_mul] at hblock'
  have hlarge := (div_le_iff₀ (by positivity : 0 < (b ^ 3) ^ 2)).mp hblock'
  rw [hcarda] at hsum
  have hbound : a ^ 3 * boxSusceptibility ν r ≤ C * b ^ 5 := by
    refine hsum.trans (hlarge.trans_eq ?_)
    field_simp [hb.ne']
    ring
  have hba : b ≤ 2 * a := by dsimp [a, b]; linarith
  have hbr : b ≤ 5 * (r : ℝ) := by
    have h : (1 : ℝ) ≤ r := by exact_mod_cast hr
    dsimp [b]
    linarith
  have hx : b ^ 5 ≤ 200 * a ^ 3 * (r : ℝ) ^ 2 := by
    calc
      b ^ 5 = b ^ 3 * b ^ 2 := by ring
      _ ≤ (2 * a) ^ 3 * (5 * (r : ℝ)) ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ hb.le hba 3) (pow_le_pow_left₀ hb.le hbr 2)
          (sq_nonneg _) (by positivity)
      _ = _ := by ring
  exact (mul_le_mul_iff_right₀ (pow_pos ha 3)).mp <| calc
    a ^ 3 * boxSusceptibility ν r ≤ C * b ^ 5 := hbound
    _ ≤ C * (200 * a ^ 3 * (r : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hx hC
    _ = a ^ 3 * ((200 * C) * (r : ℝ) ^ 2) := by ring

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end

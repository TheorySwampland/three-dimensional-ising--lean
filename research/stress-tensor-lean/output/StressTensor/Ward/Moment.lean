module

public import StressTensor.Ward.Sparse
import NonzeroQFT.InsertionFiniteWick
import NonzeroQFT.WickGrowth

/-! Even moments for the sparse lattice weights used when approximating
a detector by blockwise constant coefficients. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open MeasureTheory QFTModel.Ising3D
open UniqueCFT.Report.Response (arm arm_pos)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (criticalBeta_nonneg hasFreeBoxWickBound)
open StressTensor.Contact (reading reading_local Level)

variable {D : Finset Site} {n k s : ℕ} {B : ℝ} {w : Site → ℝ}

theorem Budget.dominate (hw : Budget n D w B) {v : Site → ℝ}
    (hv : ∀ x ∈ D, |v x| ≤ |w x|) : Budget n D v B :=
  (Finset.sum_le_sum (s := D) fun x hx => sq_le_sq.mpr (hv x hx)).trans hw

private theorem nonnegative_moment (ν : CriticalState) (hk : 0 < k) :
    ∃ C > 0, ∀ n : ℕ, 0 < n → ∀ D ⊆ box n, ∀ B : ℝ, 0 ≤ B → ∀ w : Site → ℝ,
      (∀ x ∈ D, 0 ≤ w x) → Budget n D w B →
        Level ν (reading D w) k (C * (B * (n:ℝ)^3 * arm ν n)) := by
  obtain ⟨A,hA,ha⟩ := sparse_variance ν
  let J := Real.sqrt ((k*2).factorial : ℝ)
  let L := max 1 J
  have hL : 1 ≤ L := le_max_left ..
  have hp := zero_lt_one.trans_le hL
  refine ⟨L * (2*A),by positivity,fun n hn D hd B hB w hw hbw => ?_⟩
  have hv := arm_pos ν n
  have h := (hasFreeBoxWickBound criticalBeta_nonneg).hasSpinWickBound ν.property
  have hm := h.finite_smeared_moment_le D w hw (k*2) (by positivity) (ha n hn D hd B w hbw)
  refine ⟨⟨D,reading_local D w⟩,by positivity,?_⟩
  simp only [← pow_mul]
  apply hm.trans
  have hj : J ≤ L^(k*2) := (le_max_right _ _).trans
    (le_self_pow₀ hL (Nat.mul_ne_zero hk.ne' (by decide : (2:ℕ) ≠ 0)))
  exact (mul_le_mul_of_nonneg_left hj (by positivity :
    0 ≤ (2 * (A * (B * (n:ℝ)^3 * arm ν n))) ^ (k*2))).trans_eq (by
      rw [← mul_pow]
      ring)

theorem sparse_moment (ν : CriticalState) (hk : 0 < k) :
    ∃ C > 0, ∀ n : ℕ, 0 < n → ∀ D ⊆ box n, ∀ B : ℝ, 0 ≤ B → ∀ w : Site → ℝ,
      Budget n D w B → Level ν (reading D w) k (C * (B * (n:ℝ)^3 * arm ν n)) := by
  obtain ⟨C,hC,h⟩ := nonnegative_moment ν hk
  refine ⟨4*C,by positivity,fun n hn D hd B hB w hw => ?_⟩
  have hp := h n hn D hd B hB (fun i => max (w i) 0)
    (fun i _ => le_max_right ..) (hw.dominate (fun i _ => by
      rw [abs_of_nonneg (le_max_right ..)]
      exact max_le (le_abs_self _) (abs_nonneg _)))
  have hn' := h n hn D hd B hB (fun i => max (-w i) 0)
    (fun i _ => le_max_right ..) (hw.dominate (fun i _ => by
      rw [abs_of_nonneg (le_max_right ..)]
      exact max_le (neg_le_abs _) (abs_nonneg _)))
  have he : reading D w = fun σ => reading D (fun i => max (w i) 0) σ -
      reading D (fun i => max (-w i) 0) σ := by
    funext σ
    simp only [reading, ← Finset.sum_sub_distrib, ← sub_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show max (w i) 0 - max (-w i) 0 = w i by
      rcases le_total (w i) 0 with a|a
      · rw [max_eq_right a, max_eq_left (neg_nonneg.mpr a), zero_sub, neg_neg]
      rw [max_eq_left a,max_eq_right (neg_nonpos.mpr a),sub_zero]]
  rw [he,mul_assoc 4 C]
  exact hp.sub hk hn'

theorem sparse_norm (ν : CriticalState) :
    ∃ C > 0, ∀ s n : ℕ, 0 < s → s ≤ n → ∀ D : Finset Site, ∀ B : ℝ, 0 ≤ B →
      ∀ w : Site → ℝ, Budget n D w B →
        ‖detector D (Affine.strength ν s) w‖ ≤ C * (B * (n:ℝ)^3 * arm ν n) := by
  obtain ⟨C,hC,hv⟩ := variance_scale ν
  refine ⟨Real.sqrt C,by positivity,fun s n hs hsn D B hB w hw => ?_⟩
  have hq := arm_pos ν n
  apply le_of_sq_le_sq _ (by positivity)
  rw [detector_sq ν D hs, ← Finset.sum_mul]
  refine (mul_le_mul hw (hv s n hs hsn)
    (UniqueCFT.Overlap.varianceScale_pos ν (by exact_mod_cast hs)).le (by positivity)).trans_eq ?_
  rw [mul_pow (Real.sqrt _),Real.sq_sqrt hC.le]
  ring

end StressTensor.Ward
end

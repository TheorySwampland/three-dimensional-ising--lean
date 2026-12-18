module

public import StressTensor.Ward.Moment
public import StressTensor.Ward.Coupling
import UniqueCFT.Observation.MaskMixture

/-! Joint moment estimates for the actual readout. Each leg only needs
a bound on the square sum of its detector weights. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open MeasureTheory ProbabilityTheory QFTModel.Ising3D
open UniqueCFT.Report.Response (arm arm_pos)
open UniqueCFT.Entropy (readPattern)
open StressTensor.Affine (Space)
open scoped RealInnerProductSpace

variable {m : ℕ} (ν : CriticalState) (D : Finset Site) (b : Site → ℝ) (v : Fin m → Site → ℝ)

def sample (x : Affine.Sample D) : ℝ :=
  polynomial (fun j => detector D b (v j)) Finset.univ (x.2.1 + Affine.signal D b x.1)

theorem sample_spin (σ : SpinConfiguration) (w : Noise D) :
    sample D b v (readPattern (Affine.stencil D) σ, w) = observed D b v σ w := by
  simp only [sample, observed, Affine.signal_read]

theorem full_law : MeasurePreserving (fun x : Affine.Sample D => x.2.1 + Affine.signal D b x.1)
    (Affine.law ν D) (Local.reportLaw (Affine.prior ν D) (Affine.signal D b)) := by
  have h := Affine.full_preserving ν D b (id : ↥D → ↥D)
  rwa [Affine.Y_full] at h

theorem sample_measurable : Measurable (sample D b v) :=
  (polynomial_wick _ _).cont.measurable.comp
    ((measurable_fst.comp measurable_snd).add ((measurable_of_finite _).comp measurable_fst))

theorem sample_l2 : MemLp (sample D b v) 2 (Affine.law ν D) := by
  have h := polynomial_wick (fun j => detector D b (v j)) Finset.univ
  exact (Local.memLp_report _ _ (Affine.prior_nonneg ν D) (Affine.prior_total ν D)
    _ h.cont.measurable (fun _ => h.l2 _)).comp_measurePreserving (full_law ν D b)

theorem sample_integrable (n : ℕ) :
    Integrable (fun x => |sample D b v x|^n) (Affine.law ν D) := by
  let q := fun j => detector D b (v j)
  let F := fun y => |polynomial q Finset.univ y|^n
  have h := polynomial_wick q Finset.univ
  have hm : Measurable F := h.cont.measurable.abs.pow_const n
  have hi (s : Space D) : Integrable (fun y => F (y+s)) (stdGaussian (Space D)) := by
    simpa only [Real.norm_eq_abs] using (h.moments s n (by simp)).integrable_norm_pow'
  have hr : Integrable F (Local.reportLaw (Affine.prior ν D) (Affine.signal D b)) := by
    rw [Local.reportLaw, (UniqueCFT.Observation.Mixture.isDensity _ _ (Affine.prior_nonneg ν D)
      (Affine.prior_total ν D)).integrable_densityMeasure_iff]
    simp only [UniqueCFT.Observation.Mixture.density, Finset.sum_mul, mul_assoc]
    exact integrable_finsetSum _ fun _ _ => (Local.integrable_shifted _ F hm (hi _)).const_mul _
  have hp := full_law ν D b
  rw [← hp.map_eq, integrable_map_measure hm.aestronglyMeasurable hp.measurable.aemeasurable] at hr
  exact hr

theorem sample_power (m k : ℕ) (hk : 0 < k) :
    ∃ C > 0, ∀ s n : ℕ, 0 < s → s ≤ n → ∀ D ⊆ box n,
      ∀ B : Fin m → ℝ, (∀ i, 0 < B i) → ∀ v : Fin m → Site → ℝ,
        (∀ i, Budget n D (v i) (B i)) →
          (∫ x, |sample D (Affine.strength ν s) v x|^(2*k) ∂Affine.law ν D) ≤
            C * (∏ i, B i * (n:ℝ)^3 * arm ν n)^(2*k) := by
  obtain ⟨C,hC,hc⟩ := sparse_moment ν (Nat.mul_pos hk (Nat.succ_pos m))
  obtain ⟨A,hA,ha⟩ := sparse_norm ν
  let L := max C A
  have hL : 0 < L := lt_max_of_lt_left hC
  refine ⟨max 1 (powerCost m (2*k) * (L^m)^(2*k)),lt_max_of_lt_left zero_lt_one,
    fun s n hs hsn D hd B hB v hv => ?_⟩
  let b := Affine.strength ν s
  let q := fun i => detector D b (v i)
  let u := fun i => L * (B i * (n:ℝ)^3 * arm ν n)
  have hn := hs.trans_le hsn
  have hq := arm_pos ν n
  have hu (i : Fin m) : 0 < u i := by unfold u; have := hB i; positivity
  have hu' (i : Fin m) : 0 < B i * (n:ℝ)^3 * arm ν n := by have := hB i; positivity
  have h₁ (i : Fin m) : ‖q i‖ ≤ u i :=
    (ha s n hs hsn D _ (hB i).le _ (hv i)).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (hu' i).le)
  have h₂ (i : Fin m) :
      (∑ ω, Affine.prior ν D ω * |⟪q i, Affine.signal D b ω⟫|^((2*k)*(m+1))) ≤
        (u i)^((2*k)*(m+1)) := by
    rw [Nat.mul_assoc]
    exact detector_signal_moment D b _ (fun x _ => (Affine.strength_pos ν s hs x).ne')
      ((hc n hn D hd _ (hB i).le _ (hv i)).mono
        (mul_le_mul_of_nonneg_right (le_max_left ..) (hu' i).le))
  have hr := readout_power (Affine.prior ν D) (Affine.signal D b) (Affine.prior_nonneg ν D)
    (Affine.prior_total ν D) _ (Nat.mul_pos (by decide : 0 < 2) hk) q u hu h₁ h₂
  have hm : Measurable (fun y => |polynomial q Finset.univ y|^(2*k)) :=
    (polynomial_wick _ _).cont.measurable.abs.pow_const _
  rw [← (full_law ν D b).map_eq,
    integral_map (full_law ν D b).measurable.aemeasurable hm.aestronglyMeasurable] at hr
  refine hr.trans ?_
  have he : (∏ i, u i) = L^m * ∏ i, B i * (n:ℝ)^3 * arm ν n := by
    unfold u
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [he, mul_pow (L^m), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..)
    (pow_nonneg (Finset.prod_nonneg fun i _ => (hu' i).le) _)

end StressTensor.Ward
end

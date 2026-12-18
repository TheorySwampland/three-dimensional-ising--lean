module

public import StressTensor.Affine.Rotated.Comparison

/-! A simultaneous limit with changing commensurate frames. There is
no fixed denominator and no convergence assumption on the orientations.
The lower cutoff bound is used only to spend the eighth shrink power. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Rotated

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Report.Response (size size_nonneg)
open Exchange (Reading)
open scoped Topology

private theorem mask_loss {R s M : ℝ} (hR : 0 < R) (hs : 0 < s) (hm : R/s ≤ M^2)
    (hp : 0 < M) : (R/s)^3 * M^(-(↑(8:ℕ):ℝ)) ≤ s/R := by
  have hv : (R/s)^4 ≤ M^8 := by
    convert pow_le_pow_left₀ (by positivity : 0 ≤ R/s) hm 4 using 1
    ring
  rw [Real.rpow_neg hp.le, Real.rpow_natCast, ← div_eq_mul_inv, show s/R = (R/s)⁻¹ from (inv_div _ _).symm,
    div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_succ]
  exact hv

private theorem movement_loss {R s κ θ : ℝ} (hs : 1 ≤ s) (hR : 0 ≤ R) (hw : R/s ≤ s^θ)
    (ht : θ ≤ κ/14) : (R/s)^7 * s^(-κ) ≤ s^(-(κ/2)) := by
  have hp := zero_lt_one.trans_le hs
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw 7)
    (by positivity : 0 ≤ s^(-κ))).trans ?_
  rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le hs
  norm_num
  linarith

/-- Simultaneous removal of the lattice and observation cutoffs. The
exterior probes may depend on the mesh, with bounded first moments. -/
theorem limit (ν : CriticalState) (A : Tensor) (ρ : RealTest)
    (hi : ∀ z ∈ tsupport (ρ : Point 2 → ℝ), ‖z‖ < 1/8) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {ι : Type*} {l : Filter ι} {R : ι → ℝ}
      {s M : ι → ℕ} {G : ι → Reading} {D : ℝ},
      Tendsto s l atTop → Tendsto (fun n => (s n:ℝ)/R n) l (𝓝 0) →
      (∀ᶠ n in l, Odd (s n) ∧ 4 ≤ M n ∧ (s n:ℝ)*M n ≤ R n/16 ∧
        R n/s n ≤ (s n:ℝ)^θ ∧ R n/s n ≤ (M n:ℝ)^2) →
      0 ≤ D → (∀ᶠ n in l, size ν (G n) ≤ D ∧ ∃ T, Outside (R n) T ∧ SpinLocal T (G n)) →
      ∀ f : ∀ n, Frame (s n), Tendsto (fun n =>
        (f n).cut ν A ρ (R n) (G n) (M n) - Affine.cut ν ρ A (G n) (R n) (s n) (M n))
          l (𝓝 0) := by
  obtain ⟨ε,η,κ,hε,hη,hκ,hcomp⟩ := cut_comparison ν A ρ hi
  obtain ⟨C,c,hC,hc,hb⟩ := hcomp 8
  refine ⟨min ε (κ/14),lt_min hε (by positivity),?_⟩
  intro ι l R s M G D hs hr hscale hD hg f
  have ht := (tendsto_rpow_neg_atTop (half_pos hκ)).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hs)
  have hz := ((((hr.rpow_const (p := η) (Or.inr hη.le)).add ht).add hr).const_mul C).mul_const D
  simp only [Function.comp_def, Real.zero_rpow hη.ne', zero_add, mul_zero, zero_mul] at hz
  refine squeeze_zero_norm' ?_ hz
  filter_upwards [hs.eventually hb,hr.eventually_le_const hc,hscale,hg] with n hb' hc' hw hg'
  obtain ⟨ho,hm,hfit,hwide,hcut⟩ := hw
  obtain ⟨hG,T,hT,hg⟩ := hg'
  have h₁ : (1:ℝ) ≤ s n := by exact_mod_cast ho.pos
  have h₂ : (4:ℝ) ≤ M n := by exact_mod_cast hm
  have hp := zero_lt_one.trans_le h₁
  have hR : 64*(s n:ℝ) ≤ R n := by nlinarith
  have hR' : 0 < R n := by linarith
  have hu := hwide.trans (Real.rpow_le_rpow_of_exponent_le h₁ (min_le_left _ _))
  rw [Real.norm_eq_abs]
  refine (hb' _ ho hR hu hc' _ hm hfit (f n) T hT _ hg).trans ?_
  have he := movement_loss h₁ hR'.le hwide (min_le_right _ _)
  have hm' := mask_loss hR' hp hcut (by linarith)
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl he) hm') hC) hG (size_nonneg _ _) (by positivity)

end StressTensor.Affine.Rotated
end

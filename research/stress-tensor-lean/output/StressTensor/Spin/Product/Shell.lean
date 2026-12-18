module

public import UniqueCFT.Lattice.Report.Response.PredictionBound
public import QFTModel.Ising3D.QuantumFieldTheory.Definition
import UniqueCFT.Lattice.Signed.Centered
import UniqueCFT.Lattice.Signed.Prediction
import NonzeroQFT.FreeSpin

/-! A separate lattice shell for each magnetic point. Exact conditional
replacement preserves the product expectation. A pointwise bound pays
one magnetic arm per shell without any independence assumption. -/

@[expose] public section
noncomputable section
namespace StressTensor.Spin

open MeasureTheory QFTModel.Ising3D UniqueCFT UniqueCFT.Mixing
open UniqueCFT.Report.Response (arm arm_pos spin_local spin_abs size)
open UniqueCFT.Transfer (shell mem_shell separates_shell)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius latticeRadius_eq_zero)
open IsingI.Harnack (radius_triangle radius_symm)

variable {ι : Type*} {R : ℕ} {A : Finset Site} {F : SpinConfiguration → ℝ}

/-- Conditional expectation of the central spin from the radius-R shell. -/
def predicted (ν : CriticalState) (R : ℕ) (x : Site) : SpinConfiguration → ℝ :=
  recordPrediction ν.val {x} (shell x R) (fun σ => spinValue σ x)

theorem predicted_local (ν : CriticalState) (R : ℕ) (x : Site) :
    SpinLocal (shell x R) (predicted ν R x) :=
  recordPrediction_local _ _ _ _

theorem predict_one (ν : CriticalState) (hR : 0 < R) (x : Site)
    (hf : SpinLocal A F) (hA : ∀ y ∈ A, R ≤ latticeRadius (y - x)) :
    (∫ σ, predicted ν R x σ * F σ ∂ν.val.toMeasure) =
      ∫ σ, spinValue σ x * F σ ∂ν.val.toMeasure :=
  recordPrediction_separated ν (separates_shell ν
    (fun y hy => by rw [Finset.mem_singleton.mp hy, sub_self, latticeRadius_eq_zero.mpr rfl]
                    exact hR) hA) (spin_local x) hf

/-- One bound for all centers and every sufficiently large shell. -/
theorem predicted_bound (ν : CriticalState) :
    ∃ (b : ℕ) (K : ℝ), 0 < b ∧ 0 < K ∧ ∀ R : ℕ, b ≤ R →
      ∀ (x : Site) (σ : SpinConfiguration), |predicted ν R x σ| ≤ K * arm ν R := by
  obtain ⟨b, C, hb, hC, hp⟩ := exists_prediction_centered ν
  obtain ⟨D, hD, hd⟩ := Wiring.exists_ratio_le_axial ν
  have h₁ := arm_pos ν 1
  refine ⟨b, C * D / arm ν 1, by omega, by positivity, ?_⟩
  intro R hR x σ
  have h := (hp x 1 R one_pos (by simpa using hR) {x} (shell x R)
    (fun i hi => by rw [Finset.mem_singleton.mp hi, sub_self, latticeRadius_eq_zero.mpr rfl]
                    decide)
    (fun i hi => (mem_shell.mp hi).ge)).1 _ (spin_local x) σ
  have hzero := ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState.integral_spinValue ν x
  simp only [hzero, sub_zero, spin_abs, integral_const, probReal_univ, one_smul, mul_one] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (hd 1 R one_pos (by omega)) hC.le).trans_eq ?_)
  unfold arm
  ring

theorem product_local (s : Finset ι) (p : ι → Site) :
    SpinLocal (s.image p) (fun σ => ∏ i ∈ s, spinValue σ (p i)) := by
  intro σ τ h
  exact Finset.prod_congr rfl fun i hi =>
    spin_local (p i) σ τ fun v hv => h v (Finset.mem_singleton.mp hv ▸ Finset.mem_image_of_mem p hi)

theorem predicted_product_local (ν : CriticalState) (R : ℕ) (s : Finset ι) (p : ι → Site) :
    SpinLocal (s.biUnion fun i => shell (p i) R)
      (fun σ => ∏ i ∈ s, predicted ν R (p i) σ) := by
  intro σ τ h
  exact Finset.prod_congr rfl fun i hi =>
    predicted_local ν R (p i) σ τ fun v hv => h v (Finset.mem_biUnion.mpr ⟨i, hi, hv⟩)

theorem shell_outside {x y z : Site} (h : 2 * R ≤ latticeRadius (x - y)) (hz : z ∈ shell x R) :
    R ≤ latticeRadius (z - y) := by
  have ht := radius_triangle x z y
  rw [radius_symm x z, mem_shell.mp hz] at ht
  omega

/-- All insertions in s can be replaced by the predictions on their own
shells even against an additional local observable F. -/
theorem predict_product (ν : CriticalState) (hR : 0 < R)
    (s : Finset ι) (p : ι → Site) (hf : SpinLocal A F)
    (hA : ∀ i ∈ s, ∀ z ∈ A, R ≤ latticeRadius (z - p i))
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 * R ≤ latticeRadius (p i - p j)) :
    (∫ σ, F σ * (∏ i ∈ s, spinValue σ (p i)) ∂ν.val.toMeasure) =
      ∫ σ, F σ * (∏ i ∈ s, predicted ν R (p i) σ) ∂ν.val.toMeasure := by
  classical
  induction s using Finset.induction_on generalizing A F with
  | empty => simp
  | @insert i s hi ih =>
    have hsep (j : ι) (hj : j ∈ s) : 2 * R ≤ latticeRadius (p i - p j) :=
      hp i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        (by rintro rfl; exact hi hj)
    have hs : ∀ z ∈ A ∪ s.image p, R ≤ latticeRadius (z - p i) := by
      intro z hz
      rcases Finset.mem_union.mp hz with ha | hs
      · exact hA i (Finset.mem_insert_self _ _) z ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
      rw [radius_symm]
      have := hsep j hj
      omega
    have he := predict_one ν hR (p i) (hf.product (product_local s p)) hs
    have hg := ih (hf.product (predicted_local ν R (p i)))
      (fun j hj z hz => (Finset.mem_union.mp hz).elim
        (hA j (Finset.mem_insert_of_mem hj) z) (shell_outside (hsep j hj)))
      (fun j hj k hk => hp j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
    simp only [Finset.prod_insert hi]
    simp only [mul_assoc] at hg
    simp only [mul_left_comm (spinValue _ (p i)), mul_left_comm (predicted ν R (p i) _)] at he
    exact he.symm.trans hg

/-- The conditional product is uniformly bounded, even at shell records
of very low probability. -/
theorem predicted_product_bound (ν : CriticalState) (R : ℕ) {K : ℝ}
    (hk : ∀ (x : Site) (σ : SpinConfiguration), |predicted ν R x σ| ≤ K * arm ν R)
    (s : Finset ι) (p : ι → Site) :
    size ν (fun σ => ∏ i ∈ s, predicted ν R (p i) σ) ≤ (K * arm ν R) ^ s.card := by
  unfold size
  have hi := (predicted_product_local ν R s p).abs.integrable ν.val
  apply (integral_mono hi (integrable_const ((K * arm ν R) ^ s.card)) ?_).trans
  · simp
  intro σ
  dsimp only
  rw [Finset.abs_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hk (p i) σ

end StressTensor.Spin
end

module

public import StressTensor.Affine.Translation.Box
public import StressTensor.Affine.Translation.Detector
public import StressTensor.Affine.Translation.Joint
public import StressTensor.Ward.Error
public import StressTensor.Ward.Resolution

/-! The low projection is made only on the magnetic weights. Its
error is measured against the true score in the original joint law. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open MeasureTheory QFTModel.Ising3D
open UniqueCFT.Observation
open UniqueCFT.Report.Response (arm arm_pos)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

def windowCost (s M R κ C P Q : ℝ) :=
  R * (C*s^(-κ)) + C*M^3 * (R⁻¹*P) + C*M^3 * (Q*s^(-exponent/2))

theorem window_bound (ν : CriticalState) (m : ℕ) :
    ∃ P Q : ℝ, 0 < P ∧ 0 < Q ∧
      ∀ s n : ℕ, 0 < s → s ≤ n → ∀ (κ C : ℝ) (S : Finset ↥(box n)) (e : Fin 3),
        BoxControl ν s n κ C S e →
        ∀ (B R : ℝ) (v : Fin m → Site → ℝ), 0 < B → 0 < R →
        (∀ i, ∀ x ∈ box n, |v i x| ≤ B) →
        (∀ i, ∀ x ∈ box n, ∀ y ∈ box n, |v i x - v i y| ≤ B * (latticeRadius (x-y):ℝ) / s) →
        |∫ x, sampleScore ν (strength ν s) S (translation s e) x *
          Ward.sample (box n) (strength ν s) v x ∂law ν (box n)| ≤
        windowCost s ((n:ℝ)/s) R κ C P Q * (6*B*(n:ℝ)^3*arm ν n)^m := by
  obtain ⟨P,hP,hp⟩ := Ward.sample_power ν m 2 (by decide)
  obtain ⟨Q,hQ,hq⟩ := Ward.sample_error ν m
  refine ⟨Real.sqrt P,Real.sqrt Q * 100,by positivity,by positivity,?_⟩
  intro s n hs hn κ C S e hc B R v hB hR hv hl
  obtain ⟨h₂, ι, de, π, bad, hres, hπ⟩ := hc
  choose w hw using fun i => Ward.resolution_budget hs hn hres hB (v i) (hv i) (hl i)
  let b := strength ν s
  let T := (6*B*(n:ℝ)^3*arm ν n)^m
  have ha := arm_pos ν n
  have hn' := hs.trans_le hn
  have ht : 0 < T := by unfold T; positivity
  have hB' : 0 < 6*B := by positivity
  have hε : 0 < 100*(s:ℝ)^(-exponent/2) := by positivity
  have h₄ : IntegralBound (law ν (box n))
      (fun x => |Ward.sample (box n) b w x|^4) ((Real.sqrt P*T^2)^2) := by
    refine ⟨Ward.sample_integrable ν _ _ _ _, ?_⟩
    have h := hp s n hs hn (box n) (Finset.Subset.refl _) (fun _ => 6*B)
      (fun _ => hB') w (fun i => (hw i).2.1)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    rw [mul_pow, Real.sq_sqrt hP.le, ← pow_mul]
    exact h
  have he : L2Bound (law ν (box n)) (Ward.sample (box n) b v - Ward.sample (box n) b w)
      (Real.sqrt Q * 100 * (s:ℝ)^(-exponent/2) * T) := by
    refine L2Bound.of_integral_le ((Ward.sample_l2 ν _ b v).sub (Ward.sample_l2 ν _ b w))
      (by positivity) ?_
    have h := hq s n hs hn (box n) (Finset.Subset.refl _) (6*B) _ hB' hε v w
      (fun i => (hw i).1) (fun i => (hw i).2.1) (fun i => (hw i).2.2.1)
    refine h.trans_eq ?_
    unfold T
    rw [mul_comm 2 m, pow_mul, mul_pow (Real.sqrt Q * 100 * _), mul_pow (Real.sqrt Q * 100),
      mul_pow (Real.sqrt Q), Real.sq_sqrt hQ.le]
    ring
  exact joint_test hπ h₂ ht (Real.sqrt_nonneg _) hR
    (sample_reads_low ν s (fun i => (hw i).2.2.2)) (Ward.sample_measurable _ _ _)
    (Ward.sample_l2 ν _ _ _) h₄ he

end StressTensor.Affine.Translation
end

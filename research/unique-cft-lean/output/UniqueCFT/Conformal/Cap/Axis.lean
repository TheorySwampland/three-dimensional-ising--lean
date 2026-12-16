module

public import UniqueCFT.Conformal.Cap.Shift
public import UniqueCFT.Conformal.Cap.Vertical
public import UniqueCFT.Conformal.Diamond.ConeReading

/-! The two vertical readings of a heated local probe agree with the
Stone generators of the original time-axis intervals. The upper-end
comparison uses the actual wedge reflection, not a reflected probe
assumption. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Cap

open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open GNS.Spectrum Diamond Diamond.Future Entropy.Sector Set
open Geometry.Cone (vertical)

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hR : IsWightmanReconstruction μ R)
    {L ρ τ a : ℝ} (hL : 0 ≤ L) (hr : 2*ρ ≤ L) (hτ : τ ∈ Ioc (0:ℝ) 1)
    {A : GNS.space R →L[ℂ] GNS.space R} (hA : A ∈ completed hμ hR (-ρ) (2*ρ))

include hr hτ hA

theorem shifted_interval (T S : ℝ) (ha : L < a) :
    let ξ := (timeHeat R).T τ (A (GNS.vacuum R))
    let x := shiftVector R T ξ
    Regular (GNS.vacuum R) x (completed hμ hR (S-T) a) ∧
      value (GNS.vacuum R) x (completed hμ hR (S-T) a) =
        lineReading (completedLine hμ hR hL) ξ S a := by
  let ξ := (timeHeat R).T τ (A (GNS.vacuum R))
  have hd := completed_standardAt hμ hR S (hL.trans_lt ha)
  obtain ⟨hf,hv⟩ := probe_integral hμ hR hL hr hτ hA S ha
  have hg : Regular (GNS.vacuum R) ξ (completed hμ hR S a) := ⟨hd,hf⟩
  have hs := hg.unitary (GNS.translationUnitary R ((-T) • time)) (GNS.translationUnitary_vacuum _ _)
  have he := hg.unitary_value (GNS.translationUnitary R ((-T) • time))
    (GNS.translationUnitary_vacuum _ _)
  rw [value_eq hd] at he
  rw [completed_time,← sub_eq_add_neg,neg_smul,GNS.translationUnitary_neg] at hs he
  exact ⟨hs,he.trans hv.symm⟩

theorem shift_axis (T : ℝ) (ha : L < a) :
    let ξ := (timeHeat R).T τ (A (GNS.vacuum R))
    let x := shiftVector R T ξ
    Admits (completedGround hμ hR) x (vertical a) ∧
      reading (completedGround hμ hR) x (vertical a) =
        lineReading (completedLine hμ hR hL) ξ T a := by
  have h := shifted_interval hμ hR hL hr hτ hA T T ha
  rw [sub_self] at h
  unfold Admits reading
  rw [vertical_region (hL.trans_lt ha)]
  exact h

theorem past_axis (T : ℝ) (ha : L < a) :
    let ξ := (timeHeat R).T τ (A (GNS.vacuum R))
    let y := pastVector R T ξ
    Admits (completedGround hμ hR) y (vertical a) ∧
      reading (completedGround hμ hR) y (vertical a) =
        lineReading (completedLine hμ hR hL) ξ (T-a) a := by
  have h := shifted_interval hμ hR hL hr hτ hA T (T-a) ha
  rw [sub_right_comm,sub_self,zero_sub] at h
  have hj : (wedgeConjugation R).act (GNS.vacuum R) = GNS.vacuum R := reflectionMap_vacuum R
  have hs := h.1.antiunitary (wedgeConjugation R) hj
  have he := h.1.antiunitary_value (wedgeConjugation R) hj
  rw [mirror_completed,neg_neg,sub_self] at hs he
  unfold Admits reading
  rw [vertical_region (hL.trans_lt ha)]
  exact ⟨hs,he.trans h.2⟩

end UniqueCFT.Cap
end

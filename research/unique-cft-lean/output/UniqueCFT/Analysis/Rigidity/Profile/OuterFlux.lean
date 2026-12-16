module

public import UniqueCFT.Analysis.Rigidity.Profile.TailIntegral
public import UniqueCFT.Analysis.Rigidity.Profile.Normal
public import UniqueCFT.Analysis.Rigidity.Profile.Outer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A quadratic infinitesimal motion gives no boundary term at
infinity if the inserted kernel decays faster than the fourth
inverse power. The estimate also controls moving exterior holes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open MeasureTheory

variable {χ ζ : Vector → ℝ} {r s c : ℝ}

theorem Cutoff.outer_flux (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : Cutoff ζ s) (hc : 0 < c) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ (K B S : ℝ) (F : Vector → V) (W : Vector → Vector),
      0 ≤ K → 0 ≤ B → 0 < S → Continuous F → Continuous W →
      (∀ z, S < ‖z‖ → ‖F z‖ ≤ K / ‖z‖^(4+c)) →
      (∀ z, S < ‖z‖ → ‖W z‖ ≤ B*‖z‖^2) →
      let g := fun z => fderiv ℝ ζ (S⁻¹ • z) (S⁻¹ • W z) • F z
      Integrable g ∧ ‖∫ z, g z‖ ≤ J * B * K / S^c := by
  obtain ⟨J,hJ,hj⟩ := tail_integral V hc
  obtain ⟨M,hM,hm⟩ := h.normal_bound
  refine ⟨J*M,by positivity,?_⟩
  intro K B S F W hK hB hS hF hW ht hu g
  have hg : Continuous g := by
    have hf := h.smooth.continuous_fderiv (by simp)
    exact ((hf.comp (show Continuous (fun z : Vector => S⁻¹ • z) by fun_prop)).clm_apply
      (show Continuous (fun z : Vector => S⁻¹ • W z) by fun_prop)).smul hF
  have hz (z : Vector) (hz : ‖z‖ ≤ S) : g z = 0 := by
    unfold g
    rw [h.normal_inside_scaled hS hz,zero_apply,zero_smul]
  have hv (z : Vector) (hz : S < ‖z‖) : ‖g z‖ ≤ (M*B*K) / ‖z‖^(3+c) := by
    have hp := hS.trans hz
    unfold g
    rw [norm_smul]
    refine (mul_le_mul (hm S B z _ hS hB (hu z hz)) (ht z hz)
      (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [show (4:ℝ)+c = (3+c)+1 by ring,Real.rpow_add_one hp.ne']
    field_simp
  simpa only [mul_assoc] using hj (M*B*K) S g (by positivity) hS hg hz hv

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {b : ℕ}
    {C : V ≃L[ℝ] V} {f : Grid (Option ι × Fin 3) → V}

theorem Scheme.outer_flux (h : Scheme b (separation (Option ι)) C f)
    (hχ : Cutoff χ r) (hζ : Cutoff ζ s) (hc : 0 < c) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ (x : Config ι) (ε S K B : ℝ) (W : Vector → Vector),
      0 < ε → 0 < S → 0 ≤ K → 0 ≤ B →
      ‖x‖ + r*ε ≤ S → (r+1)*ε ≤ (separation ι).val x → Continuous W →
      (∀ z, S < ‖z‖ → ‖kernel b C f (extend x z)‖ ≤ K / ‖z‖^(4+c)) →
      (∀ z, S < ‖z‖ → ‖W z‖ ≤ B*‖z‖^2) →
      let g := fun z => fderiv ℝ ζ (S⁻¹ • z) (S⁻¹ • W z) •
        exterior χ x ε z • kernel b C f (extend x z)
      Integrable g ∧ ‖∫ z, g z‖ ≤ J * B * K / S^c := by
  obtain ⟨J,hJ,hj⟩ := hζ.outer_flux V hc
  refine ⟨J,hJ,fun x ε S K B W he hs hk hb hv hx hw ht hu =>
    hj K B S _ W hk hb hs (h.exterior_continuous hχ he hx) hw ?_ hu⟩
  intro z hz
  rw [hχ.exterior_one he (hv.trans_lt hz),one_smul]
  exact ht z hz

end UniqueCFT.Rigidity.Profile
end

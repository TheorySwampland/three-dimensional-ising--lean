module

public import UniqueCFT.Conformal.Sector.Reading
import Mathlib.Tactic.Positivity

/-! A common unitary change of the algebra and probe preserves the
finite logarithmic domain and every modular reading. The comparison
uses the weighted graph maximum at each positive resolvent parameter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sector

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Modular.Logarithm
open Geometry.Wedge MeasureTheory Set
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω ξ : H} {M N : VonNeumannAlgebra H} {U : Motion H}

private theorem gap_le_image (h : StandardAt M Ω) (k : StandardAt N Ω)
    (hu : U Ω = Ω) (he : conjugate U M = N) (x : H) {t : ℝ} (ht : 0 < t) :
    gap (standard h.1 h.2) x t ≤ gap (standard k.1 k.2) (U x) t := by
  have hh (v : H) : v ∈ localSpace M Ω ↔ U v ∈ localSpace N Ω := by
    simpa only [he,hu] using localSpace_covariant U M Ω v
  obtain ⟨a,b,hg,ha⟩ := graph_score (standard h.1 h.2) x ht
  obtain ⟨c,d,_,hb⟩ := graph_score (standard k.1 k.2) (U x) ht
  have hi : Graph (standard k.1 k.2) (U a) (U b) := by
    obtain ⟨z,hz,hz'⟩ := mem_mulI_iff.mp hg.2
    rw [UniqueCFT.Modular.Graph,← map_add,← map_sub]
    exact ⟨(hh _).mp hg.1,mem_mulI_iff.mpr
      ⟨U z,(hh _).mp hz,by rw [hz',map_smul]⟩⟩
  have he' := ha _ _ hg
  simp only [sub_self,norm_zero,zero_pow two_ne_zero,mul_zero,add_zero,sub_zero] at he'
  have hq := hb _ _ hi
  rw [U.inner_map_map,U.norm_map,U.norm_map,he'] at hq
  rw [gap,gap,U.norm_map,hq]
  exact sub_le_sub (sub_le_self _ (by positivity)) le_rfl

theorem unitary_gap (h : StandardAt M Ω) (k : StandardAt N Ω)
    (hu : U Ω = Ω) (he : conjugate U M = N) (x : H) :
    EqOn (gap (standard k.1 k.2) (U x)) (gap (standard h.1 h.2) x) (Ioi 0) := by
  intro t ht
  have hv : U⁻¹ Ω = Ω := U.injective ((U.apply_symm_apply _).trans hu.symm)
  have hi : conjugate U⁻¹ N = M := by rw [← he,conjugate_inv]
  refine le_antisymm ?_ (gap_le_image h k hu he x ht)
  have h' := gap_le_image k h hv hi (U x) ht
  rwa [show U⁻¹ (U x) = x from U.symm_apply_apply x] at h'

theorem Regular.unitary (h : Regular Ω ξ M) (U : Motion H) (hu : U Ω = Ω) :
    Regular Ω (U ξ) (conjugate U M) := by
  have k := (standard_conjugate M hu).mpr h.standardAt
  exact ⟨k,h.finite.congr_fun (unitary_gap h.standardAt k hu rfl ξ).symm measurableSet_Ioi⟩

theorem Regular.unitary_value (h : Regular Ω ξ M) (U : Motion H) (hu : U Ω = Ω) :
    value Ω (U ξ) (conjugate U M) = value Ω ξ M := by
  have k := (standard_conjugate M hu).mpr h.standardAt
  rw [value_eq k,value_eq h.standardAt]
  exact congrArg (· / _) (setIntegral_congr_fun measurableSet_Ioi
    (unitary_gap h.standardAt k hu rfl ξ))

theorem Regular.pull (h : Regular Ω (U ξ) (conjugate U M)) (hu : U Ω = Ω) :
    Regular Ω ξ M := by
  have hv : U⁻¹ Ω = Ω := U.injective ((U.apply_symm_apply _).trans hu.symm)
  have he := h.unitary U⁻¹ hv
  rwa [show U⁻¹ (U ξ) = ξ from U.symm_apply_apply ξ,conjugate_inv] at he

end UniqueCFT.Entropy.Sector
end

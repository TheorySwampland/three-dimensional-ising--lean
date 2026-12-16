module

public import UniqueCFT.Conformal.Sector.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Comparing the resolvent forms of two unitarily conjugate algebras
at a common vector. The bound depends on the displacement of that
vector and the spectral parameter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sector

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Modular.Logarithm
open Geometry.Wedge Geometry.Sector Filter MeasureTheory Set
open scoped InnerProductSpace Topology Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω ξ : H} {M N P Q : VonNeumannAlgebra H} {G : Ground H} {F F' : Profile}

variable {U : Motion H} {x y : H} {t : ℝ}

private theorem graph_image (h : StandardAt M Ω) (k : StandardAt N Ω)
    (hu : U Ω = Ω) (he : conjugate U M = N) (hg : Graph (standard h.1 h.2) x y) :
    Graph (standard k.1 k.2) (U x) (U y) := by
  have hh (v : H) : v ∈ localSpace M Ω ↔ U v ∈ localSpace N Ω := by
    simpa only [he,hu] using localSpace_covariant U M Ω v
  obtain ⟨z,hz,hz'⟩ := mem_mulI_iff.mp hg.2
  rw [UniqueCFT.Modular.Graph,← map_add,← map_sub]
  exact ⟨(hh _).mp hg.1,mem_mulI_iff.mpr
    ⟨U z,(hh _).mp hz,by rw [hz',map_smul]⟩⟩

theorem gap_shift_le (h : StandardAt M Ω) (k : StandardAt N Ω)
    (hu : U Ω = Ω) (he : conjugate U M = N) (ξ : H) (ht : 0 < t) :
    gap (standard h.1 h.2) ξ t - gap (standard k.1 k.2) ξ t ≤
      2 * ‖U ξ - ξ‖ * (2 * ‖ξ‖ / t) := by
  let S := standard h.1 h.2
  let T := standard k.1 k.2
  obtain ⟨a,b,hg,hm⟩ := graph_score S ξ ht
  obtain ⟨u,v,_,hn⟩ := graph_score T ξ ht
  have ha := hm a b hg
  simp only [sub_self,norm_zero,zero_pow two_ne_zero,mul_zero,add_zero,sub_zero] at ha
  have h₀ := hm 0 0 (by simp [UniqueCFT.Modular.Graph])
  simp only [inner_zero_right,Complex.zero_re,norm_zero,zero_pow two_ne_zero,
    mul_zero,add_zero,sub_zero,zero_sub,norm_neg] at h₀
  have hb : ‖a‖ ≤ 2 * ‖ξ‖ / t := by
    rcases (norm_nonneg a).eq_or_lt with hx|hx
    · rw [← hx]
      positivity
    have hv := (Complex.re_le_norm ⟪ξ,a⟫_ℂ).trans (norm_inner_le_norm _ _)
    apply (le_div_iff₀ ht).mpr
    apply le_of_mul_le_mul_left _ hx
    linarith only [h₀,ha,hv,sq_nonneg ‖b‖,mul_nonneg ht.le (sq_nonneg ‖a‖)]
  have hp := hn _ _ (graph_image h k hu he hg)
  rw [U.norm_map,U.norm_map] at hp
  have hd := (Complex.re_le_norm ⟪U ξ-ξ,U a⟫_ℂ).trans (norm_inner_le_norm _ _)
  rw [inner_sub_left,U.inner_map_map,Complex.sub_re,U.norm_map] at hd
  have hv := hd.trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  change (resValue S ξ t - _) - (resValue T ξ t - _) ≤ _
  linarith only [ha,hp,hv,mul_nonneg ht.le (sq_nonneg ‖U a-u‖),sq_nonneg ‖U b-v‖]

theorem abs_gap_shift (h : StandardAt M Ω) (k : StandardAt N Ω)
    (hu : U Ω = Ω) (he : conjugate U M = N) (ξ : H) (ht : 0 < t) :
    |gap (standard h.1 h.2) ξ t - gap (standard k.1 k.2) ξ t| ≤
      2 * ‖U ξ - ξ‖ * (2 * ‖ξ‖ / t) := by
  have hv : U⁻¹ Ω = Ω := U.injective ((U.apply_symm_apply _).trans hu.symm)
  have hi : conjugate U⁻¹ N = M := by rw [← he,conjugate_inv]
  have hh := gap_shift_le k h hv hi ξ ht
  have hd : ‖U⁻¹ ξ - ξ‖ = ‖U ξ - ξ‖ := by
    rw [← U.norm_map (U⁻¹ ξ - ξ),map_sub]
    exact (congrArg (fun x => ‖x-U ξ‖) (U.apply_symm_apply ξ)).trans (norm_sub_rev _ _)
  rw [hd] at hh
  exact abs_sub_le_iff.mpr ⟨gap_shift_le h k hu he ξ ht,hh⟩

end UniqueCFT.Entropy.Sector
end

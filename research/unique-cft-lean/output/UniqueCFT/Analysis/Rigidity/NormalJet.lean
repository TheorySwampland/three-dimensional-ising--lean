module

public import UniqueCFT.Analysis.Rigidity.DiagonalTaylor
public import UniqueCFT.Analysis.Rigidity.NormalSegments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite derivative test for uniform transverse vanishing order.
The leading normal form need only be nonzero at each nonzero normal
direction. Compactness of the unit sphere supplies the uniform bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {P : E →L[ℝ] E} {n : ℕ}

theorem diagonal_scale (f : E → E) (n : ℕ) (x u : E) (s : ℝ) :
    diagonal f n x (s • u) = s^n • diagonal f n x u := by
  simpa only [diagonal,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (iteratedFDeriv ℝ n f x).map_smul_univ (fun _ => s) (fun _ => u)

theorem diagonal_continuous (f : E → E) (n : ℕ) (x : E) :
    Continuous (diagonal f n x) :=
  (iteratedFDeriv ℝ n f x).cont.comp (continuous_pi fun _ => continuous_id)

variable [ProperSpace E]

theorem normal_lower (hn : 0 < n)
    (ha : ∀ u, P u = u → u ≠ 0 → diagonal f n 0 u ≠ 0) :
    ∃ c > (0:ℝ), ∀ u, P u = u → c*‖u‖^n ≤ ‖diagonal f n 0 u‖ := by
  have hc := (isCompact_sphere (0:E) 1).inter_right (isClosed_eq P.continuous continuous_id)
  have hp : ∀ u ∈ sphere (0:E) 1 ∩ {u | P u = id u}, 0 < ‖diagonal f n 0 u‖ := by
    rintro u ⟨hu,hp⟩
    exact norm_pos_iff.mpr (ha u hp (by
      intro he
      rw [he,mem_sphere,dist_self] at hu
      exact zero_ne_one hu))
  obtain ⟨c,hc,hb⟩ := hc.exists_forall_le' (diagonal_continuous f n 0).norm.continuousOn hp
  refine ⟨c,hc,fun u hu => ?_⟩
  by_cases h₀ : u = 0
  · rw [h₀,norm_zero,zero_pow hn.ne',mul_zero]
    exact norm_nonneg _
  let w := ‖u‖⁻¹ • u
  have ht : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr h₀
  have hw : w ∈ sphere (0:E) 1 ∩ {u | P u = id u} := by
    refine ⟨?_,?_⟩
    · rw [mem_sphere,dist_zero_right,show w = ‖u‖⁻¹ • u from rfl,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (by positivity),inv_mul_cancel₀ ht]
    · change P (‖u‖⁻¹ • u) = ‖u‖⁻¹ • u
      rw [map_smul,hu]
  have he : ‖u‖ • w = u := smul_inv_smul₀ ht _
  refine (mul_le_mul_of_nonneg_right (hb _ hw) (by positivity : 0 ≤ ‖u‖^n)).trans_eq ?_
  have hs := diagonal_scale f n 0 w ‖u‖
  rw [he] at hs
  rw [hs,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_comm]

theorem order_of_normal_jet (hf : AnalyticAt ℝ f 0) (hn : 0 < n)
    (hp : ∀ x, P (P x) = P x)
    (hz : ∀ᶠ x in 𝓝 (0:E), ∀ k < n, diagonal f k (x-P x) (P x) = 0)
    (ha : ∀ u, P u = u → u ≠ 0 → diagonal f n 0 u ≠ 0) :
    Nonempty (TransverseOrder f) := by
  obtain ⟨c,hc,hl⟩ := normal_lower hn ha
  let a := 1/(n.factorial:ℝ)
  have hpos : 0 < a := by unfold a; positivity
  let ε := a*c/2
  have hε : 0 < ε := by unfold ε; positivity
  let B := ε+a*‖iteratedFDeriv ℝ n f 0‖
  refine ⟨⟨P,hp,n,hn,max 1 (max ε⁻¹ B),le_max_left _ _,?_⟩⟩
  filter_upwards [diagonal_approximation n hf hz hε] with x hx
  let b := diagonal f n 0 (P x)
  change ‖f x-a • b‖ ≤ ε*‖P x‖^n at hx
  have h₁ : ‖a • b‖ = a*‖b‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hpos]
  constructor
  · have ht : ε*‖P x‖^n ≤ ‖f x‖ := by
      have he := norm_sub_norm_le (a • b) (f x)
      rw [norm_sub_rev,h₁] at he
      have hu : a*(c*‖P x‖^n) ≤ a*‖b‖ := mul_le_mul_of_nonneg_left (hl _ (hp x)) hpos.le
      unfold ε at hx ⊢
      linarith only [hx,he,hu]
    exact ((le_inv_mul_iff₀ hε).mpr ht).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))
  · have ht : ‖f x‖ ≤ B*‖P x‖^n := by
      have he := norm_sub_norm_le (f x) (a • b)
      rw [h₁] at he
      have hu : a*‖b‖ ≤ a*(‖iteratedFDeriv ℝ n f 0‖*‖P x‖^n) :=
        mul_le_mul_of_nonneg_left (diagonal_bound _ _ _ _) hpos.le
      unfold B
      linarith only [hx,he,hu]
    exact ht.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
      (le_max_right _ _)) (by positivity))

end UniqueCFT.Rigidity
end

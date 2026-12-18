module

public import StressTensor.Shear.Projection
import Mathlib.Tactic.Linarith

/-! Spectral reduction in the double-mirror sector. The number of levels
and the strictly positive gain come from compactness of the *actual*
radial evolution. The only low-energy question left is the exclusion
of a primary with this symmetry below dimension three. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear

open UniqueCFT.Radial UniqueCFT.CompactBound
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (exp exp_pos log)
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d t : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hcf : IsConformalField μ Δ)
    {x : Space μ}

/-- Absence of levels strictly below the dimension of the stress. -/
def Exclusion : Prop :=
  ∀ d : ℝ, d < 3 → ∀ x : Space μ, Sector hμ x → Mode hs d x → x = 0

/-- A single bound on primaries suffices, with no assumption on descendants. -/
theorem exclusion_of_primary
    (h : ∀ d : ℝ, ∀ x : Space μ, Primary hμ hs d x → x ≠ 0 → Sector hμ x → d ≤ 3 → 3 ≤ d) :
    Exclusion hμ hs := by
  intro d hd x hx hm
  by_contra hn
  exact hd.not_ge (h d x (hx.primary hm hd.le) hn hx hd.le)

variable {hμ}

theorem component_zero (h : Exclusion hμ hcf.1) (hx : Sector hμ x) (hd : d < 3) :
    component hcf.1 d x = 0 :=
  h d hd _ (hx.at_level hcf d) (component_mode hμ hcf d x)

theorem principal_primary (hx : Sector hμ x) :
    Primary hμ hcf.1 3 (component hcf.1 3 x) :=
  (hx.at_level hcf 3).primary (component_mode hμ hcf 3 x) le_rfl

/-- A single decay exponent works for every vector and every real time.
The leading vector is the orthogonal projection at the exact level three. -/
theorem strict_remainder (h : Exclusion hμ hcf.1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : Space μ, Sector hμ x →
      ‖S hcf.1 t x - exp (-t*3) • component hcf.1 3 x‖ ≤ exp (-t*(3+δ)) * ‖x‖ := by
  let T := S hcf.1 1
  have ht : T.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (S_selfAdjoint hμ hcf 1)
  let hf := finite_levels hμ hcf 3
  obtain ⟨δ,hδ,hg⟩ := gap (finite_levels hμ hcf) 3
  refine ⟨δ,hδ,fun t hp y hy => ?_⟩
  have hr := remainder (S_compact hμ hcf.1 one_pos) ht
    (fun _ _ hn h' => eigen_bounds hμ hcf hn h') hp
    (A := S hcf.1 t) (fun _ _ hm => mode_of_one hμ hcf hm t hp)
    (fun d => hf.mem_toFinset (a := d)) hg y
  rw [Finset.sum_eq_single (3 : ℝ)] at hr
  · exact hr
  · intro d hd hne
    have hd' := (hf.mem_toFinset.mp hd).2.1.lt_of_ne hne
    change exp (-t*d) • component hcf.1 d y = 0
    rw [component_zero hcf h hy hd',smul_zero]
  · intro hnot
    have hz : component hcf.1 3 y = 0 := by
      by_contra hne
      exact hnot (hf.mem_toFinset.mpr ⟨by norm_num,le_rfl,_,hne,proj_eigen T 3 y⟩)
    change exp (-t*3) • component hcf.1 3 y = 0
    rw [hz,smul_zero]

/-- Norm decay follows from the orthogonal splitting, with sharp constant one. -/
theorem decay (h : Exclusion hμ hcf.1) (ht : 0 ≤ t) (hx : Sector hμ x) :
    ‖S hcf.1 t x‖ ≤ exp (-t*3) * ‖x‖ := by
  let u := component hcf.1 3 x
  let w := x-u
  have hu : Sector hμ u := hx.at_level hcf 3
  have hw : Sector hμ w := hx.sub hu
  have hm : Mode hcf.1 3 u := component_mode hμ hcf 3 x
  have hz : component hcf.1 3 w = 0 := by
    rw [show w = x-u from rfl,map_sub,component_self _ hm]
    exact sub_self _
  obtain ⟨δ,hδ,hr⟩ := strict_remainder hcf h
  have hB := hr t ht w hw
  rw [hz,smul_zero,sub_zero] at hB
  have hC : ‖S hcf.1 t w‖ ≤ exp (-t*3) * ‖w‖ :=
    hB.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr ht)))
      (norm_nonneg _))
  have horth (v : Space μ) (hv : component hcf.1 3 v = 0) : ⟪v,u⟫ = 0 := by
    rw [← component_self hcf.1 hm,← component_inner,hv,inner_zero_left]
  have hp : ⟪S hcf.1 t w,u⟫ = 0 := horth _ (by rw [component_scale hμ hcf 3 ht,hz,smul_zero])
  have h₁ : ‖w‖^2 + ‖u‖^2 = ‖x‖^2 := by
    rw [show x = w+u from (sub_add_cancel x u).symm,norm_add_sq_real,horth w hz]
    simp only [mul_zero,add_zero]
  have h₂ : ‖S hcf.1 t x‖^2 = ‖S hcf.1 t w‖^2 + (exp (-t*3) * ‖u‖)^2 := by
    conv_lhs => rw [show x = w+u from (sub_add_cancel x u).symm,map_add,hm _ ht,norm_add_sq_real,
      real_inner_smul_right (S hcf.1 t w) u (exp (-t*3)),hp,norm_smul (exp (-t*3)) u,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    simp only [mul_zero,add_zero]
  apply le_of_sq_le_sq _ (mul_nonneg (exp_pos _).le (norm_nonneg _))
  rw [h₂,mul_pow (exp (-t*3)) ‖x‖,← h₁,mul_add,← mul_pow,← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hC 2) le_rfl

end StressTensor.Shear
end

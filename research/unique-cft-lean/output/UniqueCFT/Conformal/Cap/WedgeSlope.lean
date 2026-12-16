module

public import UniqueCFT.Conformal.Cap.WedgeDual
public import UniqueCFT.Conformal.Sector.Four
public import UniqueCFT.Conformal.Modular.Translation
public import UniqueCFT.Analysis.Modular.Complement
public import UniqueCFT.Analysis.Modular.Invariant
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Pairing the modular orbit with a translated modular orbit reads
the generator of that translation. The scalar argument only requires
a first absolute moment on each modular side. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Cap

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion Entropy.Sector
open GNS GNS.Spectrum Diamond.Domain Geometry.Wedge Complex Filter
open scoped InnerProductSpace Topology

theorem value_complement {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Ω ξ : H} {M : VonNeumannAlgebra H}
    (h : Regular Ω ξ M) (k : Regular Ω ξ M.commutant) :
    value Ω ξ M + value Ω ξ M.commutant = 0 := by
  have he (t : ℝ) : boostAt Ω M.commutant (Real.exp t) ξ =
      boostAt Ω M (Real.exp (-t)) ξ := by
    rw [boostAt_eq k.standardAt,boostAt_eq h.standardAt,Real.log_exp,Real.log_exp,
      standard_commutant h.standardAt.1 h.standardAt.2 k.standardAt.2]
    exact motion_complement _ _ _
  have hd := k.derivative
  simp only [he] at hd
  have ha : HasDerivAt (fun t => ⟪ξ,boostAt Ω M (Real.exp t) ξ⟫_ℂ)
      (I * (value Ω ξ M : ℂ)) (-(0:ℝ)) := by simpa only [neg_zero] using h.derivative
  have hc := ha.scomp (h := fun t => -t) 0 (hasDerivAt_id' 0).neg
  have hi := congrArg Complex.im (hd.unique hc)
  simp only [neg_smul,one_smul,neg_im,I_mul_im,ofReal_re] at hi
  linarith only [hi]

variable {R : WightmanFamily 2} {M N : VonNeumannAlgebra (GNS.space R)}
    {ξ : GNS.space R} {v : QFTInfra.Foundation.Point 2}

theorem axis_slope (hx : ξ ∈ (timeGroup R v).generatorDomain) (c : ℝ) :
    Tendsto (fun t : ℝ => (⟪ξ,translationUnitary R (((Real.exp (-t)-1)*c) • v) ξ⟫_ℂ).im / t)
      (𝓝[>] 0) (𝓝 (-c * (⟪ξ,energy (timeGroup R v) ξ⟫_ℂ).re)) := by
  let U := timeGroup R v
  have ht : HasDerivAt (fun t : ℝ => (Real.exp (-t)-1)*c) (-c) 0 := by
    simpa using ((((hasDerivAt_id' (0:ℝ)).neg.exp).sub_const 1).mul_const c)
  have hd := HasDerivAt.inner ℂ (hasDerivAt_const (0:ℝ) ξ) (hasDerivAt_energy U hx)
  have hi : HasDerivAt (fun t => (⟪ξ,U.U t ξ⟫_ℂ).im)
      (⟪ξ,energy U ξ⟫_ℂ).re ((Real.exp (-(0:ℝ))-1)*c) := by
    simpa only [Function.comp_def,imCLM_apply,inner_zero_left,add_zero,inner_smul_right,
      I_mul_im,neg_zero,Real.exp_zero,sub_self,zero_mul] using
      imCLM.hasFDerivAt.comp_hasDerivAt 0 hd
  have h := (hi.scomp 0 ht).tendsto_slope_zero_right
  have h0 : (⟪ξ,ξ⟫_ℂ).im = 0 := by simp [inner_self_eq_norm_sq_to_K,sq]
  simpa only [Function.comp_apply,zero_add,neg_zero,Real.exp_zero,sub_self,zero_mul,
    zero_smul,translation_zero,one_apply_eq_self,h0,sub_zero,smul_eq_mul,div_eq_inv_mul,U,timeGroup_apply,
    translationUnitary_apply] using h

theorem translated_value (hv : v ∈ closedFutureCone 2)
    (h : Regular (vacuum R) ξ M) (k : Regular (vacuum R) ξ N)
    (hi : ∀ t : ℝ, 0 ≤ t → conjugate (translationUnitary R (t • v)) M ≤ M)
    (hx : ξ ∈ (timeGroup R v).generatorDomain) (c : ℝ)
    (he : conjugate (translationUnitary R (c • v)) M = N) :
    value (vacuum R) ξ N - value (vacuum R) ξ M =
      -c * (⟪ξ,energy (timeGroup R v) ξ⟫_ℂ).re := by
  apply tendsto_nhds_unique_of_eventuallyEq (h.pair k) (axis_slope hx c)
  refine Eventually.of_forall fun t => ?_
  let B := boostAt (vacuum R) M (Real.exp t)
  have hm (r : ℝ) : B * translationUnitary R (r • v) =
      translationUnitary R ((Real.exp t*r) • v) * B :=
    translation_scale hv h.standardAt hi (Real.exp_pos t) _
  have hvac := translationUnitary_vacuum R (c • v)
  have heq : boostAt (vacuum R) N (Real.exp t) =
      B * translationUnitary R (((Real.exp (-t)-1)*c) • v) := by
    have hs : boostAt (vacuum R) N (Real.exp t) =
        translationUnitary R (c • v) * B * (translationUnitary R (c • v))⁻¹ := by
      rw [← he]
      exact (canonical (vacuum R)).covariant M _ hvac _ (Real.exp_pos _)
    have hneg : (translationUnitary R (c • v))⁻¹ = translationUnitary R ((-c) • v) := by
      rw [neg_smul,translationUnitary_neg]
      rfl
    rw [hs,hneg,mul_assoc,hm,← mul_assoc,← translationUnitary_add,← add_smul,hm]
    congr 3
    rw [← mul_assoc,mul_sub,← Real.exp_add,add_neg_cancel,Real.exp_zero]
    ring
  dsimp only
  rw [heq]
  change (⟪B ξ,B (translationUnitary R (((Real.exp (-t)-1)*c) • v) ξ)⟫_ℂ).im / t = _
  rw [B.inner_map_map]

end UniqueCFT.Cap
end

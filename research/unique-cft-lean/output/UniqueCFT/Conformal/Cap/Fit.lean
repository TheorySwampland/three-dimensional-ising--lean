module

public import UniqueCFT.Conformal.Cap.Vector
public import UniqueCFT.Conformal.Cap.WedgeInner
public import UniqueCFT.Geometry.Sector.Constant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A large parabolic cut and the ordinary wedge both admit the
positive-time local probes in their strong modular domains. The
comparison uses only finite physical diamonds and ordinary translations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Cap

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Geometry Geometry.Sector Geometry.RayCut Diamond Diamond.Future
open GNS.Spectrum UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open Set

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {ρ L c : ℝ}

theorem vertical_subset_constant (hl : 0 < L) :
    nullFrame '' region 0 L ⊆ cone (Wedge.const L⁻¹) := by
  rintro _ ⟨x,hx,rfl⟩
  have hs : x ∈ openFutureCone 2 := by simpa only [zero_smul,sub_zero] using hx.1
  have hd : 0 < depth 0 (nullFrame x) := by
    change 0 < 0 - (x 1 - x 0)
    exact sub_pos.mpr (sub_neg.mpr (abs_lt.mp (first_lt hs)).2)
  rw [mem_cone_const (inv_pos.mpr hl),inv_inv]
  refine ⟨hd,?_,?_⟩
  · have hv := hs.2
    simp [square_eq,Fin.sum_univ_two] at hv
    rw [height,sub_pos,div_lt_iff₀ hd]
    change x 2 ^ 2 < (x 1+x 0) * (0 - (x 1-x 0))
    linarith only [hv]
  · have hm := first_lt hx.2
    simp [time] at hm
    change 0 - (x 1-x 0) < L
    linarith only [(abs_lt.mp hm).1,(abs_lt.mp hm).2]

/-- Translation taking a parabolic cut at the origin to the cap
with fixed lower apex. -/
def displacement (c : ℝ) : Point 2 := nullFrame.symm (-(c⁻¹,0,0))

theorem constant_image (hc : 0 < c) :
    Wedge.conjugate (GNS.translationUnitary R (displacement c))
      ((completedGround hμ hR).net.cut (Wedge.quad c)) =
      (completedGround hμ hR).net.alg (cone (Wedge.const c)) := by
  rw [Wedge.Net.cut,conjugate_net R (completed_covariant hμ hR),displacement,
    ContinuousLinearEquiv.apply_symm_apply,neg_neg,cone_const hc]

theorem large_fit (hρ : 0 < ρ) (hl : 2*ρ < L) :
    Domain.Fits (completed hμ hR (-ρ) (2*ρ))
      ((completedGround hμ hR).net.cut (Wedge.quad L⁻¹)) := by
  have hL := (mul_pos zero_lt_two hρ).trans hl
  have hj : completed hμ hR 0 L ≤ (completedGround hμ hR).net.alg (cone (Wedge.const L⁻¹)) :=
    (completedGround hμ hR).net.mono (vertical_subset_constant hL)
  rw [← constant_image hμ hR (inv_pos.mpr hL)] at hj
  have hh := ((completed_fits hμ hR 0 hl).mono le_rfl hj).translate (-(displacement L⁻¹))
  rw [← Wedge.conjugate_mul,← GNS.translationUnitary_add,neg_add_cancel] at hh
  have he : GNS.translationUnitary R 0 = 1 := by
    ext x
    rw [GNS.translationUnitary_apply,GNS.translation_zero,one_apply_eq_self]
    rfl
  rwa [he,Wedge.conjugate_one] at hh

theorem wedge_fit_dual (ρ : ℝ) :
    Domain.Fits (completed hμ hR (-ρ) (2*ρ)) ((completedGround hμ hR).net.cut 0).commutant := by
  obtain ⟨z,hz⟩ := wedge_lower hμ hR 0 0 (0+Real.pi) (ρ+1)
  have he : face hμ hR 0 0 0 = (completedGround hμ hR).net.cut 0 := by
    rw [face,wedge_base]
    rfl
  rw [← he,wedge_origin_duality]
  exact ((completed_fits hμ hR (-(ρ+1)) (by linarith : 2*ρ < 2*(ρ+1))).translate z).mono
    le_rfl hz.self_of_nhds

end UniqueCFT.Cap
end

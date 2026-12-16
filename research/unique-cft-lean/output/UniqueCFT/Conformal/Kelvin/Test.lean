module

public import UniqueCFT.Conformal.ConverseTransfer
public import UniqueCFT.Field.TwoPointGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Inversion acts on compactly supported tests avoiding its pole.
The Jacobian is included in the weight on the test, so the action
is involutive for every real scaling dimension. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Kelvin

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Set Filter
open scoped Topology ContDiff

def inv (x : Point 2) : Point 2 := (radius x ^ 2)⁻¹ • x

def Good (f : RealTest) : Prop := HasCompactSupport ⇑f ∧ (0 : Point 2) ∉ tsupport ⇑f

@[simp] theorem inv_zero : inv 0 = 0 := smul_zero _

@[simp] theorem inv_inv (x : Point 2) : inv (inv x) = x := by
  by_cases hx : x = 0
  · simp [hx]
  exact unit_inversion_twice hx

theorem inv_bijective : Function.Bijective inv := (show Function.Involutive inv from inv_inv).bijective

@[simp] theorem inv_eq_zero {x : Point 2} : inv x = 0 ↔ x = 0 :=
  ⟨fun h => inv_bijective.1 (h.trans inv_zero.symm),fun h => h ▸ inv_zero⟩

theorem radius_inv {x : Point 2} (hx : x ≠ 0) : radius (inv x) = (radius x)⁻¹ := by
  have hp := radius_pos_of_ne x hx
  apply (sq_eq_sq₀ (show 0 ≤ radius (inv x) from Real.sqrt_nonneg _) (inv_pos.mpr hp).le).mp
  rw [radius_sq, inv, sqLength_smul, ← radius_sq]
  field_simp

theorem inv_smooth {x : Point 2} (hx : x ≠ 0) : ContDiffAt ℝ ∞ inv x := by
  have hd : ContDiffAt ℝ ∞ sqLength x := by unfold sqLength dotProduct; fun_prop
  change ContDiffAt ℝ ∞ (fun y => (radius y ^ 2)⁻¹ • y) x
  simp only [radius_sq]
  exact (hd.inv (sqLength_pos hx).ne').smul contDiffAt_id

theorem Good.nonzero {f : RealTest} (hf : Good f) {x : Point 2} (hx : x ∈ tsupport ⇑f) :
    x ≠ 0 := fun he => hf.2 (he ▸ hx)

theorem Good.compact_image {f : RealTest} (hf : Good f) :
    IsCompact (inv '' tsupport ⇑f) :=
  hf.1.image_of_continuousOn fun _ hx => (inv_smooth (hf.nonzero hx)).continuousAt.continuousWithinAt

theorem Good.zero_not_mem {f : RealTest} (hf : Good f) : 0 ∉ inv '' tsupport ⇑f := by
  rintro ⟨x,hx,he⟩
  exact hf.nonzero hx (inv_eq_zero.mp he)

def value (Δ : ℝ) (f : RealTest) (x : Point 2) : ℝ :=
  radius x ^ (2*Δ-6) * f (inv x)

theorem value_support (Δ : ℝ) (f : RealTest) (hf : Good f) :
    tsupport (value Δ f) ⊆ inv '' tsupport ⇑f := by
  apply closure_minimal _ hf.compact_image.isClosed
  intro x hx
  exact ⟨inv x,subset_tsupport _ (right_ne_zero_of_mul (show value Δ f x ≠ 0 from hx)),
    inv_inv x⟩

theorem value_compact (Δ : ℝ) (f : RealTest) (hf : Good f) :
    HasCompactSupport (value Δ f) :=
  hf.compact_image.of_isClosed_subset (isClosed_tsupport _) (value_support Δ f hf)

theorem value_smooth (Δ : ℝ) (f : RealTest) (hf : Good f) : ContDiff ℝ ∞ (value Δ f) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hf.compact_image.isClosed.isOpen_compl.mem_nhds hf.zero_not_mem] with y hy
    exact not_not.mp (fun hn => hy (value_support Δ f hf (subset_tsupport _ hn)))
  have hd : ContDiffAt ℝ ∞ sqLength x := by unfold sqLength dotProduct; fun_prop
  have he (y : Point 2) : radius y ^ (2*Δ-6) = sqLength y ^ (Δ-3) := by
    rw [← radius_sq,show 2*Δ-6 = (↑(2:ℕ) : ℝ) * (Δ-3) by push_cast;ring]
    exact Real.rpow_natCast_mul (Real.sqrt_nonneg _) 2 _
  change ContDiffAt ℝ ∞ (fun y => radius y ^ (2*Δ-6) * f (inv y)) x
  simp only [he]
  exact (hd.rpow_const_of_ne (sqLength_pos hx).ne').mul
    ((f.smooth ⊤).contDiffAt.comp x (inv_smooth hx))

def test (Δ : ℝ) (f : RealTest) (hf : Good f) : RealTest :=
  (value_compact Δ f hf).toSchwartzMap (value_smooth Δ f hf)

theorem test_apply (Δ : ℝ) (f : RealTest) (hf : Good f) (x : Point 2) :
    test Δ f hf x = radius x ^ (2*Δ-6) * f (inv x) := rfl

theorem test_support (Δ : ℝ) (f : RealTest) (hf : Good f) :
    tsupport ⇑(test Δ f hf) ⊆ inv '' tsupport ⇑f :=
  value_support Δ f hf

theorem test_good (Δ : ℝ) (f : RealTest) (hf : Good f) : Good (test Δ f hf) :=
  ⟨value_compact Δ f hf,fun h => hf.zero_not_mem (test_support Δ f hf h)⟩

theorem test_twice (Δ : ℝ) (f : RealTest) (hf : Good f) :
    test Δ (test Δ f hf) (test_good Δ f hf) = f := by
  ext x
  rw [test_apply,test_apply,inv_inv]
  by_cases hx : x = 0
  · have hz : f x = 0 := not_not.mp fun h => hf.nonzero (subset_tsupport _ h) hx
    rw [hz,mul_zero,mul_zero]
  have hp := radius_pos_of_ne x hx
  rw [radius_inv hx,Real.inv_rpow hp.le,← mul_assoc,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hp _).ne',one_mul]

end UniqueCFT.Kelvin
end

module

public import UniqueCFT.Conformal.Diamond.CanonicalWindow
public import UniqueCFT.Field.GNS.DilationTest
public import UniqueCFT.Field.Ordered.Definition

/-! Positive dilations transport ordered Euclidean words and joint
Schwartz tests using the inverse volume Jacobian in every slot. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Magnetic

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT

variable {n : ℕ} {r : ℝ}

/-- The scaled support pulls back into the original support. -/
theorem pushScale_support (hr : 0 < r) {f : RealTest} {x : Point 2}
    (hx : x ∈ tsupport (⇑(Diamond.pushScale r f))) :
    r⁻¹ • x ∈ tsupport (⇑f) := by
  have hs : tsupport (⇑(Diamond.pushScale r f)) ⊆
      (fun y : Point 2 => r⁻¹ • y) ⁻¹' tsupport (⇑f) := by
    have hc : Continuous (fun y : Point 2 => r⁻¹ • y) := by fun_prop
    refine closure_minimal ?_ ((isClosed_tsupport (⇑f)).preimage hc)
    intro y hy
    rw [Function.mem_support, Diamond.pushScale_apply hr] at hy
    exact subset_tsupport _ (right_ne_zero_of_mul hy)
  exact hs hx

/-- Positive dilation preserves both the positive-time condition and
the strict time ordering of all windows. -/
def pushWord (hr : 0 < r) (u : OrderedTest n) : OrderedTest n where
  f i := Diamond.pushScale r (u.f i)
  compact i := Diamond.pushScale_compact hr (u.compact i)
  positive i x hx := by
    have ht := u.positive i _ (pushScale_support hr hx)
    rw [Pi.smul_apply, smul_eq_mul] at ht
    exact pos_of_mul_pos_right ht (inv_pos.mpr hr).le
  ordered i j hij x hx y hy := by
    have ht := u.ordered i j hij _ (pushScale_support hr hx) _ (pushScale_support hr hy)
    simp only [Pi.smul_apply, smul_eq_mul] at ht
    exact (mul_lt_mul_iff_right₀ (inv_pos.mpr hr)).mp ht

theorem pushWord_apply (hr : 0 < r) (u : OrderedTest n) (i : Fin n) (x : Point 2) :
    (pushWord hr u).f i x = (r^3)⁻¹ * u.f i (r⁻¹ • x) :=
  Diamond.pushScale_apply hr (u.f i) x

/-- Density transport on joint tests, including degree zero. -/
def jointPush (n : ℕ) (hr : 0 < r) : Test 2 n →L[ℂ] Test 2 n :=
  (↑(((r^3)⁻¹)^n) : ℂ) • GNS.jointDilation n r⁻¹ (inv_pos.mpr hr)

theorem jointPush_apply (hr : 0 < r) (φ : Test 2 n) (x : Config 2 n) :
    jointPush n hr φ x = (↑(((r^3)⁻¹)^n) : ℂ) * φ (r⁻¹ • x) := rfl

end StressTensor.IsingIII.OPE.Buffered.Magnetic
end

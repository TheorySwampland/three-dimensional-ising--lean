module

public import UniqueCFT.Field.Scale
import IsingI.Uniqueness

/-! A spatial dilation of full joint tests preserves infinite-order
flatness at all coincidences. The original Euclidean scaling law
determines the action on every joint Schwartz test by tensor density. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {r Δ : ℝ} {n : ℕ}

/-- Precompose every coordinate of a joint test by the same dilation. -/
def jointDilation (n : ℕ) (r : ℝ) (hr : 0 < r) : Test 2 n →L[ℂ] Test 2 n :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne') : Config 2 n ≃L[ℝ] Config 2 n)

theorem jointDilation_apply (hr : 0 < r) (f : Test 2 n) (x : Config 2 n) :
    jointDilation n r hr f x = f (r • x) := rfl

/-- Coincidence flatness is stable under positive dilations. -/
theorem jointDilation_flat (hr : 0 < r) {f : Test 2 n} (hf : VanishesOnDiagonal f) :
    VanishesOnDiagonal (jointDilation n r hr f) := by
  let e : Config 2 n ≃L[ℝ] Config 2 n := ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')
  intro k x hx
  have hx' : e x ∈ coincidenceLocus 2 n := by
    obtain ⟨i,j,hij,he⟩ := hx
    exact ⟨i, j, hij, congrArg (fun z : Point 2 => r • z) he⟩
  change iteratedFDeriv ℝ k ((f : Config 2 n → ℂ) ∘ e.toContinuousLinearMap) x = 0
  erw [e.toContinuousLinearMap.iteratedFDeriv_comp_right (x := x) (i := k) (f.smooth k) le_rfl]
  change (iteratedFDeriv ℝ k f (e x)).compContinuousLinearMap _ = 0
  rw [hf k _ hx']
  ext
  simp

/-- Flat test on which the rescaled Schwinger pairing is evaluated. -/
def flatDilation (hr : 0 < r) (f : ZeroTest 2 n) : ZeroTest 2 n :=
  ⟨jointDilation _ r hr f.val, jointDilation_flat hr f.property⟩

/-- Inverse of the n-fold scalar factor in the smeared field law. -/
def jointWeight (Δ r : ℝ) (n : ℕ) : ℂ := (((r ^ (Δ-3))^n : ℝ) : ℂ)⁻¹

variable {μ : FieldLaw} {E : OS 2 E2.InteriorPositiveTime E4.Schwartz}

theorem moment_dilation (hs : IsScaleCovariant μ Δ) (hr : 0 < r)
    {M : MomentDistribution} (hm : RepresentsFieldMoments μ M) (f : Test 2 n) :
    jointWeight Δ r n * M n (jointDilation n r hr f) = M n f := by
  let N : MomentDistribution := fun k =>
    (jointWeight Δ r k) • (M k).comp (jointDilation k r hr)
  have hn : RepresentsFieldMoments μ N := by
    intro k u
    obtain ⟨hi, v, hv, _⟩ := hm k u
    obtain ⟨_, w, hw, he⟩ := hm k (fun i => dilateTest r hr (u i))
    have hs' : jointDilation k r hr v = w := by
      ext x
      rw [jointDilation_apply, hv, hw]
      rfl
    refine ⟨hi, v, hv, ?_⟩
    change jointWeight Δ r k * M k (jointDilation k r hr v) = _
    have hp : (((r ^ (Δ-3))^k : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_pos (Real.rpow_pos_of_pos hr _) _).ne'
    rw [jointWeight, hs', he, mixedMoment_dilation hs hr u, Complex.ofReal_mul,
      inv_mul_cancel_left₀ hp]
  exact DFunLike.congr_fun (congrFun (IsingI.momentDistribution_unique hn hm) n) f

theorem schwinger_dilation (hs : IsScaleCovariant μ Δ) (hr : 0 < r)
    (he : IsSchwingerFamilyOf μ E) (f : ZeroTest 2 n) :
    jointWeight Δ r n * E.S n (flatDilation hr f) = E.S n f := by
  obtain ⟨_, hm, _, h, _⟩ := he
  rw [h, h]
  exact moment_dilation hs hr hm _

end UniqueCFT.GNS
end

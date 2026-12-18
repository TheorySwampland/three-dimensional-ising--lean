module

public import StressTensor.Native.Fourier.Form

/-! Verify all tensor symmetries of a shaped window on bounded sine
and cosine probes. The equivariance of each single reflection can be
passed to the sphere independently, before taking a closure of axes. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native.Fourier

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open MeasureTheory UniqueCFT.Coupling UniqueCFT.Transfer
open scoped Topology RealInnerProductSpace

variable {μ : FieldLaw} {V : Set (Point 2)}
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {Δ : ℝ} {E : ExteriorForm μ} {l : Values}
    (hμ : IsSubsequentialScalingLimit ν p a μ)

def reflected (y : Point 2) (f : UnitTest) : UnitTest :=
  ⟨(mirror y).pull f.val, (mirror y).pull_compact f.property.1, by
    rw [show ⇑((mirror y).pull f.val) = ⇑f.val ∘ ⇑(mirror y).motion from
      funext ((mirror y).pull_apply f.val), tsupport_comp_eq_preimage]
    intro z hz
    have he : 1 < radius ((mirror y).motion z) := f.property.2 hz
    rw [mirror_radius] at he
    exact he⟩

theorem reflected_scaled (y : Point 2) (f : UnitTest) (c : ℝ) :
    reflected y (scaled c f) = scaled c (reflected y f) :=
  Subtype.ext (map_smul (mirror y).pull c f.val)

def Equivariant (l : Values) (y : Point 2) : Prop :=
  ∀ A b f, l (transform (householder y) A) b f = l A b (reflected y f)

def spinOp : Outer μ →ₗᵢ[ℝ] Outer μ where
  toFun := outerSpin hμ
  map_add' G H := Subtype.ext (map_add (spinLp hμ) G.val H.val)
  map_smul' c G := Subtype.ext (map_smul (spinLp hμ) c G.val)
  norm_map' G := (spinLp hμ).norm_map G.val

def mirrorOp (y : Point 2) : Outer μ →ₗᵢ[ℝ] Outer μ where
  toFun := outerReflect hμ y
  map_add' G H := Subtype.ext (map_add (reflectLp hμ y) G.val H.val)
  map_smul' c G := Subtype.ext (map_smul (reflectLp hμ y) c G.val)
  norm_map' G := (reflectLp hμ y).norm_map G.val

theorem spin_cos (f : UnitTest) : outerSpin hμ (probe μ false f) = probe μ false f := by
  apply Subtype.ext
  apply Lp.ext
  refine ((spinLp_ae hμ _).trans
    ((neg_preserving hμ).quasiMeasurePreserving.ae_eq_comp (probe_ae μ false f))).trans ?_
  refine EventuallyEq.trans ?_ (probe_ae μ false f).symm
  exact Eventually.of_forall fun ω => Real.cos_neg (ω f.val)

theorem spin_sin (f : UnitTest) : outerSpin hμ (probe μ true f) = -probe μ true f := by
  apply Subtype.ext
  apply Lp.ext
  refine ((spinLp_ae hμ _).trans
    ((neg_preserving hμ).quasiMeasurePreserving.ae_eq_comp (probe_ae μ true f))).trans ?_
  filter_upwards [Lp.coeFn_neg (probe μ true f).val, probe_ae μ true f] with ω hn hp
  change Real.sin (-(ω f.val)) = (-(probe μ true f).val) ω
  rw [Real.sin_neg, hn, Pi.neg_apply, hp]
  rfl

theorem reflect_probe (y : Point 2) (b : Bool) (f : UnitTest) :
    outerReflect hμ y (probe μ b f) = probe μ b (reflected y f) := by
  apply Subtype.ext
  apply Lp.ext
  refine ((reflectLp_ae hμ y _).trans
    (((mirror y).preserving hμ).quasiMeasurePreserving.ae_eq_comp (probe_ae μ b f))).trans ?_
  exact (probe_ae μ b (reflected y f)).symm

theorem Matches.spin (h : Matches E l) (hs : ∀ A f, l A true f = 0)
    (A : Tensor) (G : Outer μ) : E.eval A (outerSpin hμ G) = E.eval A G := by
  have he : (E.eval A).comp (spinOp hμ).toContinuousLinearMap = E.eval A := by
    apply clm_ext
    intro b f
    change E.eval A (outerSpin hμ (probe μ b f)) = _
    cases b
    · rw [spin_cos]
    rw [spin_sin, map_neg, h, hs, neg_zero]
  exact DFunLike.congr_fun he G

theorem Matches.mirror (h : Matches E l) {y : Point 2} (he : Equivariant l y)
    (A : Tensor) (G : Outer μ) :
    E.eval (transform (householder y) A) G = E.eval A (outerReflect hμ y G) := by
  have heq : E.eval (transform (householder y) A) =
      (E.eval A).comp (mirrorOp hμ y).toContinuousLinearMap := by
    apply clm_ext
    intro b f
    change _ = E.eval A (outerReflect hμ y (probe μ b f))
    rw [reflect_probe,h,h,he]
  exact DFunLike.congr_fun heq G

theorem Matches.W_mirror (h : Matches E l) {y : Point 2} (he : Equivariant l y)
    (A : Tensor) : E.W (transform (householder y) A) = reflect hμ y (E.W A) := by
  apply ext_inner_right ℝ
  intro v
  rw [← (reflect hμ y).inner_map_map (reflect hμ y (E.W A)) v, reflect_twice,
    E.W_sphere, E.W_sphere]
  exact h.mirror hμ he A (sphereOuter μ v)

theorem Matches.sigma (h : Matches E l) (hs : ∀ A b f, l A.transpose b f = l A b f)
    (A : Tensor) : E.eval A.transpose = E.eval A :=
  clm_ext fun b f => (h _ b f).trans ((hs A b f).trans (h A b f).symm)

theorem Matches.trace (h : Matches E l) (ht : ∀ b f, l 1 b f = 0) : E.eval 1 = 0 :=
  clm_ext fun b f => (h _ b f).trans (ht b f)

end StressTensor.Native.Fourier
end

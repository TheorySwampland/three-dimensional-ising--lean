module

public import UniqueCFT.Conformal.Radial.MirrorAction
public import UniqueCFT.Conformal.Radial.Parity
import Mathlib.Tactic.Ring

/-! Three successive reflections on the spatial coordinates give the
corresponding pullback on field vectors. In particular the conjugation
law holds also on completed sphere records. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Coupling MeasureTheory Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ)

theorem mirror_compare {y z : Point 2} (h : sqLength y = sqLength z) :
    (mirror (y-z)).motion y = z := by
  by_cases he : y = z
  · simp [he]
  have hz := sqLength_pos (sub_ne_zero.mpr he)
  have hm : 2 * (y ⬝ᵥ (y-z)) = sqLength (y-z) := by
    unfold sqLength at h ⊢
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm z y,h]
    ring
  rw [mirror_apply,hm,div_self hz.ne',one_smul,sub_sub_cancel]

theorem mirror_conjugate (y z x : Point 2) :
    (mirror y).motion ((mirror z).motion ((mirror y).motion x)) =
      (mirror ((mirror y).motion z)).motion x := by
  rw [mirror_apply z,mirror_sub,mirror_smul,mirror_twice,mirror_apply ((mirror y).motion z),
    mirror_sqLength,← mirror_dot y x ((mirror y).motion z),mirror_twice]

theorem mirror_triple {u v w : Point 2} {g : Rigid}
    (h : ∀ x, (mirror w).motion ((mirror v).motion ((mirror u).motion x)) = g.motion x)
    (ω : TemperedField) :
    (mirror w).sample ((mirror v).sample ((mirror u).sample ω)) = g.sample ω := by
  ext f
  simp only [Rigid.sample_apply]
  exact congrArg ω (SchwartzMap.ext fun x => by simp only [Rigid.pull_apply,h])

theorem reflectLp_triple {u v w : Point 2} {g : Rigid}
    (h : ∀ x, (mirror w).motion ((mirror v).motion ((mirror u).motion x)) = g.motion x)
    (x : Ambient μ) :
    reflectLp hμ u (reflectLp hμ v (reflectLp hμ w x)) =
      Lp.compMeasurePreserving g.sample (g.preserving hμ) x := by
  apply Lp.ext
  have hu := ((mirror u).preserving hμ).quasiMeasurePreserving
  have hv := ((mirror v).preserving hμ).quasiMeasurePreserving
  refine ((reflectLp_ae hμ u _).trans (hu.ae_eq_comp
    ((reflectLp_ae hμ v _).trans (hv.ae_eq_comp (reflectLp_ae hμ w x))))).trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving x (g.preserving hμ)).symm
  exact Eventually.of_forall fun ω => congrArg x (mirror_triple h ω)

theorem reflect_triple {u v w y : Point 2}
    (h : ∀ x, (mirror w).motion ((mirror v).motion ((mirror u).motion x)) =
      (mirror y).motion x) (x : Space μ) :
    reflect hμ u (reflect hμ v (reflect hμ w x)) = reflect hμ y x :=
  Subtype.ext (reflectLp_triple hμ h x.val)

theorem reflect_conjugate (y z : Point 2) (x : Space μ) :
    reflect hμ y (reflect hμ z (reflect hμ y x)) = reflect hμ ((mirror y).motion z) x :=
  reflect_triple hμ (mirror_conjugate y z) x

theorem reflect_normal_smul (y : Point 2) {b : ℝ} (hb : b ≠ 0) (x : Space μ) :
    reflect hμ (b • y) x = reflect hμ y x := by
  apply Subtype.ext
  exact congrArg (fun z : Rigid => Lp.compMeasurePreserving z.sample (z.preserving hμ) x.val)
    (mirror_normal_smul y hb)

end UniqueCFT.Radial
end

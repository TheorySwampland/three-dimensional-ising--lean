module

public import UniqueCFT.Conformal.Domain.PlaneBoundaryMotion
public import UniqueCFT.Conformal.Domain.PlaneBoundarySmear
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Symmetry of a single insertion on arbitrary joint test vectors.
Compact real time cutoffs recover the pointwise identity from the
smeared one. Translation then removes the time phase. This avoids
assuming a density statement for tensor-valued Laplace representatives. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open OSReconstruction MeasureTheory Filter Set
open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open scoped Topology InnerProductSpace

variable {m n : ℕ} {E : Euclidean 2} {R : WightmanFamily 2}
    {f : RealTest} {c b : ℝ} (J : Insertion) (h : Pair E R)

theorem Insertion.real_symmetric (hf : HasCompactSupport (f : Point 2 → ℝ))
    (s : ℝ) (hc : 0 < c) (hb : 0 < b) (φ : Test 2 n) (ψ : Test 2 m) :
    ⟪h.joint n φ,h.joint (m+1) (J.test f s s c b ψ)⟫_ℂ =
      ⟪h.joint (n+1) (J.test f s s b c φ),h.joint m ψ⟫_ℂ := by
  let U := fun t : ℝ => ⟪h.joint n φ,h.joint (m+1) (J.test f t t c b ψ)⟫_ℂ
  let V := fun t : ℝ => ⟪h.joint (n+1) (J.test f t t b c φ),h.joint m ψ⟫_ℂ
  have hu : Continuous U := continuous_const.inner
    ((h.joint (m+1)).continuous.comp (J.real f hf hc hb ψ))
  have hv : Continuous V := ((h.joint (n+1)).continuous.comp
    (J.real f hf hb hc φ)).inner continuous_const
  have he : U =ᵐ[volume] V := by
    apply ae_eq_of_integral_contDiff_smul_eq hu.locallyIntegrable hv.locallyIntegrable
    intro a ha _
    obtain ⟨g,hg,hge⟩ := exists_time_cut hf ha
    have he (t : ℝ) (x : Point 2) (hx : x 0 = t) : g x = a t * f x := by
      rw [hge, hx]
    refine Eq.trans ?_ ((J.integrated_symmetric h hg hc hb φ ψ).trans ?_)
    · apply integral_congr_ae
      exact .of_forall fun t => by
        simp only [U, J.cut h f g t t hc hb ψ (a t) (he t), ← Complex.coe_smul,
          inner_smul_right, smul_eq_mul]
    · apply integral_congr_ae
      exact .of_forall fun t => by
        simp only [V, J.cut h f g t t hb hc φ (a t) (he t), ← Complex.coe_smul,
          inner_smul_left, Complex.conj_ofReal, smul_eq_mul]
  exact congrFun (Measure.eq_of_ae_eq he hu hv) s

theorem Insertion.symmetric (hf : HasCompactSupport (f : Point 2 → ℝ))
    (s : ℝ) (hc : 0 < c) (hb : 0 < b) (φ : Test 2 n) (ψ : Test 2 m) :
    ⟪h.joint n φ,h.joint (m+1) (J.test f s 0 c b ψ)⟫_ℂ =
      ⟪h.joint (n+1) (J.test f s 0 b c φ),h.joint m ψ⟫_ℂ := by
  have he := J.real_symmetric h hf s hc hb (timeShiftSchwartzNPoint (d := 2) s φ)
    (timeShiftSchwartzNPoint (d := 2) s ψ)
  have ht {k : ℕ} (v : Test 2 k) :
      h.joint k (timeShiftSchwartzNPoint (d := 2) s v) =
        (timeGroup R Diamond.time).U s (h.joint k v) := by
    rw [timeGroup_apply, physical_time_vec, h.translation_time]
  rwa [J.motion h f s hc hb, J.motion h f s hb hc, shift_cancel, shift_cancel,
    ht, ht, inner_group, inner_group] at he

end UniqueCFT.GNS.Spectrum.Wick
end

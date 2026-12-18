module

public import StressTensor.Ward.Fluctuation
public import StressTensor.Ward.Window

/-! The original covariance, represented using a common infinite spin
state and two independent Gaussian noises. A restricted cell can then
be paired with magnetic legs that still use the full observation. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open StressTensor.Affine (Space)
open UniqueCFT.Entropy (readPattern)
open UniqueCFT.Observation (integral_finiteLaw_prod)
open scoped RealInnerProductSpace

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {m : ℕ}
  (ν : CriticalState) (D : Finset Site) (b : Site → ℝ)
  (u : Site → Point 2) (γ : Site → ℝ) (label : ↥D → ι) (i : ι)

theorem law_integral {F : Affine.Sample D → ℝ} (h : Integrable F (Affine.law ν D)) :
    (∫ x, F x ∂Affine.law ν D) =
      ∫ σ, ∫ w, F (readPattern (Affine.stencil D) σ, w) ∂noise D ∂ν.val.toMeasure := by
  rw [Affine.integral_state ν D (fun ω => ∫ w, F (ω,w) ∂noise D)]
  exact integral_finiteLaw_prod (Affine.prior_nonneg ν D) (Affine.prior_total ν D) h

theorem reveal_mean :
    (∫ x, Affine.increment ν D b u γ label i x ∂Affine.law ν D) =
      ∫ σ, Affine.uncentered ν D b u γ label i σ ∂ν.val.toMeasure := by
  rw [law_integral ν D ((Affine.increment_lp _ _ _ _ _ _ _).integrable (by norm_num))]
  exact integral_congr_ae (.of_forall (Affine.increment_integral ν D b u γ label i))

theorem covariance_integral {F : Affine.Sample D → ℝ} (hf : MemLp F 2 (Affine.law ν D)) :
    covariance (Affine.increment ν D b u γ label i) F (Affine.law ν D) =
      ∫ σ, ∫ w, fluctuation ν D b u γ label i σ w *
        F (readPattern (Affine.stencil D) σ, w) ∂noise D ∂ν.val.toMeasure := by
  let c := ∫ σ, Affine.uncentered ν D b u γ label i σ ∂ν.val.toMeasure
  have hi := Affine.increment_lp ν D b u γ label i
  have h : Integrable (fun x => (Affine.increment ν D b u γ label i x - c) * F x)
      (Affine.law ν D) := (hi.sub (memLp_const c)).integrable_mul hf
  refine Eq.trans ?_ (law_integral ν D h)
  rw [covariance_eq_sub hi hf, reveal_mean]
  simp only [sub_mul]
  have hiF : Integrable (fun x => Affine.increment ν D b u γ label i x * F x) (Affine.law ν D) :=
    hi.integrable_mul hf
  rw [integral_sub hiF ((hf.integrable (by norm_num)).const_mul c), integral_const_mul]
  rfl

def observed (v : Fin m → Site → ℝ) (σ : SpinConfiguration) (w : Noise D) :=
  polynomial (fun j => detector D b (v j)) Finset.univ (w.1 + Affine.rawSignal D b σ)

theorem observed_l2 (v : Fin m → Site → ℝ) (σ : SpinConfiguration) :
    MemLp (observed D b v σ) 2 (noise D) :=
  ((polynomial_wick (fun j => detector D b (v j)) Finset.univ).l2
    (Affine.rawSignal D b σ)).comp_measurePreserving measurePreserving_fst

theorem grid_pairing (s : ℕ) (o : Site) (z : ℝ → NormalizationFactor) (a : ℝ)
    (f : Fin m → RealTest) (j : Affine.Label D s o) (U : Variation) :
    (experiment ν D s o z a f).pairing ν j U =
      ∫ σ, ∫ w, fluctuation ν D (Affine.strength ν s) U.1 U.2 (Affine.label D s o) j σ w *
        observed D (Affine.strength ν s) (fun k => meshWeight z a (f k)) σ w
        ∂noise D ∂ν.val.toMeasure := by
  have hw := polynomial_wick (fun k => probe D (Affine.strength ν s) z a (f k)) Finset.univ
  have hf : MemLp ((experiment ν D s o z a f).F ∘ Affine.Y D (Affine.strength ν s) (Affine.label D s o) Finset.univ) 2 (Affine.law ν D) :=
    (Local.memLp_report (Affine.prior ν D) (Affine.signal D (Affine.strength ν s))
      (Affine.prior_nonneg ν D) (Affine.prior_total ν D) (experiment ν D s o z a f).F hw.cont.measurable
      (fun _ => hw.l2 _)).comp_measurePreserving (Affine.full_preserving ν D (Affine.strength ν s) (Affine.label D s o))
  refine (covariance_integral ν D (Affine.strength ν s) U.1 U.2 (Affine.label D s o) j hf).trans ?_
  apply integral_congr_ae
  refine .of_forall fun σ => integral_congr_ae (.of_forall fun w => ?_)
  change _ * (experiment ν D s o z a f).F (Affine.Y D (Affine.strength ν s) (Affine.label D s o) Finset.univ (readPattern (Affine.stencil D) σ, w)) = _
  rw [Affine.Y_full]
  simp only [Affine.signal_read]
  rfl

end StressTensor.Ward
end

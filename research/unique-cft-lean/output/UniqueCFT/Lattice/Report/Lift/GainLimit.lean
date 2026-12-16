module

public import UniqueCFT.Lattice.Report.Lift.Encoded
public import UniqueCFT.Lattice.Report.Lift.FiniteBack

/-! Mixed convergence transfers the measured gain. The uniform
microscopic floor makes every limiting cylinder probability positive.
This also handles a block on which the magnetic test vanishes,
because in that case every finite second moment is exactly zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open Filter MeasureTheory QFTModel.Ising3D Response.Block
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s : ℕ → ℕ} {W : ∀ k, Allowed P (s k)} {μ : FieldLaw} {K : Kernel P.menu.A}
    {n : ℕ}

theorem product_mass_eq {A : Type} [Fintype A] (K : Kernel A) (a : A) (x : Table n A)
    (X : TemperedField) :
    (product K n X).mass x = record K (Seam.cell n 0) (Update.fill _ a x) X := by
  unfold record
  rw [← Finset.prod_coe_sort]
  change (∏ j : Index n, (K (Coupling.shift (latticePoint 1 j.val) X)).mass (x j)) = _
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Update.fill,dite_eq_left j.property]

namespace Mixed

variable (hm : Mixed s W μ K)
include hm

theorem prior_positive (a : P.menu.A) (J : Finset Site) (x : ↥J → P.menu.A) :
    0 < priorMass μ K a J x :=
  (pow_pos (half_pos P.menu.pos) _).trans_le (hm.mass_lower J (Update.fill J a x))

theorem product_integrable (x : Table n P.menu.A) :
    Integrable (fun X => (product K n X).mass x) μ.toMeasure := by
  obtain ⟨a⟩ := (K 0).nonempty
  by_contra hn
  apply (hm.prior_positive a (Seam.cell n 0) x).ne'
  simp_rw [product_mass_eq K a] at hn
  exact integral_undef hn

theorem product_mean (a : P.menu.A) (f : Table n P.menu.A → ℝ) :
    (∫ X, (product K n X).mean f ∂μ.toMeasure) =
      ∑ x, priorMass μ K a (Seam.cell n 0) x * f x := by
  unfold Law.mean
  rw [integral_finsetSum _ (fun x _ => (hm.product_integrable x).mul_const (f x))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_mul_const]
  simp_rw [product_mass_eq K a]
  rfl

theorem mean_limit (f : Table n P.menu.A → ℝ) :
    Tendsto (fun k => ((entries (W k).copies n).law ν.val).mean f) atTop
      (𝓝 (∫ X, (product K n X).mean f ∂μ.toMeasure)) := by
  obtain ⟨a⟩ := (K 0).nonempty
  rw [hm.product_mean a]
  exact tendsto_finsetSum _ fun x _ => (hm.prior a _ x).mul_const (f x)

theorem second_limit (n : ℕ) :
    Tendsto (fun k => (W k).second n) atTop
      (𝓝 (∫ X, (product K n X).mean (fun x => (U n p.test P.menu.mark x)^2) ∂μ.toMeasure)) :=
  hm.mean_limit _

theorem second_positive (hx : ∃ x, U n p.test P.menu.mark x ≠ 0) :
    0 < ∫ X, (product K n X).mean (fun x => (U n p.test P.menu.mark x)^2) ∂μ.toMeasure := by
  obtain ⟨a⟩ := (K 0).nonempty
  obtain ⟨x,hx⟩ := hx
  rw [hm.product_mean a]
  refine Finset.sum_pos' (fun y _ => mul_nonneg (hm.prior_positive _ _ _).le (sq_nonneg _))
    ⟨x,Finset.mem_univ x,mul_pos (hm.prior_positive _ _ _) (sq_pos_of_ne_zero hx)⟩

theorem gain_limit (n : ℕ) :
    Tendsto (fun k => (W k).secondGain n) atTop (𝓝 (gain p μ n P.menu.mark K)) := by
  by_cases hx : ∃ x, U n p.test P.menu.mark x ≠ 0
  · exact (hm.second_limit n).sqrt.inv₀ (Real.sqrt_pos.mpr (hm.second_positive hx)).ne'
  push Not at hx
  simp only [Allowed.secondGain,Allowed.second,gain,hx,zero_pow (by decide : 2 ≠ 0),
    Law.mean_const,integral_zero]
  exact tendsto_const_nhds

end Mixed
end UniqueCFT.Report.Lift
end

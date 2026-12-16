module

public import UniqueCFT.Lattice.Report.Null.Law
public import UniqueCFT.Lattice.Report.Null.Separate

/-! Continuous readings have identical everywhere conditional means
when their finite exterior pairings agree. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory Instrument Filter QFTModel.Ising3D
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s : ℕ} (W : Allowed P s) (a : P.menu.A) {S O : Finset Site}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {f g : (Site → P.menu.A) → ℝ}

theorem test (hf : Continuous f) (hg : Continuous g)
    (h : ∀ O : Finset Site, Disjoint O S → ∀ u : (Site → P.menu.A) → ℝ, Reads O u →
      (∫ x, u x * f x ∂table W.copies ν.val) = ∫ x, u x * g x ∂table W.copies ν.val) :
    resample W.conditional a S f = resample W.conditional a S g :=
  Measure.eq_of_ae_eq ((project_ae W a S hf).trans
    ((separate (Outside.cube S) (integrable W hf) (integrable W hg) h).trans
      (project_ae W a S hg).symm))
    (project_continuous W a S hf) (project_continuous W a S hg)

omit [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A] in
theorem exterior_fixed (h : ∀ x y, (∀ i, i ∉ S → x i = y i) → f x = f y) :
    resample W.conditional a S f = f := by
  funext x
  rw [resample_apply]
  have he : (fun z => f (overwrite S x z)) = fun _ => f x :=
    funext fun _ => h _ _ (fun i hi => by simp [overwrite,hi])
  rw [he,Law.mean_const]

end UniqueCFT.Report.Null
end

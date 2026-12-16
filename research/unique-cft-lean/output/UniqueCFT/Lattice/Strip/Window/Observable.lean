module

public import UniqueCFT.Lattice.Strip.Window.VisibleRatio
public import UniqueCFT.Lattice.Strip.Window.Radial
public import UniqueCFT.Lattice.Transfer.Kernel

/-! The joint likelihood on the actual realization has a version
measurable in the time-zero field. A common two-variable kernel is
evaluated at the two projections of one field sample. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Transfer Coupling

namespace Likelihood

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {A B S L R F : ℕ → Finset PlaneSite}
    {r : UniqueCFT.Transfer.Realization ν p a μ}

/-- Information in the limiting time-zero field on the common sampling space. -/
@[instance_reducible] def planeMeas : MeasurableSpace Coupling.Space := globalGerm.comap Prod.fst

theorem planeMeas_le : planeMeas ≤ (inferInstance : MeasurableSpace Coupling.Space) :=
  (MeasurableSpace.comap_mono (localGerm_le Set.univ)).trans measurable_fst.comap_le

theorem measurable_fst_germ (U : Set ℂ) :
    @Measurable Coupling.Space TemperedField planeMeas (localGerm U) Prod.fst :=
  Measurable.of_comap_le (MeasurableSpace.comap_mono (localGerm_le_globalGerm U))

theorem observable_kernel (g : RadialGap a (lifted A) (lifted B))
    (hA : Traced r A) (hB : Traced r B) :
    VisibleKernel (planeLaw ν) (law μ) planeMeas (sample r) A B := by
  obtain ⟨U, hU⟩ := hA
  obtain ⟨V, hV⟩ := hB
  obtain ⟨_, K, v, _, hK, hv, hv'⟩ := r.kernels g hU hV
  obtain ⟨G, hm, he, _⟩ := r.common_version g hU hV hK.strong hv
  have ht : TendstoInMeasure (law μ)
      (fun n x => kernel (planeLaw ν) (A n) (B n) (sample r n x)) atTop v :=
    hv'.congr_left fun n => .of_forall fun x =>
      (kernel_planeRead ν (A n) (B n) (r.spin n x)).symm
  obtain ⟨c, _⟩ := r.sensors g
  obtain ⟨C, hC, hb⟩ := eventual_kernel_bounds ν c
  have ha := limit_bounds ht (hb.mono fun n hn x => hn (sample r n x))
  refine ⟨_, hm.comp ((measurable_fst_germ U).prodMk (measurable_fst_germ V)),
    ht.congr_right he, ?_⟩
  filter_upwards [ha, he] with x hx hz
  exact hz ▸ pos_of_mul_pos_right (zero_lt_one.trans_le hx.1) (zero_le_one.trans hC)

theorem observable_four
    (g : RadialGap a (lifted (fun n => S n ∪ L n)) (lifted (fun n => R n ∪ F n)))
    (hu : Traced r (fun n => S n ∪ L n)) (hl : Traced r L)
    (hr : Traced r R) (hv : Traced r (fun n => R n ∪ F n)) :
    VisibleRatio (planeLaw ν) (law μ) planeMeas (sample r) S (fun n => L n ∪ R n) F := by
  have h₁ (n) : L n ⊆ S n ∪ L n := Finset.subset_union_right
  have h₂ (n) : R n ⊆ R n ∪ F n := Finset.subset_union_left
  exact visible_four (positive_planeLaw ν) (fun n => (sample_law r n).measurable)
    (observable_kernel g hu hv)
    (observable_kernel (restrict_gap g h₁ h₂) hl hr)
    (observable_kernel (restrict_gap g (fun _ => Finset.Subset.refl _) h₂) hu hr)
    (observable_kernel (restrict_gap g h₁ (fun _ => Finset.Subset.refl _)) hl hv)

end Likelihood

end UniqueCFT.StripWindow
end

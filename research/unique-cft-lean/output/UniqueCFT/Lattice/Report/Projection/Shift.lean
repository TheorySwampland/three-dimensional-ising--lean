module

public import UniqueCFT.Lattice.Report.Projection.Posterior
public import UniqueCFT.Field.Coupling.ShiftLp
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Abel

/-! Magnetic translations and relabeling of the full report commute
with the conditional expectation. This uses cofinality of shifted
finite observations, with no separate boundary convention. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTInfra.Foundation MeasureTheory Filter Coupling Lift
open ConstructiveQFT.Model.Ising3D.ScalingLimit (eventually_subset_box)
open scoped Classical Topology

variable {A : Type} [Fintype A] {K : Kernel A} {μ : FieldLaw} {V : Set (Point 2)}
    {R B : ℝ} {u : Lp ℝ 2 μ.toMeasure}
    {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}

def move (i : Site) (S : Finset Site) := S.image (i + ·)

theorem move_cofinal (i : Site) (m : ℕ) :
    ∀ᶠ n in atTop, box m ⊆ move i (box n) := by
  filter_upwards [eventually_subset_box (move (-i) (box m))] with n hn j hj
  exact Finset.mem_image.mpr ⟨-i+j,hn (Finset.mem_image_of_mem _ hj),add_neg_cancel_left _ _⟩

theorem shift_sum (i j : Site) (X : TemperedField) :
    Coupling.shift (latticePoint 1 (i+j)) X =
      Coupling.shift (latticePoint 1 j) (Coupling.shift (latticePoint 1 i) X) := by
  ext f
  rw [shift_apply,shift_apply,shift_apply]
  apply congrArg X
  apply SchwartzMap.ext
  intro z
  simp only [SchwartzMap.compSubConstCLM_apply]
  have he : latticePoint 1 (i+j) = latticePoint 1 i + latticePoint 1 j := by
    ext k
    simp [latticePoint]
  rw [he,sub_add_eq_sub_sub]

theorem record_move (K : Kernel A) (S : Finset Site) (x : Site → A) (i : Site)
    (X : TemperedField) :
    Lift.record K (move i S) x X =
      Lift.record K S (shift i x) (Coupling.shift (latticePoint 1 i) X) := by
  rw [Lift.record,move,Finset.prod_image (fun _ _ _ _ h => add_left_cancel h),Lift.record]
  exact Finset.prod_congr rfl fun j _ => by rw [shift_sum,shift]

theorem integral_shift (hμ : IsSubsequentialScalingLimit ν p a μ)
    (d : Point 2) {g : TemperedField → ℝ} (hg : AEStronglyMeasurable g μ.toMeasure) :
    (∫ X, g (Coupling.shift d X) ∂μ.toMeasure) = ∫ X, g X ∂μ.toMeasure := by
  have hp := shift_preserving hμ d
  have hh := integral_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ hg)
  rw [hp.map_eq] at hh
  exact hh.symm

theorem mean_move (hμ : IsSubsequentialScalingLimit ν p a μ) (hL : Local K R)
    (S : Finset Site) (x : Site → A) (i : Site) (u : Lp ℝ 2 μ.toMeasure) :
    mean μ K (move i S) x (shiftLp hμ (latticePoint 1 i) u) = mean μ K S (shift i x) u := by
  have hr := (bounded_record hL μ S (shift i x)).measurable
  have hp := shift_preserving hμ (latticePoint 1 i)
  rw [mean,mean,mass,mass]
  congr 1
  · rw [← integral_shift hμ (latticePoint 1 i)
      (g := fun X => u X * Lift.record K S (shift i x) X) (Lp.aestronglyMeasurable u |>.mul hr)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_compMeasurePreserving u hp] with X hX
    rw [record_move]
    exact congrArg (· * _) hX
  rw [← integral_shift hμ (latticePoint 1 i) hr]
  exact integral_congr_ae (.of_forall (record_move K S x i))

theorem posterior_shift (hμ : IsSubsequentialScalingLimit ν p a μ) (hL : Local K R)
    (h : ∀ U, Bornology.IsBounded U → ∃ B, Uniform μ K U B)
    (hV : Bornology.IsBounded V) (hu : u ∈ lpMeas ℝ ℝ (localField V) 2 μ.toMeasure) (i : Site) :
    posterior μ K (shiftLp hμ (latticePoint 1 i) u) = posterior μ K u ∘ shift i := by
  have hU : Bornology.IsBounded ((fun x => x + latticePoint 1 i) '' V) := by
    obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.mp hV
    refine isBounded_iff_forall_norm_le.mpr ⟨B + ‖latticePoint 1 i‖,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (norm_add_le _ _).trans (add_le_add_left (hB _ hx) _)
  obtain ⟨_,hV'⟩ := h V hV
  obtain ⟨_,hU'⟩ := h _ hU
  funext x
  refine tendsto_nhds_unique
    (hU'.cofinal (shiftLp_local hμ _ hu) (O := fun n => move i (box n)) (move_cofinal i) x) ?_
  exact (hV'.limit hu (shift i x)).congr fun n => (mean_move hμ hL (box n) x i u).symm

end UniqueCFT.Report.Projection
end

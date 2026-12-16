module

public import UniqueCFT.Conformal.Radial.ProductScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Continuity of the finite-point scalar correlation. Near a fixed
separated configuration, all insertion radii can be kept constant.
The pointwise bounds on the remaining insertions then suffice for
one-coordinate replacement in L². -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open MeasureTheory Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace Topology

variable {μ : FieldLaw} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem integralProduct_one_le {f g : ι → Ambient μ} (i : ι)
    {C : ι → ℝ} (hc : ∀ j, 0 ≤ C j) (hf : ∀ j, ∀ᵐ ω ∂μ.toMeasure, |f j ω| ≤ C j)
    (hh : ∀ j, i ≠ j → f j = g j) :
    ‖integralProduct f - integralProduct g‖ ≤ ‖f i - g i‖ * ∏ j ∈ Finset.univ.erase i, C j := by
  obtain ⟨z,hz,_⟩ := bounded_product (Finset.univ.erase i) f fun j => ⟨_,hf j⟩
  have hg : z =ᵐ[μ.toMeasure] (fun ω => ∏ j ∈ Finset.univ.erase i, g j ω) :=
    hz.trans (Eventually.of_forall fun ω =>
      Finset.prod_congr rfl fun j hj => by rw [hh j (Finset.mem_erase.mp hj).1.symm])
  have hu : 0 ≤ ∏ j ∈ Finset.univ.erase i, C j := Finset.prod_nonneg fun _ _ => hc _
  have hv : ∀ᵐ ω ∂μ.toMeasure, ‖z ω‖ ≤ ∏ j ∈ Finset.univ.erase i, C j := by
    filter_upwards [hz,bounded_product_bound (Finset.univ.erase i) f C hf] with ω he h
    rw [Real.norm_eq_abs,he]
    exact h
  have hb : ‖z‖ ≤ ∏ j ∈ Finset.univ.erase i, C j := by
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hu hv
  rw [integralProduct_erase i hz,integralProduct_erase i hg,← inner_sub_left]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

theorem integralProduct_continuous {X : Type*} [TopologicalSpace X]
    {f : X → ι → Ambient μ} (hf : ∀ i, Continuous (fun z => f z i))
    (hb : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ∀ᵐ ω ∂μ.toMeasure, |f z i ω| ≤ C) :
    Continuous (fun z => integralProduct (f z)) := by
  choose C hc hu using hb
  apply continuous_iff_continuousAt.mpr
  intro x
  let mix := fun (s : Finset ι) (z : X) (i : ι) => if i ∈ s then f z i else f x i
  have ht (s : Finset ι) :
      Tendsto (fun z => integralProduct (mix s z)) (𝓝 x) (𝓝 (integralProduct (f x))) := by
    induction s using Finset.induction_on with
    | empty => simp [mix]
    | @insert i s hi ih =>
      have hl := (((hf i).tendsto x).sub_const (f x i)).norm.mul_const
        (∏ j ∈ Finset.univ.erase i, C j)
      rw [sub_self,norm_zero,zero_mul] at hl
      have hz : Tendsto (fun z => integralProduct (mix (insert i s) z) - integralProduct (mix s z))
          (𝓝 x) (𝓝 0) := by
        refine squeeze_zero_norm (fun z => ?_) hl
        have he (j : ι) : ∀ᵐ ω ∂μ.toMeasure, |mix (insert i s) z j ω| ≤ C j := by
          unfold mix
          split <;> exact hu _ _
        have hh : ∀ j, i ≠ j → mix (insert i s) z j = mix s z j :=
          fun j hj => by simp [mix,hj.symm]
        have hh' := integralProduct_one_le i hc he hh
        rw [show mix (insert i s) z i = f z i by simp [mix],
          show mix s z i = f x i by simp [mix,hi]] at hh'
        exact hh'
      simpa only [sub_add_cancel,zero_add] using hz.add ih
  change Tendsto (fun z => integralProduct (f z)) (𝓝 x) (𝓝 (integralProduct (f x)))
  simpa [mix] using ht Finset.univ

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {Δ : ℝ}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)

theorem primaryProduct_continuous (u : ι → scalarLevel hμ hcf) (r : ι → ℝ) :
    Continuous (fun x => primaryProduct hμ hcf x u r) := by
  refine integralProduct_continuous
    (f := fun x i => primaryState hμ hcf (Rigidity.Profile.place x i) (u i) (r i)) ?_ ?_
  · intro i
    exact (primaryState_continuous hμ hcf _ _).comp (Rigidity.Profile.continuous_place i)
  intro i
  obtain ⟨C,hC,h⟩ := primaryState_bound hμ hcf (u i) (r i)
  exact ⟨C,hC,fun _ => h _⟩

variable [Nontrivial ι]

theorem primaryValue_continuous (u : ι → scalarLevel hμ hcf) {x : Rigidity.Profile.Config ι}
    (hx : x ∈ (Rigidity.Profile.separation ι).region) :
    ContinuousAt (fun y => primaryValue hμ hcf y u) x := by
  let δ := Rigidity.Profile.separation ι
  have h : 0 < δ.val x := hx
  refine (primaryProduct_continuous hμ hcf u (fun _ => δ.val x/8)).continuousAt.congr ?_
  filter_upwards [(δ.continuous.tendsto x).eventually (lt_mem_nhds (half_lt_self h))]
    with y hy
  refine primaryProduct_eq hμ hcf u (show 0 < δ.val y from (half_pos h).trans hy) ?_
  intro i
  refine ⟨by positivity,fun j hij => ?_⟩
  exact le_trans (show 2*(δ.val x/8) ≤ δ.val y by linarith only [h,hy]) (radius_separation y i j hij)

end UniqueCFT.Radial
end

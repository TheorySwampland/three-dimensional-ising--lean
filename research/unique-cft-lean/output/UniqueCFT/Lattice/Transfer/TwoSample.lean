module

public import UniqueCFT.Lattice.Transfer.TwoCut
public import UniqueCFT.Lattice.Strip.Window.Single.Insertion

/-!
# Convergence of both plane inputs and the reflected residual
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Transfer

open MeasureTheory Filter Entropy Entropy.Transfer Mixing Record StripWindow
open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (reflectSite)
open scoped Classical Topology Matrix Matrix.Norms.L2Operator

variable {U E V : Finset PlaneSite} {T H A : Finset Site}
    {F G W : SpinConfiguration → ℝ} {w : ℕ → SpinConfiguration → ℝ}
    {φ : ℕ → ℕ}

theorem reflect_local (lf : SpinLocal T F) :
    SpinLocal (T.image (reflectSite 0)) (fun σ => F (reflectSpin σ)) :=
  fun _ _ he => lf _ _ fun _ hi => he _ (Finset.mem_image_of_mem _ hi)

theorem freeError_tendsto (ν : CriticalState) (lf : SpinLocal T F) (lg : SpinLocal H G) :
    Tendsto (fun n => freeError n F G) atTop (𝓝 (reflectedError ν F G)) := by
  let S := (T ∪ T.image (reflectSite 0)) ∪ H
  have hf := lf.mono (show T ⊆ S from Finset.subset_union_left.trans Finset.subset_union_left)
  have hf' := (reflect_local lf).mono (show T.image (reflectSite 0) ⊆ S from
    Finset.subset_union_right.trans Finset.subset_union_left)
  have hg := lg.mono (show H ⊆ S from Finset.subset_union_right)
  have hl : SpinLocal S (fun σ => (F σ - G σ) * (F (reflectSpin σ) - G σ)) := by
    intro σ τ he
    exact congrArg₂ (· * ·) (congrArg₂ (· - ·) (hf _ _ he) (hg _ _ he))
      (congrArg₂ (· - ·) (hf' _ _ he) (hg _ _ he))
  exact (tendsto_box_average ν hl).sqrt

theorem two_average_tendsto (ν : CriticalState) (hφ : Tendsto φ atTop atTop)
    (lf : SpinLocal T F) (lg : SpinLocal H G) (lw : SpinLocal A W)
    (hw : ∀ᶠ n in atTop, SpinLocal A (w n)) (ht : ∀ σ, Tendsto (fun n => w n σ) atTop (𝓝 (W σ))) :
    Tendsto (fun n => freeAverage (φ n)
      (fun σ => F σ * w n σ * G (reflectSpin σ))) atTop
      (𝓝 (∫ σ, F σ * W σ * G (reflectSpin σ) ∂ν.val.toMeasure)) := by
  exact moving_box_pair (S := T ∪ A) (f := fun n σ => F σ * w n σ) ν hφ
    ((lf.mono Finset.subset_union_left).mul (lw.mono Finset.subset_union_right))
    (hw.mono fun _ hn => (lf.mono Finset.subset_union_left).mul
      (hn.mono Finset.subset_union_right)) (fun σ => (ht σ).const_mul _) (reflect_local lg)

theorem planeTest_local (f : Pattern U → Pattern E → ℝ) :
    SpinLocal ((U ∪ E).image planeEmbed) (planeTest f) :=
  fun _ _ he => congrArg₂ f
    (funext fun i => he _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ i.prop)))
    (funext fun i => he _ (Finset.mem_image_of_mem _ (Finset.mem_union_right _ i.prop)))

theorem planeAction_local (ρ : ProbabilityMeasure (PlaneSite → Bool))
    (B : Matrix (Pattern U) (Pattern U) ℝ) (g : Pattern U → Pattern E → ℝ) :
    SpinLocal ((U ∪ E).image planeEmbed) (planeAction ρ E B g) := by
  intro σ τ he
  have ht : readPattern E (planeRead σ) = readPattern E (planeRead τ) :=
    funext fun i => he _ (Finset.mem_image_of_mem _ (Finset.mem_union_right _ i.prop))
  rw [planeAction, planeAction, ht]
  exact spinAction_local ρ _ _ σ τ he

theorem planeAction_pair_tendsto (ν : CriticalState) (hd : Disjoint U E)
    (B : Matrix (Pattern U) (Pattern U) ℝ) (f g : Pattern U → Pattern E → ℝ) :
    Tendsto (fun n => freeAverage n (fun σ =>
      planeTest f σ * planeAction (planeBoxLaw n) E B g σ)) atTop
      (𝓝 (∫ σ, planeTest f σ * planeAction (planeLaw ν) E B g σ ∂ν.val.toMeasure)) := by
  refine moving_box_average ν tendsto_id ((planeTest_local f).mul (planeAction_local _ B g))
    (.of_forall fun n => (planeTest_local f).mul (planeAction_local _ B g)) ?_
  intro σ
  exact (spinAction_tendsto ν hd (rightMatrix B g (readPattern E (planeRead σ))) σ).const_mul _

def inputTable (hs : U ⊆ V) (f : Pattern V → ℝ) (u : Pattern U) (e : Pattern (V \ U)) :=
  f ((Mutual.subsetSplit hs).symm (u,e))

theorem planeTest_input (hs : U ⊆ V) (f : Pattern V → ℝ) :
    planeTest (inputTable hs f) = planeFunction f := by
  funext σ
  exact congrArg f ((Mutual.subsetSplit hs).symm_apply_apply (readPattern V (planeRead σ)))

theorem planeAction_input (ν : CriticalState) (hs : U ⊆ V)
    (B : Matrix (Pattern U) (Pattern U) ℝ) (g : Pattern V → ℝ) :
    planeAction (planeLaw ν) (V \ U) B (inputTable hs g) = planeFunction (Single.act ν hs B g) := by
  funext σ
  let x := planeRead σ
  let t := readPattern (V \ U) x
  let u := readPattern U x
  have he : (Mutual.subsetSplit hs).symm (u,t) = readPattern V x :=
    (Mutual.subsetSplit hs).symm_apply_apply (readPattern V x)
  change vacuumAction (rightMatrix B (inputTable hs g) t)
    (fun i => pair (planeLaw ν) U (V \ U) i t) u =
      Single.act ν hs B g (readPattern V x)
  rw [← he, Single.act_split, vacuumAction, rightMatrix, ← Matrix.mulVec_mulVec]
  have hd : Matrix.diagonal (fun i => inputTable hs g i t) *ᵥ
      (fun i => Real.sqrt (pair (planeLaw ν) U (V \ U) i t)) =
      fun i => g ((Mutual.subsetSplit hs).symm (i,t)) * Single.vacuum ν hs i t := by
    funext i
    rw [Matrix.mulVec_diagonal, Single.vacuum_pair]
    rfl
  rw [hd, Single.vacuum_pair ν hs u]

end UniqueCFT.Transfer
end

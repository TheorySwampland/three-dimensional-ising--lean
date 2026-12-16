module

public import UniqueCFT.Lattice.Report.Null.Resampling.Delay
public import UniqueCFT.Lattice.Report.Null.DifferenceTest
import NonzeroQFT.AtlasUpperCubeGeometry

/-! The translated null space uses the same finite algebra and the
same resampling operators as the original one. The larger box
contains the translated smaller one after a fixed delay. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling

open QFTModel.Ising3D Instrument TensorProduct Radial
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Classical TensorProduct

variable {A Y H : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] [Fintype Y]
    (B : Base A) (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y)

theorem extended_shift_of_balance (i : Site)
    (h : ∀ {k m : ℕ}, latticeRadius i+k ≤ m → ∀ (x : Site → Y) (f : (Site → Y) → A),
      (∑ z, mass B w a q m x z *
        (∑ u, mass B w a q k (Projection.shift i (overwrite (box m) x z)) u *
          f (overwrite (box k) (Projection.shift i (overwrite (box m) x z)) u))) =
      ∑ z, mass B w a q m x z * f (Projection.shift i (overwrite (box m) x z))) :
    ∀ x ∈ extended B w a q, shiftA A Y i x ∈ extended B w a q := by
  intro f hf
  refine Rapid.kernel_translate (project_preserves B w a q) _ (shiftA_preserves A Y i)
    (latticeRadius i) ?_ hf
  intro k m he F
  apply eval_ext
  intro x
  simp only [project_apply,shiftA_eval]
  exact h he x (fun y => eval y F)

variable [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]

theorem extended_difference (hc : Compatible w a q) (i : Site)
    (h : realDifference (kernelAt w a (realPart B q)) i)
    (hs : ∀ x ∈ extended B w a q, shiftA A Y i x ∈ extended B w a q)
    {L : A ⊗[ℝ] ↥(localized Y) →ₗ[A] A ⊗[ℝ] H}
    (hl : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ x ∈ extended B w a q, L x = 0) :
    ∃ k : ℕ, ∀ f, L (((shiftA A Y i-1)^k) f) = 0 := by
  let _ := localTopology Y
  obtain ⟨σ,hσ,hr,_⟩ := extended_lift B w a q hc
  let T : Module.End ℝ ↥(localized Y) := shiftMap Y i - 1
  have he : T.baseChange A = shiftA A Y i - 1 := by
    rw [show T = shiftMap Y i - 1 from rfl,LinearMap.baseChange_sub,LinearMap.baseChange_one]
    rfl
  rw [←he]
  refine FiniteDifference.lift (N := kernelAt w a (realPart B q)) (B := B)
    h (difference_continuous Y i) ?_ ?_ hl hz
  · intro x hx
    let v := (1:A) ⊗ₜ[ℝ] (⟨x,hx⟩ : kernelAt w a (realPart B q))
    exact ⟨σ v,hr.symm ▸ LinearMap.mem_range_self _ _,hσ v⟩
  intro x hx
  rw [he,LinearMap.sub_apply,one_apply_eq_self]
  exact (extended B w a q).sub_mem (hs x hx) hx

end UniqueCFT.Report.Null.Resampling
end

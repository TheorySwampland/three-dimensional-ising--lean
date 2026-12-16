module

public import UniqueCFT.Lattice.Report.Arc.Susceptibility
public import UniqueCFT.Lattice.Report.Arc.Far.Absolute
public import UniqueCFT.Lattice.Report.Arc.Far.Control
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absolute summability against individual tests upgrades to a
uniform gauge estimate. The only continuity needed is that of the
original mean on the rapid space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null TensorProduct
open scoped TensorProduct Classical

variable {B Y : Type} [CommRing B] [Algebra ℝ B]
    {ℓ : Local B Y →ₗ[B] B} {V : Local B Y}

def pairRead (ℓ : Local B Y →ₗ[B] B) (l : B →ₗ[ℝ] ℝ) (c : B) (G : Local B Y) :
    ↥(localized Y) →ₗ[ℝ] ℝ :=
  l.comp ((ℓ.restrictScalars ℝ).comp
    (((prod B Y).flip G).restrictScalars ℝ |>.comp (TensorProduct.mk ℝ B ↥(localized Y) c)))

variable [FiniteDimensional ℝ B]

theorem pairRead_continuous (hℓ : MeanContinuous ℓ) (l : B →ₗ[ℝ] ℝ) (c : B) (G : Local B Y) :
    let _ := localTopology Y
    Continuous (pairRead ℓ l c G) := by
  intro _
  obtain ⟨p,C,hC,hh⟩ := read_control hℓ.scalar (markToMean l)
  let M := ∑ i, ‖(Module.finBasis ℝ B).coord i c‖
  have hm : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hg := total_nonneg p G
  refine WithSeminorms.continuous_real_rng (local_withSeminorms Y) (pairRead ℓ l c G)
    ⟨{p},⟨C*M*total p G,by positivity⟩,fun f => ?_⟩
  rw [Finset.sup_singleton]
  change l (ℓ (prod B Y (c ⊗ₜ[ℝ] f) G)) ≤ C*M*total p G*gauge p f
  have hf := hh (c ⊗ₜ[ℝ] f) G
  rw [markToMean_apply] at hf
  refine ((le_abs_self _).trans hf).trans_eq ?_
  have hu : total p (c ⊗ₜ[ℝ] f) = M * gauge p f := by
    simp only [total,M,coefficient_tmul,map_smul_eq_mul,Finset.sum_mul]
  rw [hu]
  ring

theorem susceptible_of_summable (hℓ : MeanContinuous ℓ)
    (hs : ∀ (J : Local B Y) (l : B →ₗ[ℝ] ℝ),
      Summable (fun i : Site => l (ℓ (prod B Y J (shiftA B Y i V))))) :
    Susceptible ℓ V := by
  intro l c
  let F := fun i : Site => pairRead ℓ l c (shiftA B Y i V)
  obtain ⟨p,C,_,hh⟩ := absolute_bound F
    (fun i => pairRead_continuous hℓ l c _) (fun f => hs (c ⊗ₜ[ℝ] f) l)
  exact ⟨p,C,fun f => ⟨hs _ _,hh f⟩⟩

end UniqueCFT.Report.Arc.Far
end

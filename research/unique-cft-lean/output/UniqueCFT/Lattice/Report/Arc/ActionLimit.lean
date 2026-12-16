module

public import UniqueCFT.Lattice.Report.Arc.Susceptibility
public import UniqueCFT.Lattice.Report.Arc.Taper
public import UniqueCFT.Lattice.Report.Arc.ReadLimit
import Mathlib.Analysis.Normed.Group.Tannery

/-! Absolute summability identifies the limit of the smooth radial
cutoffs. The susceptibility vanishes on constants for a centered
translation-invariant density. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type}

open Filter TensorProduct
open scoped Topology

variable {ℓ : Local B Y →ₗ[B] B} {V : Local B Y}

namespace Susceptible

variable {n : ℕ} (h : Susceptible ℓ V) (l : B →ₗ[ℝ] ℝ)

theorem taper_limit (hn : 2 ≤ n) (J : Local B Y) :
    Tendsto (fun j => l (ℓ (prod B Y J (insertions V (taper hn j 0)))))
      atTop (𝓝 (h.action l J)) := by
  let F := fun i : Site => l (ℓ (prod B Y J (shiftA B Y i V)))
  let G := fun j i => taper hn j 0 i * F i
  have hf : Summable (fun i => ‖F i‖) := (h.summable l J).norm
  have hg (j i) : ‖G j i‖ ≤ ‖F i‖ := by
    rw [Real.norm_eq_abs,Real.norm_eq_abs,show G j i = taper hn j 0 i * F i from rfl,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (taper_bound hn j _ i)
  have ht (i : Site) : Tendsto (fun j => G j i) atTop (𝓝 (F i)) := by
    simpa only [one_mul] using (Arc.taper_limit hn 0 i).mul_const (F i)
  refine (tendsto_tsum_of_dominated_convergence (f := G) hf ht (.of_forall hg)).congr
    fun j => ?_
  rw [tsum_eq_sum (s := (taper hn j 0).support) (fun i hi => ?_)]
  · simp only [prod_insertions,weigh,map_sum,LinearMap.map_smul_of_tower,map_smul,smul_eq_mul]
    rfl
  rw [show G j i = taper hn j 0 i * F i from rfl,Finsupp.notMem_support_iff.mp hi,zero_mul]

theorem on_unit [FiniteDimensional ℝ B]
    (hs : ∀ i J, ℓ (shiftA B Y i J) = ℓ J) (hv : ℓ V = 0) (c : B) :
    h.action l (c ⊗ₜ[ℝ] one Y) = 0 := by
  have he (J : Local B Y) : prod B Y (c ⊗ₜ[ℝ] one Y) J = c • J := by
    apply eval_ext
    intro x
    rw [eval_prod,eval_tmul,map_smul,smul_eq_mul]
    change ((1:ℝ) • c) * _ = _
    rw [one_smul]
  simp only [action_apply,he,map_smul,smul_eq_mul,hs,hv,mul_zero,map_zero,tsum_zero]

end Susceptible

theorem MeanContinuous.limit [FiniteDimensional ℝ B] (h : MeanContinuous ℓ)
    {F : ℕ → Local B Y}
    (hf : ∀ l : B →ₗ[ℝ] ℝ, ∀ p : ℕ,
      Tendsto (fun j => gauge p (coefficient l (F j))) atTop (𝓝 0))
    (l : B →ₗ[ℝ] ℝ) : Tendsto (fun j => l (ℓ (F j))) atTop (𝓝 0) := by
  simpa only [markToMean_apply] using read_limit h.scalar hf (markToMean l)

end UniqueCFT.Report.Arc
end

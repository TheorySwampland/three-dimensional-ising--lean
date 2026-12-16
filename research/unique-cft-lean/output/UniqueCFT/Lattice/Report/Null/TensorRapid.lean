module

public import UniqueCFT.Lattice.Report.Null.Rapid
public import UniqueCFT.Lattice.Report.Null.Coefficient

/-! Rapid sequences with finite algebra coefficients can be tested in
arbitrary real coordinates. Convergence in a single real basis then
suffices to obtain convergence in every coordinate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open TensorProduct
open scoped TensorProduct

variable {A S : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup S] [Module ℝ S]

theorem coefficient_smul (l : A →ₗ[ℝ] ℝ) (a : A) (x : A ⊗[ℝ] S) :
    coefficient l (a • x) = coefficient (l.comp (LinearMap.mulLeft ℝ a)) x := by
  induction x using TensorProduct.inductionOn with
  | tmul b s => rw [smul_tmul',smul_eq_mul,coefficient_tmul,coefficient_tmul]; rfl
  | add x y hx hy => rw [smul_add,map_add,map_add,hx,hy]

namespace Rapid

variable (F : Rapid ℝ S) (A : Type) [CommRing A] [Algebra ℝ A]

def components : Submodule A (ℕ → A ⊗[ℝ] S) where
  carrier := {u | ∀ l : A →ₗ[ℝ] ℝ, (fun k => coefficient l (u k)) ∈ F.sequences}
  zero_mem' := by
    intro l
    simp only [Pi.zero_apply,map_zero]
    exact F.sequences.zero_mem
  add_mem' := by
    intro u v hu hv l
    simp only [Pi.add_apply,map_add]
    exact F.sequences.add_mem (hu l) (hv l)
  smul_mem' := by
    intro a u hu l
    simp only [Pi.smul_apply,coefficient_smul]
    exact hu _

variable [FiniteDimensional ℝ A]

def tensor : Rapid A (A ⊗[ℝ] S) where
  sequences := F.components A
  separated x h := coefficient_ext x fun l => F.separated _ (h l)
  delayed x u hu := by
    intro l
    have he : (fun k => coefficient l (delay _ x u k)) =
        delay _ (coefficient l x) (fun k => coefficient l (u k)) := by
      funext k
      cases k <;> rfl
    rw [he]
    exact F.delayed _ _ (hu l)
  complete u hu := by
    let b := Module.finBasis ℝ A
    have hh (i) : (fun n => coefficient (b.coord i) (u (n+1)) -
        coefficient (b.coord i) (u n)) ∈ F.sequences := by
      simpa only [map_sub] using hu (b.coord i)
    choose x hx using fun i => F.complete (fun n => coefficient (b.coord i) (u n)) (hh i)
    refine ⟨∑ i, b i ⊗ₜ[ℝ] x i,?_⟩
    intro l
    have he : (fun n => coefficient l (u n - ∑ i, b i ⊗ₜ[ℝ] x i)) =
        ∑ i, l (b i) • (fun n => coefficient (b.coord i) (u n) - x i) := by
      funext n
      rw [map_sub]
      conv_lhs => lhs; rw [← reassemble b (u n)]
      simp only [map_sum,coefficient_tmul,Finset.sum_apply,Pi.smul_apply,smul_sub,
        Finset.sum_sub_distrib]
    rw [he]
    exact F.sequences.sum_mem fun i _ => F.sequences.smul_mem (l (b i)) (hx i)

theorem tensor_iff {u : ℕ → A ⊗[ℝ] S} : u ∈ (F.tensor A).sequences ↔
    ∀ l : A →ₗ[ℝ] ℝ, (fun k => coefficient l (u k)) ∈ F.sequences := Iff.rfl

end Rapid
end UniqueCFT.Report.Null
end

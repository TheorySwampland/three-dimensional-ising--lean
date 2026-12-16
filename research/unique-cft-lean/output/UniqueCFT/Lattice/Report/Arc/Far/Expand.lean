module

public import UniqueCFT.Lattice.Report.Null.Orthogonal

/-! A finite window of marked levels can be subtracted simultaneously.
The window may omit any modes already zero on the given vector. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open Null
open scoped Classical

variable {A E : Type} [CommRing A] [AddCommGroup E] [Module A E]
    {H : ℝ → Type} [∀ e, AddCommGroup (H e)] [∀ e, Module A (H e)]

theorem expand_orthogonal [Algebra ℝ A] {b : Base A} {F : Type} [AddCommGroup F]
    [Module A F] {D : ∀ e, Mode A E F (H e)} {R : Module.End A E} {N : Submodule A E}
    (P : ∀ e, System b (D e)) (m : ∀ e, Marker (P e))
    (hr : ∀ e, (P e).R = R) (hs : ∀ e, LinearMap.range (P e).σ = N)
    (hu : ∀ e f, e ≠ f → IsUnit ((D e).value - (D f).value)) :
    ∀ e f, e ≠ f → (m e).L.comp (m f).M = 0 :=
  fun e f he => (m e).disjoint (m f) (hu e f he) ((hr e).trans (hr f).symm)
    ((hs f).trans (hs e).symm).le

variable {L : ∀ e, E →ₗ[A] H e} {M : ∀ e, H e →ₗ[A] E}

theorem expand_remaining (hlm : ∀ e x, L e (M e x) = x)
    (ho : ∀ e f, e ≠ f → (L e).comp (M f) = 0) (V : E)
    {D S : Finset ℝ} (hz : ∀ e ∈ D, e ∉ S → L e V = 0) :
    ∀ e ∈ D, L e (V - ∑ f ∈ S, M f (L f V)) = 0 := by
  intro e he
  rw [map_sub,map_sum,sub_eq_zero]
  have hu (f : ℝ) (hne : f ≠ e) : L e (M f (L f V)) = 0 := by
    rw [← LinearMap.comp_apply,ho e f (Ne.symm hne),LinearMap.zero_apply]
  by_cases hs : e ∈ S
  · rw [Finset.sum_eq_single_of_mem e hs (fun f _ hf => hu f hf),hlm]
  rw [hz e he hs,Finset.sum_eq_zero (fun f hf => hu f (fun h => hs (h ▸ hf)))]

theorem expand_filter (hlm : ∀ e x, L e (M e x) = x)
    (ho : ∀ e f, e ≠ f → (L e).comp (M f) = 0) (V : E)
    {D : Finset ℝ} {d : ℝ} (hz : ∀ e ∈ D, e < d → L e V = 0) :
    ∀ e ∈ D, L e (V - ∑ f ∈ D.filter (d ≤ ·), M f (L f V)) = 0 :=
  expand_remaining hlm ho V fun e he hs =>
    hz e he (lt_of_not_ge fun h => hs (Finset.mem_filter.mpr ⟨he,h⟩))

end UniqueCFT.Report.Arc.Far
end

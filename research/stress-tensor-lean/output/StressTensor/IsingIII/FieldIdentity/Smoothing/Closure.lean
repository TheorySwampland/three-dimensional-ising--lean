module

public import StressTensor.IsingIII.FieldIdentity.Smoothing.Window
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # Approximation in a finite family of energy graphs

Integrate the entire list of energy coordinates in one finite product.
The closed subspace of approximable lists contains the integral, since
the quotient map commutes with the Bochner integral.
-/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.FieldIdentity

open Filter MeasureTheory UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain
open StressTensor.IsingIII.RealTime
open scoped InnerProductSpace Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {x : E}
    {n : ℕ} {P : Submodule ℂ E}

namespace Smoothing

/-- Restrict all coordinates to smooth vectors in the given subspace. -/
def coordinates (U : OneParameterUnitaryGroup E) (P : Submodule ℂ E) (n : ℕ) :
    ↥(P ⊓ Schur.smoothDomain U) →ₗ[ℂ] (Fin n → E) where
  toFun y i := (Band.shift U)^[i.val] y.val
  map_add' y z := funext fun i => Average.power_add
    (show SmoothVector U y.val from y.property.2) (show SmoothVector U z.val from z.property.2) i.val
  map_smul' c y := funext fun i => Average.power_smul
    (show SmoothVector U y.val from y.property.2) c i.val

private theorem integral_in_closure (S : Submodule ℂ (Fin n → E))
    {F : ℝ → Fin n → E} (hi : Integrable F) (hm : ∀ t, F t ∈ S) :
    (∫ t, F t) ∈ S.topologicalClosure := by
  let C := S.topologicalClosure.restrictScalars ℝ
  let : IsClosed (C : Set (Fin n → E)) := S.isClosed_topologicalClosure
  let Q := C.mkQL
  have hq (v : Fin n → E) : Q v = 0 ↔ v ∈ C := Submodule.Quotient.mk_eq_zero C
  have hz (s : ℝ) : Q (F s) = 0 := (hq _).mpr (S.le_topologicalClosure (hm s))
  apply (hq _).mp
  rw [← Q.integral_comp_comm hi]
  simp only [hz, integral_zero]

/-- Only times in the support of the window need to produce local vectors. -/
theorem window_mem (hx : SmoothVector U x) (n : ℕ) {f : ℝ → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) (hl : ∀ t ∈ tsupport f, U.U t x ∈ P) :
    (fun i : Fin n => (Band.shift U)^[i.val] (window U f 1 x)) ∈
      (coordinates U P n).range.topologicalClosure := by
  let F : ℝ → Fin n → E := fun t i => f t • U.U (1 * t) ((Band.shift U)^[i.val] x)
  have hi (i : Fin n) : Integrable (fun t => F t i) :=
    integrable_window U hf hc 1 _
  have he : (fun i : Fin n => (Band.shift U)^[i.val] (window U f 1 x)) = ∫ t, F t := by
    funext i
    rw [power_window_commute hx hf hc, eval_integral (f := F) hi i]
    rfl
  rw [he]
  refine integral_in_closure _ (integrable_pi_iff.mpr hi) fun t => ?_
  by_cases ht : f t = 0
  · have hz : F t = 0 := funext fun i => by simp [F, ht]
    rw [hz]
    exact Submodule.zero_mem _
  let v : ↥(P ⊓ Schur.smoothDomain U) :=
    ⟨U.U t x, hl t (subset_tsupport f ht), Average.time_smooth hx t⟩
  refine ⟨(f t : ℂ) • v, ?_⟩
  rw [map_smul]
  funext i
  change (f t : ℂ) • (Band.shift U)^[i.val] (U.U t x) = f t • U.U (1 * t) _
  rw [Complex.coe_smul, Average.power_time hx, one_mul]

/-- The finite graph of each smooth vector lies in the closure of the
graph of the local smooth subspace. Density is used only after smoothing. -/
theorem coordinates_mem {D : Set E} (hd : Dense D) (hs : ∀ y ∈ D, SmoothVector U y)
    (hl : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ y ∈ D, U.U t y ∈ P)
    (hx : SmoothVector U x) (n : ℕ) :
    (fun i : Fin n => (Band.shift U)^[i.val] x) ∈
      (coordinates U P n).range.topologicalClosure := by
  obtain ⟨δ, hδ, ht⟩ := hl
  have hclosed := (coordinates U P n).range.isClosed_topologicalClosure
  refine hclosed.mem_of_tendsto
    (f := fun k : ℕ => fun i : Fin n =>
      (Band.shift U)^[i.val] (window U (Average.kernel k) 1 x))
    (tendsto_pi_nhds.mpr fun i => power_kernel_tendsto hx i.val) ?_
  filter_upwards [Average.kernel_shrinks hδ] with k hk
  let G := fun y : E => fun i : Fin n =>
    (Band.shift U)^[i.val] (window U (Average.kernel k) 1 y)
  have hg : Continuous G := continuous_pi fun i =>
    continuous_power_window U (Average.kernel_smooth k) (Average.kernel_compact k)
      one_ne_zero i.val
  refine hd.induction (P := fun y => G y ∈ (coordinates U P n).range.topologicalClosure)
    ?_ (hclosed.preimage hg) x
  intro y hy
  exact window_mem (hs y hy) n (Average.kernel_smooth k).continuous (Average.kernel_compact k)
    fun t h => ht t (hk t h) y hy

end Smoothing

end StressTensor.IsingIII.FieldIdentity

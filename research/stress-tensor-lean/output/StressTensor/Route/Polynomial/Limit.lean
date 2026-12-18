module

public import StressTensor.Route.Basic
public import UniqueCFT.Lattice.Mixing.Test
import UniqueCFT.Lattice.Mirror.Limit

/-! Transfer finite-box comparisons to the original infinite critical law.
The two readings can overlap, and the zero index denotes the true
nearest-neighbor bond difference. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open Filter MeasureTheory QFTModel.Ising3D UniqueCFT.Mixing
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

def extend (R : ℕ) (σ : BoxConfig R) : SpinConfiguration :=
  fun x => if hx : x ∈ box R then σ ⟨x, hx⟩ else false

theorem extend_localSpin {R : ℕ} {x : Site} (hx : x ∈ box R) (σ : BoxConfig R) :
    spinValue (extend R σ) x = localSpin .free σ x := by
  simp only [spinValue, extend, localSpin, dite_eq_left hx]

variable {S T : Finset Site} {F H : SpinConfiguration → ℝ}

/-- Every local real observable has the asserted free thermodynamic limit. -/
theorem tendsto_box_local (ν : CriticalState) (hF : SpinLocal S F) :
    Tendsto (fun R : ℕ => boxExpectation R criticalBeta .free (fun σ => F (extend R σ)))
      atTop (𝓝 (∫ σ, F σ ∂ν.val.toMeasure)) := by
  refine (tendsto_box_average ν hF).congr fun R => ?_
  have he : (fun σ => F (extendSpin (box R) σ)) = fun σ => F (extend R σ) := by
    funext σ
    apply congrArg F
    funext x
    by_cases hx : x ∈ box R <;> simp [extendSpin, extend, hx]
  refine (average_eq_boxExpectation R (fun σ => F (extendSpin (box R) σ))).trans ?_
  exact congrArg (boxExpectation R criticalBeta .free) he

theorem tendsto_pair_local (ν : CriticalState) (hF : SpinLocal S F) (hH : SpinLocal T H) :
    Tendsto (fun R : ℕ => boxExpectation R criticalBeta .free
      (fun σ => F (extend R σ) * H (extend R σ))) atTop
      (𝓝 (∫ σ, F σ * H σ ∂ν.val.toMeasure)) :=
  tendsto_box_local ν (S := S ∪ T) (F := fun σ => F σ * H σ)
    ((hF.mono Finset.subset_union_left).mul (hH.mono Finset.subset_union_right))

def J_sites (h : ℕ) (x : Site) : Finset Site :=
  let k : ℤ := if h = 0 then 1 else (h : ℤ)
  {x, x + Pi.single 0 k, x - Pi.single 0 k, x + Pi.single 1 k, x - Pi.single 1 k}

theorem J_local (h : ℕ) (x : Site) : SpinLocal (J_sites h x) (J h x) := by
  intro σ τ he
  have hs (v : Site) (hv : v ∈ J_sites h x) : spinValue σ v = spinValue τ v := by
    rw [spinValue, spinValue, he v hv]
  by_cases hz : h = 0
  · simp only [J, hz, ite_true, bondDifference, bond]
    rw [hs x (by simp [J_sites]), hs (x + Pi.single 0 1) (by simp [J_sites, hz]),
      hs (x - Pi.single 0 1) (by simp [J_sites, hz]),
      hs (x + Pi.single 1 1) (by simp [J_sites, hz]),
      hs (x - Pi.single 1 1) (by simp [J_sites, hz])]
  simp only [J, ite_eq_right hz]
  refine congrArg₂ (· - ·) (congrArg₂ (· * ·) ?_ ?_) (congrArg₂ (· * ·) ?_ ?_)
  all_goals apply hs; simp [J_sites, hz]

theorem tendsto_J_pair (ν : CriticalState) (h k : ℕ) (x y : Site) :
    Tendsto (fun R : ℕ => boxExpectation R criticalBeta .free
      (fun σ => J h x (extend R σ) * J k y (extend R σ))) atTop
      (𝓝 (∫ σ, J h x σ * J k y σ ∂ν.val.toMeasure)) :=
  tendsto_pair_local ν (J_local h x) (J_local k y)

end StressTensor.Route
end

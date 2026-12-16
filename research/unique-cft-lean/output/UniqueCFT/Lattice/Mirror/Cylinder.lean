module

public import UniqueCFT.Lattice.Mirror.Limit
public import UniqueCFT.Lattice.Mirror.Cover.Surface

/-! Locality and parity of cylinder readings restricted to finite boxes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open Filter MeasureTheory IsingI.Harnack

/-- A cylinder test evaluated on finite spins by extension off the box. -/
def restrictSpin (N : ℕ) (F : SpinConfiguration → ℝ) (σ : BoxConfig N) :=
  F (extendSpin (box N) σ)

variable {S T : Finset Site} {F H : SpinConfiguration → ℝ}
    {N : ℕ} {r : ℕ} {o : Site}

theorem SpinLocal.restrictSpin (hF : SpinLocal S F) {T : Finset ↥(box N)}
    (ht : ∀ x : ↥(box N), x.val ∈ S → x ∈ T) :
    SpinLocal T (Mixing.restrictSpin N F) := by
  intro σ τ he
  apply hF
  intro x hx
  by_cases hv : x ∈ box N
  · simp only [extendSpin, dite_eq_left hv]
    exact he ⟨x, hv⟩ (ht ⟨x, hv⟩ hx)
  · simp [extendSpin, hv]

theorem SpinLocal.restrict_inside (hF : SpinLocal S F)
    (hs : ∀ x ∈ S, latticeRadius (x - o) ≤ r) (N : ℕ) :
    SpinLocal (Mixing.inside (box N) o r) (Mixing.restrictSpin N F) :=
  hF.restrictSpin fun _ hx => Mixing.mem_inside.mpr (hs _ hx)

theorem SpinLocal.restrict_outside (hF : SpinLocal S F)
    (hs : ∀ x ∈ S, r ≤ latticeRadius (x - o)) (N : ℕ) :
    SpinLocal (outside (box N) o r) (Mixing.restrictSpin N F) :=
  hF.restrictSpin fun _ hx => mem_outside.mpr (hs _ hx)

/-- Off-box spins are irrelevant to parity once the test is contained
in the ambient box. -/
theorem SpinLocal.restrict_even (hF : SpinLocal S F) (hs : S ⊆ box N)
    (he : ∀ σ, F (fun x => !(σ x)) = F σ) (σ : BoxConfig N) :
    Mixing.restrictSpin N F (fun x => !(σ x)) = Mixing.restrictSpin N F σ := by
  refine Eq.trans ?_ (he (extendSpin (box N) σ))
  apply hF
  exact fun _ hx => by simp [extendSpin, hs hx]

theorem integral_covariance_le_of_eventually (ν : CriticalState) (hF : SpinLocal S F)
    (hH : SpinLocal T H) {C : ℝ}
    (h : ∀ᶠ N : ℕ in atTop,
      let J := coupling (graph (box N))
      let f := restrictSpin N F
      let g := restrictSpin N H
      |DSS.average J 0 (fun σ => f σ * g σ) - DSS.average J 0 f * DSS.average J 0 g| ≤
        C * DSS.average J 0 (fun σ => |f σ|) * DSS.average J 0 (fun σ => |g σ|)) :
    |(∫ σ, F σ * H σ ∂ν.val.toMeasure) -
      (∫ σ, F σ ∂ν.val.toMeasure) * (∫ σ, H σ ∂ν.val.toMeasure)| ≤
      C * (∫ σ, |F σ| ∂ν.val.toMeasure) * (∫ σ, |H σ| ∂ν.val.toMeasure) :=
  le_of_tendsto_of_tendsto ((tendsto_box_pair ν hF hH).sub
    ((tendsto_box_average ν hF).mul (tendsto_box_average ν hH))).abs
    (((tendsto_box_average ν hF.abs).const_mul C).mul (tendsto_box_average ν hH.abs)) h

theorem integral_product_le_of_eventually (ν : CriticalState) (hF : SpinLocal S F)
    (hH : SpinLocal T H) {C : ℝ}
    (h : ∀ᶠ N : ℕ in atTop,
      let J := coupling (graph (box N))
      let f := restrictSpin N F
      let g := restrictSpin N H
      |DSS.average J 0 (fun σ => f σ * g σ)| ≤
        C * DSS.average J 0 (fun σ => |f σ|) * DSS.average J 0 (fun σ => |g σ|)) :
    |∫ σ, F σ * H σ ∂ν.val.toMeasure| ≤
      C * (∫ σ, |F σ| ∂ν.val.toMeasure) * (∫ σ, |H σ| ∂ν.val.toMeasure) :=
  le_of_tendsto_of_tendsto (tendsto_box_pair ν hF hH).abs
    (((tendsto_box_average ν hF.abs).const_mul C).mul (tendsto_box_average ν hH.abs)) h

end UniqueCFT.Mixing
end

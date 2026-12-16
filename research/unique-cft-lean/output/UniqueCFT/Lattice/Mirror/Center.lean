module

public import UniqueCFT.Lattice.Mirror.Translate
public import UniqueCFT.Lattice.Mixing.DoubleMirror

/-! Transfer a reflection through an arbitrary site to a reflection
through the origin without changing any local expectation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open MeasureTheory Filter

/-- A coordinate site reflection with its mirror passing through `o`. -/
def siteReflection (o : Site) (i : Fin 3) (x : Site) := reflectSite i (x - o) + o

/-- Move the center of the first reading to the origin. -/
def centered (o : Site) (F : SpinConfiguration → ℝ) := shiftReading (-o) F

variable {S T : Finset Site} {F H : SpinConfiguration → ℝ} {i : Fin 3}
    {o p : Site} {r : ℕ}

theorem SpinLocal.centered (hf : SpinLocal S F) (o : Site) :
    SpinLocal (translate (-o) S) (Mixing.centered o F) := hf.shift (-o)

theorem centered_even (o : Site) (h : ∀ σ, F (fun x => !(σ x)) = F σ)
    (σ : SpinConfiguration) :
    centered o F (fun x => !(σ x)) = centered o F σ := h _

theorem centered_odd (h : ∀ σ, F (σ ∘ siteReflection o i) = -F σ)
    (σ : SpinConfiguration) :
    centered o F (σ ∘ reflectSite i) = -centered o F σ := by
  refine Eq.trans ?_ (h (fun x => σ (x + -o)))
  apply congrArg F
  funext x
  simp [siteReflection, sub_eq_add_neg]

/-- The off-box extension by a constant commutes with a site reflection
through the origin on every box, including boxes smaller than the support. -/
theorem restrict_odd (h : ∀ σ, F (σ ∘ reflectSite i) = -F σ) (N : ℕ) (σ : BoxConfig N) :
    restrictSpin N F (σ ∘ (foldedBox N i).flip) = -restrictSpin N F σ := by
  refine Eq.trans ?_ (h (extendSpin (box N) σ))
  apply congrArg F
  funext x
  have hv := reflectSite_mem_box_iff i N x
  by_cases hx : x ∈ box N
  · simp only [extendSpin, dite_eq_left hx, Function.comp_apply, dite_eq_left (hv.mpr hx)]
    rfl
  · simp [extendSpin, hx, hv]

theorem centered_inside (h : ∀ x ∈ S, latticeRadius (x - o) ≤ r) :
    ∀ x ∈ translate (-o) S, latticeRadius (x - 0) ≤ r := by
  intro x hx
  have he := h _ (mem_translate.mp hx)
  simpa using he

theorem centered_outside (h : ∀ x ∈ S, r ≤ latticeRadius (x - o)) :
    ∀ x ∈ translate (-o) S, r ≤ latticeRadius (x - 0) := by
  intro x hx
  have he := h _ (mem_translate.mp hx)
  simpa using he

theorem centered_second (o : Site) (h : ∀ x ∈ S, latticeRadius (x - p) ≤ r) :
    ∀ x ∈ translate (-o) S, latticeRadius (x - (p - o)) ≤ r := by
  intro x hx
  have he := h _ (mem_translate.mp hx)
  rwa [show x - (p - o) = x - -o - p by abel]

/-- Return from centered coordinates to the two original readings. -/
theorem product_bound_of_centered (ν : CriticalState) (o : Site) (hf : SpinLocal S F)
    (hh : SpinLocal T H) {C : ℝ}
    (h : |∫ σ, centered o F σ * centered o H σ ∂ν.val.toMeasure| ≤
      C * (∫ σ, |centered o F σ| ∂ν.val.toMeasure) * (∫ σ, |centered o H σ| ∂ν.val.toMeasure)) :
    |∫ σ, F σ * H σ ∂ν.val.toMeasure| ≤
      C * (∫ σ, |F σ| ∂ν.val.toMeasure) * (∫ σ, |H σ| ∂ν.val.toMeasure) := by
  rw [← (hf.product hh).integral_translate ν (-o), ← hf.abs.integral_translate ν (-o),
    ← hh.abs.integral_translate ν (-o)]
  exact h

/-- Mirror-odd readings are centered in the infinite-volume law. -/
theorem SpinLocal.integral_mirror_odd (hf : SpinLocal S F) (ν : CriticalState)
    (ho : ∀ σ, F (σ ∘ siteReflection o i) = -F σ) :
    (∫ σ, F σ ∂ν.val.toMeasure) = 0 := by
  rw [← hf.integral_translate ν (-o)]
  refine tendsto_nhds_unique (tendsto_box_average ν (hf.centered o))
    (tendsto_const_nhds.congr' (.of_forall fun N => ?_))
  exact (average_mirror_odd N i _ (restrict_odd (centered_odd ho) N)).symm

end UniqueCFT.Mixing
end

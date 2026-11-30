module

public import NonzeroQFT.OrderedProductRealGram
public import NonzeroQFT.AngularSortedStripEndpoint
public import NonzeroQFT.AngularOrderingRotation

/-! Holomorphic endpoint clusters, with their real point-word trace and imaginary-angle norms. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open Complex OsterwalderSchraderAxiom
open scoped ComplexConjugate

/-- The holomorphic vector orbit of one cluster in the coordinate-time Hilbert space. -/
structure AngularClusterOrbit {μ : FieldLaw} {m : FieldMirror} (D : Datum μ m)
    (i j : Fin 3) (hij : i ≠ j) {k : ℕ} (Y : Config 2 k) (r : ℝ) where
  value : ℂ → Hilbert D
  holomorphic : DifferentiableOn ℂ value (angularVerticalStrip 0 r)
  realTrace : ∀ α : ℝ, |α| < r →
    IsPointWord D (planeConfigRotation i j hij α Y) (value α)
  norm_vertical : ∀ z : ℂ, |z.re| < r → ‖value z‖ = ‖value z.re‖

namespace AngularClusterOrbit

variable {μ : FieldLaw} {m : FieldMirror} {D : Datum μ m}
    {i j : Fin 3} {hij : i ≠ j} {k : ℕ} {Y : Config 2 k} {a r : ℝ}

/-- Uniform norm control on a closed angular subwindow, at all imaginary heights. -/
theorem exists_window_bound (V : AngularClusterOrbit D i j hij Y r) (har : a < r) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : ℂ, |z.re| ≤ a → ‖V.value z‖ ≤ C :=
  exists_endpoint_norm_le_closedWindow har V.holomorphic
    (fun z hz => V.norm_vertical z (by simpa only [mem_angularVerticalStrip, sub_zero] using hz))

/-- The left endpoint of the middle matrix element uses the conjugated opposite angle. -/
theorem left_realTrace (S : AngularOrderedSplit k)
    (V : AngularClusterOrbit D i j hij S.left r) (α : ℝ) (hα : |α| < r) :
    IsPointWord D (S.leftAt i j α) (V.value (-conj (α : ℂ))) := by
  rw [conj_ofReal, ← ofReal_neg]
  exact V.realTrace (-α) (by simpa only [abs_neg] using hα)

theorem right_realTrace (S : AngularOrderedSplit k)
    (V : AngularClusterOrbit D i j hij S.right r) (α : ℝ) (hα : |α| < r) :
    IsPointWord D (S.rightAt i j α) (V.value α) :=
  V.realTrace α hα

/-- A common finite bound for the two endpoint vectors with the signs of (A43). -/
theorem exists_pair_window_bound (S : AngularOrderedSplit k)
    (L : AngularClusterOrbit D i j hij S.left r) (R : AngularClusterOrbit D i j hij S.right r)
    (har : a < r) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : ℂ, |z.re| ≤ a → ‖L.value (-conj z)‖ ≤ C ∧ ‖R.value z‖ ≤ C := by
  obtain ⟨A, hA, ha⟩ := L.exists_window_bound har
  obtain ⟨B, _, hb⟩ := R.exists_window_bound har
  refine ⟨max A B, hA.trans (le_max_left _ _), fun z hz => ?_⟩
  exact ⟨(ha (-conj z) (by simpa only [neg_re, conj_re, abs_neg] using hz)).trans (le_max_left _ _),
    (hb z hz).trans (le_max_right _ _)⟩

end AngularClusterOrbit
end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
end

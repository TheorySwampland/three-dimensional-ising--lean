module

public import UniqueCFT.Lattice.Wiring.Axial
public import UniqueCFT.Lattice.Wiring.Limit
public import UniqueCFT.Lattice.Wiring.Union

/-!
# Separately wired lattice terminals

Pass the finite-strength estimates to actual wiring. Each terminal is
specified by a set of vertices, not by a prescribed shape or by a field.
Holes may be present anywhere outside the two explicit buffers. For a
distant arbitrary terminal no buffer is required.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Wiring

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI
open IsingI.BoxHit (density)
open UniqueCFT.Mixing
open scoped Classical

variable {T : Finset Site} {o p : Site} {s t R : ℕ} {U W : Finset ↥T}

private theorem pin_onBox (hU : ∀ x ∈ U, latticeRadius (x.val - o) ≤ s) (a : ℝ) :
    OnBox o s (pinField U a) :=
  fun i hi => ite_eq_right fun h => hi.not_ge (hU i h)

private theorem pin_beyond (hW : ∀ x ∈ W, R ≤ latticeRadius (x.val - o)) (a : ℝ) :
    Beyond o R (pinField W a) :=
  fun i hi => ite_eq_right fun h => hi.not_ge (hW i h)

private theorem pin_union (hU : ∀ x ∈ U,
    latticeRadius (x.val - o) ≤ s ∨ latticeRadius (x.val - p) ≤ s) (a : ℝ) :
    OnUnion o p s (pinField U a) :=
  fun i ho hp => ite_eq_right fun h => (hU i h).elim ho.not_ge hp.not_ge

/-- Two separately wired sets, with the indicated cost function on each
endpoint. A singleton endpoint needs no buffer. -/
def WiredPatch (q : ℕ → ℝ) (b : ℕ) (C : ℝ) : Prop :=
  ∀ (T : Finset Site) (o p : Site) (s t : ℕ),
    (0 < s → translate o (box (b * s)) ⊆ T) →
    (0 < t → translate p (box (b * t)) ⊆ T) →
    b * s + b * t ≤ latticeRadius (p - o) →
    ∀ U W : Finset ↥T, (∀ x ∈ U, latticeRadius (x.val - o) ≤ s) →
    (∀ y ∈ W, latticeRadius (y.val - p) ≤ t) →
    wiredCorrelation (Harnack.coupling (graph T)) U W ≤ C / (q s * q t) * G T o p

theorem exists_wired_patch (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 1 ≤ C ∧ WiredPatch (patchScale ν) b C := by
  obtain ⟨b, C, hb, hC, hw⟩ := exists_patch ν
  refine ⟨b, C, hb, hC, ?_⟩
  intro T o p s t ho hp hfar U W hU hW
  exact wiredCorrelation_le fun a ha =>
    hw T o p s t ho hp hfar _ _ (pinField_nonneg U ha) (pinField_nonneg W ha)
      (pin_onBox hU a) (pin_onBox hW a)

theorem exists_wired_patch_axial (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 0 < C ∧
      WiredPatch (fun r => Real.sqrt (axialCorrelation ν r)) b C := by
  obtain ⟨b, C, hb, hC, hw⟩ := exists_patch_axial ν
  refine ⟨b, C, hb, hC, ?_⟩
  intro T o p s t ho hp hfar U W hU hW
  exact wiredCorrelation_le fun a ha =>
    hw T o p s t ho hp hfar _ _ (pinField_nonneg U ha) (pinField_nonneg W ha)
      (pin_onBox hU a) (pin_onBox hW a)

/-- The exterior terminal can occupy the entire outer boundary. -/
theorem exists_wired_exterior (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 0 < C ∧
      ∀ (T : Finset Site) (o : Site) (r R : ℕ), 0 < r → b * r ≤ R →
      ∀ U W : Finset ↥T, (∀ x ∈ U, latticeRadius (x.val - o) ≤ r) →
      (∀ y ∈ W, R ≤ latticeRadius (y.val - o)) →
      wiredCorrelation (Harnack.coupling (graph T)) U W ≤
        C * Real.sqrt (density ν R / density ν r) := by
  obtain ⟨b, C, hb, hC, hw⟩ := exists_exterior ν
  refine ⟨b, C, hb, hC, ?_⟩
  intro T o r R hr hR U W hU hW
  exact wiredCorrelation_le fun a ha =>
    hw T o r R hr hR _ _ (pinField_nonneg U ha) (pinField_nonneg W ha)
      (pin_onBox hU a) (pin_beyond hW a)

theorem exists_wired_exterior_axial (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 0 < C ∧
      ∀ (T : Finset Site) (o : Site) (r R : ℕ), 0 < r → b * r ≤ R →
      ∀ U W : Finset ↥T, (∀ x ∈ U, latticeRadius (x.val - o) ≤ r) →
      (∀ y ∈ W, R ≤ latticeRadius (y.val - o)) →
      wiredCorrelation (Harnack.coupling (graph T)) U W ≤
        C * (Real.sqrt (axialCorrelation ν R) / Real.sqrt (axialCorrelation ν r)) := by
  obtain ⟨b, C, hb, hC, hw⟩ := exists_wired_exterior ν
  obtain ⟨K, hK, h⟩ := exists_ratio_le_axial ν
  refine ⟨b, C * K, hb, by positivity, ?_⟩
  intro T o r R hr hR U W hU hW
  rw [mul_assoc]
  exact (hw T o r R hr hR U W hU hW).trans (mul_le_mul_of_nonneg_left
    (h r R hr ((Nat.mul_pos hb hr).trans_le hR)) hC.le)

/-- Two mirror patches can share their terminal against a coordinate plane. -/
theorem exists_wired_union_plane (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 0 < C ∧
      ∀ (T : Finset Site) (o p : Site) (r R : ℕ), 0 < r → b * r ≤ R →
      ∀ (i : Fin 3) (z : ℤ), R ≤ (o i - z).natAbs → R ≤ (p i - z).natAbs →
      ∀ U W : Finset ↥T, (∀ x ∈ U, latticeRadius (x.val - o) ≤ r ∨
        latticeRadius (x.val - p) ≤ r) → (∀ y ∈ W, y.val i = z) →
      wiredCorrelation (Harnack.coupling (graph T)) U W ≤
        C * Real.sqrt (density ν R / density ν r) := by
  obtain ⟨b, C, hb, hC, hw⟩ := exists_union_plane ν
  refine ⟨b, C, hb, hC, ?_⟩
  intro T o p r R hr hR i z ho hp U W hU hW
  exact wiredCorrelation_le fun a ha =>
    hw T o p r R hr hR i z ho hp _ _ (pinField_nonneg U ha) (pinField_nonneg W ha)
      (pin_union hU a) (fun j hj => ite_eq_right fun h => hj (hW j h))

theorem exists_wired_union_plane_axial (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 0 < C ∧
      ∀ (T : Finset Site) (o p : Site) (r R : ℕ), 0 < r → b * r ≤ R →
      ∀ (i : Fin 3) (z : ℤ), R ≤ (o i - z).natAbs → R ≤ (p i - z).natAbs →
      ∀ U W : Finset ↥T, (∀ x ∈ U, latticeRadius (x.val - o) ≤ r ∨
        latticeRadius (x.val - p) ≤ r) → (∀ y ∈ W, y.val i = z) →
      wiredCorrelation (Harnack.coupling (graph T)) U W ≤
        C * (Real.sqrt (axialCorrelation ν R) / Real.sqrt (axialCorrelation ν r)) := by
  obtain ⟨b, C, hb, hC, hw⟩ := exists_wired_union_plane ν
  obtain ⟨K, hK, h⟩ := exists_ratio_le_axial ν
  refine ⟨b, C * K, hb, by positivity, ?_⟩
  intro T o p r R hr hR i z ho hp U W hU hW
  rw [mul_assoc]
  exact (hw T o p r R hr hR i z ho hp U W hU hW).trans (mul_le_mul_of_nonneg_left
    (h r R hr ((Nat.mul_pos hb hr).trans_le hR)) hC.le)

end UniqueCFT.Wiring
end

module

public import UniqueCFT.Lattice.Overlap.Restriction
public import UniqueCFT.Lattice.Wiring.Arm
public import IsingI.Ordinary.Monotone
import IsingI.Wired.Local
import IsingI.Harnack.Cut
import NonGaussianQFT.Deletion.DSSInfluence

/-! The cost of truncating a finite-volume magnetization at a local box.
Signed fields are allowed, the two fields must agree only in its strict
interior, and the original domain may contain holes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid DSS
open IsingI Harnack BoxHit
open scoped Classical

/-- Ding–Song–Sun controls the effect of an arbitrary real increment
through a magnetization at the absolute increment and zero background. -/
theorem mean_sub_le_increment {V : Type*} [Fintype V] {J : V → V → ℝ}
    (hJ : ∀ i j, 0 ≤ J i j) (g h : V → ℝ) (x : V) :
    mean J g x - mean J h x ≤ 2 * mean J (fun i => |g i - h i|) x := by
  let d (i : V) := |g i - h i|
  have hd : 0 ≤ d := fun _ => abs_nonneg _
  have h₁ : g ≤ h + d := by
    intro i
    change g i ≤ h i + |g i - h i|
    linarith only [le_abs_self (g i - h i)]
  have h₂ : h - d ≤ h := fun i => sub_le_self _ (hd i)
  have hi := influence J hJ h d hd x
  rw [mean_neg] at hi
  exact (sub_le_sub (mean_mono J hJ _ _ h₁ x) (mean_mono J hJ _ _ h₂ x)).trans
    (hi.trans_eq (by unfold d; ring))

variable {T U : Finset Site} {r : ℕ}

/-- An ordinary induced lattice window inside a general ferromagnetic
graph. Extra edges and arbitrary terminal wiring are permitted away from
the strict interior. -/
structure WindowEmbedding {V : Type*} (J : V → V → ℝ) (e : ↥T ↪ V)
    (x : ↥T) (r : ℕ) : Prop where
  nonneg : ∀ i j, 0 ≤ J i j
  induced : ∀ i j, J (e i) (e j) = coupling (graph T) i j
  cut : ∀ i, latticeRadius (i.val - x.val) < r → ∀ v, v ∉ Set.range e →
    J v (e i) + J (e i) v = 0

variable {V : Type*} [Fintype V] {J : V → V → ℝ} {e : ↥T ↪ V} {x : ↥T}

/-- Fixing the exterior spins into the plus state leaves the strict
interior field unchanged, so only the boundary field must be compared. -/
theorem WindowEmbedding.mean_sub_le (hw : WindowEmbedding J e x r) (hr : 0 < r)
    {g : V → ℝ} {h : ↥T → ℝ}
    (he : ∀ y : ↥T, latticeRadius (y.val - x.val) < r → g (e y) = h y) :
    mean J g (e x) - mean (coupling (graph T)) h x ≤ 2 * wiredArm r := by
  apply sub_le_iff_le_add.mpr
  apply mean_le_of_induced e hw.nonneg hw.induced _ hw.cut g h he
  intro f hf
  apply sub_le_iff_le_add.mp
  apply (mean_sub_le_increment (coupling_nonneg _) f h x).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  apply mean_le_wiredArm T x r hr _ (fun _ => abs_nonneg _)
  intro y hy
  rw [hf y hy, sub_self, abs_zero]

/-- Opposite exterior signs have the same cost. -/
theorem WindowEmbedding.abs_mean_sub_le (hw : WindowEmbedding J e x r) (hr : 0 < r)
    {g : V → ℝ} {h : ↥T → ℝ}
    (he : ∀ y : ↥T, latticeRadius (y.val - x.val) < r → g (e y) = h y) :
    |mean J g (e x) - mean (coupling (graph T)) h x| ≤ 2 * wiredArm r := by
  refine abs_le.mpr ⟨?_, hw.mean_sub_le hr he⟩
  have hu := hw.mean_sub_le hr (g := -g) (h := -h)
    (fun y hy => congrArg Neg.neg (he y hy))
  rw [mean_neg, mean_neg] at hu
  linarith only [hu]

/-- Every ordinary subdomain containing all sites of the ambient domain
within the closed buffer satisfies the embedding criterion. -/
theorem grid_windowEmbedding (hTU : T ⊆ U) (x : ↥T)
    (hbox : ∀ y : ↥U, latticeRadius (y.val - x.val) ≤ r → y.val ∈ T) :
    WindowEmbedding (coupling (graph U)) (gridInclusion hTU) x r := by
  have heq (i j : ↥T) : coupling (graph U) (gridInclusion hTU i) (gridInclusion hTU j) =
      coupling (graph T) i j := by
    rw [grid_coupling_eq_wall, grid_coupling_eq_wall]
    rfl
  let P (i : ↥T) := latticeRadius (i.val - x.val) < r
  have hc (i : ↥T) (hi : P i) (v : ↥U) (hv : v ∉ Set.range (gridInclusion hTU)) :
      coupling (graph U) v (gridInclusion hTU i) +
        coupling (graph U) (gridInclusion hTU i) v = 0 := by
    have hd : r < latticeRadius (v.val - x.val) := by
      by_contra! hle
      exact hv ⟨⟨v.val, hbox v hle⟩, rfl⟩
    obtain ⟨h₁, h₂⟩ := cut x.val r (gridInclusion hTU i) v hi hd
    rw [h₁, h₂, add_zero]
  exact ⟨coupling_nonneg _, heq, hc⟩

/-- The upper comparison, after the exterior spins have been pinned. -/
theorem truncated_mean_sub_le (hTU : T ⊆ U) (x : ↥T) (hr : 0 < r)
    (hbox : ∀ y : ↥U, latticeRadius (y.val - x.val) ≤ r → y.val ∈ T)
    {g : ↥U → ℝ} {h : ↥T → ℝ}
    (he : ∀ y : ↥T, latticeRadius (y.val - x.val) < r → g (gridInclusion hTU y) = h y) :
    mean (coupling (graph U)) g (gridInclusion hTU x) - mean (coupling (graph T)) h x ≤
      2 * wiredArm r :=
  (grid_windowEmbedding hTU x hbox).mean_sub_le hr he

/-- Flipping all fields gives the opposite direction with the same error. -/
theorem abs_truncated_mean_sub_le (hTU : T ⊆ U) (x : ↥T) (hr : 0 < r)
    (hbox : ∀ y : ↥U, latticeRadius (y.val - x.val) ≤ r → y.val ∈ T)
    {g : ↥U → ℝ} {h : ↥T → ℝ}
    (he : ∀ y : ↥T, latticeRadius (y.val - x.val) < r → g (gridInclusion hTU y) = h y) :
    |mean (coupling (graph U)) g (gridInclusion hTU x) - mean (coupling (graph T)) h x| ≤
      2 * wiredArm r :=
  (grid_windowEmbedding hTU x hbox).abs_mean_sub_le hr he

/-- Uniform square error scale for the two possible exterior signs. -/
def ArmError (ν : CriticalState) (D : ℝ) : Prop :=
  ∀ s : ℝ, 1 ≤ s → (2 * wiredArm ⌊s⌋₊) ^ 2 ≤ D * axialCorrelation ν ⌊s⌋₊

theorem exists_arm_error (ν : CriticalState) :
    ∃ D : ℝ, 0 < D ∧ ArmError ν D := by
  obtain ⟨K, hK, h⟩ := Wiring.exists_arm_axial ν
  refine ⟨(2 * K) ^ 2, by positivity, fun s _ => ?_⟩
  have hu := mul_le_mul_of_nonneg_left (h ⌊s⌋₊) (by norm_num : (0 : ℝ) ≤ 2)
  rw [← mul_assoc] at hu
  have h0 : 0 ≤ 2 * wiredArm ⌊s⌋₊ := mul_nonneg (by norm_num) (wiredArm_nonneg _)
  have hv := pow_le_pow_left₀ h0 hu 2
  rw [mul_pow (2 * K), Real.sq_sqrt (show 0 ≤ axialCorrelation ν ⌊s⌋₊ from ν.spinCorrelation_nonneg _)] at hv
  exact hv

/-- The same constant controls all graphs with an ordinary local window. -/
theorem WindowEmbedding.error {ν : CriticalState} {D s : ℝ}
    (hw : WindowEmbedding J e x ⌊s⌋₊) (hd : ArmError ν D) (hs : 1 ≤ s)
    {g : V → ℝ} {h : ↥T → ℝ}
    (he : ∀ y : ↥T, latticeRadius (y.val - x.val) < ⌊s⌋₊ → g (e y) = h y) :
    (mean J g (e x) - mean (coupling (graph T)) h x) ^ 2 ≤ D * axialCorrelation ν ⌊s⌋₊ := by
  have hr : 0 < ⌊s⌋₊ := Nat.le_floor (by simpa using hs)
  have hu := hw.abs_mean_sub_le hr he
  exact (sq_le_sq.mpr (hu.trans (le_abs_self _))).trans (hd s hs)

/-- A common constant controls all real scales, the graph size, and every
external field, including fields induced by two simultaneous observations. -/
theorem truncation_error (ν : CriticalState) :
    ∃ D : ℝ, 0 < D ∧ ∀ s : ℝ, 1 ≤ s → ∀ {T U : Finset Site} (hTU : T ⊆ U) (x : ↥T),
      (∀ y : ↥U, latticeRadius (y.val - x.val) ≤ ⌊s⌋₊ → y.val ∈ T) →
      ∀ (g : ↥U → ℝ) (h : ↥T → ℝ),
      (∀ y : ↥T, latticeRadius (y.val - x.val) < ⌊s⌋₊ → g (gridInclusion hTU y) = h y) →
      (mean (coupling (graph U)) g (gridInclusion hTU x) -
        mean (coupling (graph T)) h x) ^ 2 ≤ D * axialCorrelation ν ⌊s⌋₊ := by
  obtain ⟨D, hD, hd⟩ := exists_arm_error ν
  exact ⟨D, hD, fun _ hs _ _ hTU x hbox _ _ he =>
    (grid_windowEmbedding hTU x hbox).error hd hs he⟩

end UniqueCFT.Overlap
end

module

public import UniqueCFT.Lattice.Overlap.Near
import IsingI.Harnack.Cut

/-! Choose the ordinary reference graph at each site by intersecting the
model domain with its lattice cube. The choice works also near the edge
of the original finite graph. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open Observation Observation.Gibbs
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI.Harnack (coupling radius_triangle radius_symm)
open IsingI.BoxHit (gridInclusion)
open scoped Classical

variable {D : Finset Site} {s L ε d : ℝ} {ν : CriticalState}

/-- The finite domain in the local truncation. -/
def localBox (x : ↥D) (s : ℝ) : Finset Site :=
  D.filter fun y => latticeRadius (y - x.val) ≤ ⌊s⌋₊

theorem localBox_subset (x : ↥D) (s : ℝ) : localBox x s ⊆ D := Finset.filter_subset _ _

/-- The same lattice vertex, viewed from the truncated graph. -/
def localCenter (x : ↥D) (s : ℝ) : ↥(localBox x s) :=
  ⟨x.val, Finset.mem_filter.mpr ⟨x.property, by
    rw [sub_self, latticeRadius_eq_zero.mpr rfl]
    exact Nat.zero_le _⟩⟩

/-- Canonical inclusion of the model window in the original domain. -/
def localInclusion (x : ↥D) (s : ℝ) : ↥(localBox x s) ↪ ↥D :=
  gridInclusion (localBox_subset x s)

theorem localBox_embedding (x : ↥D) (s : ℝ) :
    WindowEmbedding (coupling (Grid.graph D)) (localInclusion x s) (localCenter x s) ⌊s⌋₊ :=
  grid_windowEmbedding (localBox_subset x s) _ fun y hy => Finset.mem_filter.mpr ⟨y.property, hy⟩

theorem localBox_diameter (x : ↥D) (hs : 1 ≤ s) (i j : ↥(localBox x s)) :
    (latticeRadius (j.val - i.val) : ℝ) ≤ 2 * s := by
  have h := radius_triangle j.val x.val i.val
  rw [radius_symm x.val i.val] at h
  have h' := h.trans (Nat.add_le_add (Finset.mem_filter.mp j.property).2
    (Finset.mem_filter.mp i.property).2)
  apply (Nat.cast_le (α := ℝ)).mpr h' |>.trans
  rw [Nat.cast_add, ← two_mul]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (zero_le_one.trans hs)) (by norm_num)

/-- A scalar per-site threshold that works simultaneously for all
finite windows and all ambient report dimensions. -/
def DoseThreshold (ν : CriticalState) (L ε d : ℝ) : Prop :=
  ∀ s : ℝ, 1 ≤ s → ∀ {ι : Type} [Fintype ι] (x : ι → Site), Function.Injective x →
    (∀ i j, (latticeRadius (x j - x i) : ℝ) ≤ L * s) →
    ∀ w : ι → ℝ, (∀ i, w i ≤ d / varianceScale ν s) →
      (∑ i, w i) * axialCorrelation ν ⌊s⌋₊ ≤ ε ∧
      ∀ i, (∑ j, w j * spinCorrelation ν (x j - x i) ^ 2) ≤
        ε * axialCorrelation ν ⌊s⌋₊

theorem exists_dose_threshold (ν : CriticalState) (hL : 0 < L) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ DoseThreshold ν L ε d := by
  obtain ⟨C, hC, h⟩ := weighted_rows ν L hL
  refine ⟨ε / C, div_pos hε hC, ?_⟩
  intro s hs ι inst x hx hdiam w hw
  have hb := h s _ hs (div_pos hε hC).le x hx hdiam w hw
  rwa [mul_div_cancel₀ _ hC.ne'] at hb

theorem DoseThreshold.window (hd : DoseThreshold ν L ε d) (hs : 1 ≤ s)
    {ι : Type} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    (r : ι → ↥D) (hr : Function.Injective r)
    (hdiam : ∀ i j, (latticeRadius ((r j).val - (r i).val) : ℝ) ≤ L * s)
    (v : ι → E) (hv : ∀ i, ‖v i‖ ^ 2 ≤ d / varianceScale ν s) :
    WindowBound ν s ε r v := by
  have h := hd s hs (fun i => (r i).val) (Subtype.val_injective.comp hr) hdiam
    (fun i => ‖v i‖ ^ 2) hv
  exact ⟨h.1, h.2⟩

theorem DoseThreshold.localBox (hd : DoseThreshold ν L ε d) (hL : 2 ≤ L)
    (hs : 1 ≤ s) (x : ↥D) {E : Type*} [NormedAddCommGroup E]
    (v : ↥(localBox x s) → E) (hv : ∀ i, ‖v i‖ ^ 2 ≤ d / varianceScale ν s) :
    WindowBound ν s ε id v :=
  hd.window hs id Function.injective_id
    (fun i j => (localBox_diameter x hs i j).trans
      (mul_le_mul_of_nonneg_right hL (zero_le_one.trans hs))) v hv

end UniqueCFT.Overlap
end

module

public import UniqueCFT.Lattice.Observation.Restriction
public import UniqueCFT.Lattice.Observation.FourthGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
A fourth-moment bound for a terminal cluster in a general network. An
induced lattice window suffices. No comparison of the full wired graph
with the infinite lattice is used.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical

open Mixing Overlap Contact IsingI.Harnack

section Tilt

variable {V : Type*} [Fintype V] (J : V → V → ℝ) (h : V → ℝ)

/-- An arbitrary signed exterior field tilts the zero-field measure by
a nonnegative local function. -/
theorem average_field_le {I T : Finset V} {C : ℝ}
    (hh : ∀ i ∉ T, h i = 0) (hC : 1 ≤ C)
    (hb : CrossRatioBound (blockWeight J 0 I T) C)
    {F : (V → Bool) → ℝ} (hf : SpinLocal I F) (hn : ∀ σ, 0 ≤ F σ) :
    DSS.average J h F ≤ C * DSS.average J 0 F := by
  let H (σ : V → Bool) := Real.exp (∑ i, h i * DSS.sgn (σ i))
  have hl : SpinLocal T H := by
    intro σ τ he
    refine congrArg Real.exp (Finset.sum_congr rfl fun i _ => ?_)
    by_cases hi : i ∈ T
    · rw [he i hi]
    · rw [hh i hi, zero_mul, zero_mul]
  have he (σ : V → Bool) : DSS.mass J 0 σ * H σ = DSS.mass J h σ := by
    simpa only [zero_add] using (DSS.mass_field_add J 0 h σ).symm
  have h1 : DSS.average J 0 H = DSS.part J h / DSS.part J 0 := by
    simp only [DSS.average, he]
    rfl
  have h2 : DSS.average J 0 (fun σ => F σ * H σ) =
      DSS.average J h F * (DSS.part J h / DSS.part J 0) := by
    simp only [DSS.average, mul_comm (F _) (H _), ← mul_assoc, he]
    have := DSS.part_pos J h
    have := DSS.part_pos J 0
    field_simp
  have hm := average_mul_le_of_crossRatio hb hC hf hl hn (fun _ => (Real.exp_pos _).le)
  rw [h1, h2] at hm
  exact le_of_mul_le_mul_right hm (div_pos (DSS.part_pos _ _) (DSS.part_pos _ _))

end Tilt

variable {D : Finset Site} {o : ↥D} {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {J : V → V → ℝ} {e : ↥D ↪ V} {x : V} {h : V → ℝ}

/-- A single layer in the ambient pinned graph is dominated by the
free zero-field block moment in the induced window. -/
theorem pinned_block_le_window (hw : WindowEmbedding J e o n)
    (I : Finset ↥D) (a : Bool) (hx : ∀ i, latticeRadius (i.val - o.val) < n → e i ≠ x)
    (hh : ∀ i, latticeRadius (i.val - o.val) < n → h (e i) = 0)
    {C : ℝ} (hC : 1 ≤ C)
    (hb : CrossRatioBound (blockWeight (coupling (Grid.graph D)) 0 I
      (Finset.univ.filter (fun i : ↥D => n ≤ latticeRadius (i.val - o.val)))) C) :
    (∑ σ, pinnedLaw J h x a σ * blockSpin (I.map e) σ ^ 4) ≤
      C * DSS.average (coupling (Grid.graph D)) 0 (fun σ => blockSpin I σ ^ 4) := by
  have he (σ : V → Bool) : blockSpin (I.map e) σ = blockSpin I (σ ∘ e) := by
    simp only [blockSpin, Finset.sum_map, Function.comp_apply]
  simp only [he]
  refine pinned_le_induced e hw.induced _ hw.cut h hh x a hx
    (fun σ => blockSpin I σ ^ 4) (fun f hf => ?_)
  apply average_field_le _ _ _ hC hb _ (by intro σ; positivity)
  · intro i hi
    exact hf i (lt_of_not_ge fun hr => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩))
  · intro σ τ hστ
    exact congrArg (· ^ 4) (Finset.sum_congr rfl fun i hi => congrArg DSS.sgn (hστ i hi))


/-- Uniform cost of the fourth-moment comparison at each receiver scale. -/
def WindowFourth (ν : CriticalState) (L b : ℕ) (K : ℝ) : Prop :=
  ∀ {U F : Type} [Fintype U] [DecidableEq U] [Fintype F] [DecidableEq F]
    (G : RandomCurrent.Graph U F) {T : Finset Site} {z : ↥T} {s : ℕ}
    {E : ↥T ↪ U}, 0 < s → WindowEmbedding (coupling G) E z (b * s) →
  ∀ (I : Finset ↥T) (y : U) (g : U → ℝ),
    (∀ i ∈ I, latticeRadius (i.val - z.val) ≤ L * s) →
    (∀ i, latticeRadius (i.val - z.val) < b * s → E i ≠ y) →
    (∀ i, latticeRadius (i.val - z.val) < b * s → g (E i) = 0) →
    opposite (coupling G) g y
      (fun σ τ => volume G y (I.map E) (volumeScale ν s) σ τ ^ 4) ≤ K

/-- Uniform fourth moments for an embedded ordinary window, allowing
arbitrarily many exterior vertices, additional couplings and wiring. -/
theorem exists_window_volume_fourth (ν : CriticalState) (L : ℕ) (hL : 0 < L) :
    ∃ (b : ℕ) (K : ℝ), 1 ≤ b ∧ 1 ≤ K ∧ WindowFourth ν L b K := by
  obtain ⟨a, ha, hmix⟩ := Mixing.exists_exterior_two ν
  obtain ⟨A, hA, hvar⟩ := grid_block_variance_scale ν L hL
  refine ⟨a * L, max 1 (6 * A ^ 2), Nat.mul_pos (by omega) hL, le_max_left _ _, ?_⟩
  intro W F _ _ _ _ G T z t E ht hw I y g hI hy hg
  let U := Finset.univ.filter fun i : ↥T => a * L * t ≤ latticeRadius (i.val - z.val)
  have hu (i : ↥T) (hi : i ∈ U) : a * (L * t) ≤ latticeRadius (i.val - z.val) := by
    rw [← mul_assoc]
    exact (Finset.mem_filter.mp hi).2
  have hc := hmix T z.val _ (Nat.mul_pos hL ht) I U hI hu 0
  have hb (b : Bool) := pinned_block_le_window hw I b hy hg (by norm_num) hc
  have h0 : 0 ≤ ∑ i ∈ I, ∑ j ∈ I, DSS.correlation (coupling (Grid.graph T)) 0 i j := by
    rw [← average_block_sq]
    exact div_nonneg (Finset.sum_nonneg fun σ _ =>
      mul_nonneg (DSS.mass_pos _ _ _).le (sq_nonneg _)) (DSS.part_pos _ _).le
  have hv : 0 < volumeScale ν t := by
    have := IsingI.BoxHit.density_pos ν ht
    unfold volumeScale
    positivity
  refine (volume_fourth G g y (I.map E) _).trans (le_trans ?_ (le_max_right _ _))
  rw [div_le_iff₀ (by positivity)]
  refine (opposite_fourth_of_pinned (coupling G) g y hb).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (average_block_fourth _ I (coupling_nonneg (Grid.graph T))) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ h0 (hvar ht I hI) 2) (by norm_num)) (by norm_num)).trans_eq (by ring)

end UniqueCFT.Erasure
end

module

public import QFTModel.Ising3D.Definition
import NonzeroQFT.AtlasUpperCubeGeometry
import NonzeroQFT.EuclideanCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A cubic sublattice of spacing five supplies disjoint radius-two
neighborhoods at a fixed positive density in every open physical ball. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Fluctuation

open Filter QFTInfra.Foundation QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (box_card_cast translationSite norm_latticePoint_translationSite_sub_le)
open scoped Topology

private def stride (o : Site) : Site ↪ Site where
  toFun x i := 5 * x i + o i
  inj' := by
    intro x y h
    funext i
    have hi : 5 * x i + o i = 5 * y i + o i := congrFun h i
    omega

private theorem stride_apart (o x y : Site) (h : stride o x ≠ stride o y) :
    ∃ i, 4 < |stride o x i - stride o y i| := by
  by_contra! he
  apply h
  funext i
  have hi : |5 * x i + o i - (5 * y i + o i)| ≤ 4 := he i
  obtain ⟨hl, hu⟩ := abs_le.mp hi
  change 5 * x i + o i = 5 * y i + o i
  omega

private theorem stride_radius (p : Point 2) {r a : ℝ} (hr : 0 < r)
    (ha : 0 < a) (har : a < r / 2) {x : Site} (hx : x ∈ box ⌊(r / 10) / a⌋₊) :
    ‖latticePoint a (stride (translationSite a p) x) - p‖ < r := by
  have he (o : Site) : latticePoint a (stride o x) =
      latticePoint (5 * a) x + latticePoint a o := by
    funext i
    change a * ((5 * x i + o i : ℤ) : ℝ) = 5 * a * (x i : ℝ) + a * (o i : ℝ)
    push_cast
    ring
  have hs : ‖latticePoint (5 * a) x‖ ≤ r / 2 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ r / 2)).mpr
    intro i
    have hc : |x i| ≤ (⌊(r / 10) / a⌋₊ : ℤ) :=
      abs_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i))
    have hp : |(x i : ℝ)| ≤ (r / 10) / a :=
      (show |(x i : ℝ)| ≤ (⌊(r / 10) / a⌋₊ : ℝ) by exact_mod_cast hc).trans
        (Nat.floor_le (by positivity))
    change |5 * a * (x i : ℝ)| ≤ r / 2
    rw [abs_mul, abs_of_pos (by positivity : 0 < 5 * a)]
    linarith only [(le_div_iff₀ ha).mp hp]
  have ho : ‖latticePoint a (translationSite a p) - p‖ ≤ a :=
    norm_latticePoint_translationSite_sub_le ha p
  rw [he, add_sub_assoc]
  exact (norm_add_le _ _).trans_lt (by linarith only [hs, ho, har])

/-- At every sufficiently fine positive mesh, at least `C / a ^ 3` sites
lie in the given ball and have pairwise sup distance at least five in lattice units. -/
theorem packing (p : Point 2) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ s : Finset Site,
      C / a ^ 3 ≤ (s.card : ℝ) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∃ k, 4 < |x k - y k|) ∧
      ∀ x ∈ s, ‖latticePoint a x - p‖ < r := by
  refine ⟨(r / 10) ^ 3, by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show 0 < r / 2 by positivity)] with a ha
  obtain ⟨ha, har⟩ := ha
  let N := ⌊(r / 10) / a⌋₊
  refine ⟨(box N).map (stride (translationSite a p)), ?_, ?_, ?_⟩
  · have hc : ((box N).card : ℝ) = (2 * (N : ℝ) + 1) ^ 3 := box_card_cast N
    rw [Finset.card_map, hc, ← div_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have hf : (r / 10) / a < (N : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hf, Nat.cast_nonneg (α := ℝ) N]
  · intro x hx y hy hxy
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hy
    exact stride_apart _ u v hxy
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    exact stride_radius p hr ha har hu

end StressTensor.IsingIII.Fluctuation
end

module

public import UniqueCFT.Model.Report.Null.Mean
public import UniqueCFT.Model.Report.Null.Influence
public import UniqueCFT.Lattice.Report.Null.Screen
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Positivity

/-! The pairing of a rapidly localized report with an exterior field
test equals a finite posterior integral up to a rapidly decreasing tail.
If the reading is invisible, the whole pairing decreases rapidly. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D MeasureTheory Filter Lift
open _root_.UniqueCFT.Radial (Ambient localSpace outside)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Classical RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {i : P.menu.I}
    {μ : FieldLaw} {n : ℕ} {hn : 0 < n} {Δ : ℝ} {K : Kernel P.menu.A}
    {B R : ℝ} {k : ℕ} {S : Finset Site}
    {f : ℕ → (Site → P.menu.A) → ℝ} {b : ℕ → ℝ}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {Q : Site → (Site → P.menu.A) → Law P.menu.A} {a : P.menu.A}

theorem partial_pair (hL : Local K R) (a : P.menu.A)
    (hf : ∀ j, Reads (box j) (f j)) (hs : box k ⊆ S) (G : Ambient μ) :
    ⟪∑ j ∈ Finset.range (k/40), readField μ hL a (box j) (f j),G⟫ =
      ∫ x, Projection.mean μ K S x G * truncation f k x ∂table μ hL := by
  let _ : Nonempty P.menu.A := ⟨a⟩
  have hi (j : ℕ) : Integrable (fun x => Projection.mean μ K S x G * f j x) (table μ hL) :=
    integrable_reading _ ((reads_mean μ K S G).continuous.mul (hf j).continuous)
  rw [sum_inner]
  simp only [truncation,Finset.mul_sum,integral_finsetSum _ (fun j _ => hi j)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hsub := (box_included hj).trans hs
  have hr : Reads S (f j) := fun _ _ h => hf j _ _ (fun i hi => h i (hsub hi))
  have he : readField μ hL a (box j) (f j) = readField μ hL a S (f j) := by
    apply Lp.ext
    filter_upwards [readField_ae μ hL a (box j) (f j),readField_ae μ hL a S (f j)]
      with X h₁ h₂
    rw [h₁,h₂,reading_eq_of_subset K a hsub (hf j)]
  rw [he,table_mean_pair hL a hr]

theorem remote_partial (h : Fixed P i μ n hn Δ K) (hL : Local K R)
    (hl : Lawful (table μ hL) Q a) (hf : ∀ j, Reads (box j) (f j))
    (hb : ∀ j x, |f j x| ≤ b j)
    (hs : ∀ p : ℕ, Summable (fun j : ℕ => (1+(j:ℝ))^p * b j))
    (hi : (fun x => ∑' j, f j x) ∈ invisible Q a) (hB : 0 < B) (d : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k : ℕ in atTop, ∀ G : Ambient μ,
      G ∈ localSpace μ (outside (8*(k:ℝ))) → (∀ᵐ X ∂μ.toMeasure, |G X| ≤ B) →
      (1+(k:ℝ))^d * |⟪∑ j ∈ Finset.range (k/40), readField μ hL a (box j) (f j),G⟫| ≤ M := by
  let _ : Nonempty P.menu.A := ⟨a⟩
  obtain ⟨C,hC,hc⟩ := invisible_cut hb hs hi d
  have h₀ : Summable b := by simpa using hs 0
  have hp (j) : 0 ≤ b j := (abs_nonneg _).trans (hb j (fun _ => a))
  have hD : 0 ≤ ∑' j, b j := tsum_nonneg hp
  have hm := P.menu.pos
  refine ⟨(B*(12/P.menu.floor)) * (∑' j, b j) + B*C,by positivity,?_⟩
  filter_upwards [influence h hB d] with k hk G hG hg
  have hsub : box k ⊆ box (4*k) := fun _ hi => mem_box_iff_latticeRadius_le.mpr
    ((mem_box_iff_latticeRadius_le.mp hi).trans (by omega))
  have hT (x) : |truncation f k x| ≤ ∑' j, b j :=
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => hb j x))).trans
      (h₀.sum_le_tsum _ (fun _ _ => hp _))
  rw [partial_pair hL a hf hsub]
  exact hl.screen (truncation_reads hf k).continuous hT (reads_mean μ K (box (4*k)) G)
    (fun _ => mean_bound hL _ _ hg) (by positivity) (hk G hG hg) (hc k)

end UniqueCFT.Report.Null
end

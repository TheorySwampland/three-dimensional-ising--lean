module

public import StressTensor.IsingIII.Fluctuation.Gibbs
public import StressTensor.IsingIII.Fluctuation.Limit

/-! Turn separated spin pairs into finite conditional blocks and pass
the resulting two estimates to the original spin law. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Fluctuation

open Filter MeasureTheory
open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (freeBoxMass freeBoxLaw extendBoxConfig freeBoxWeight_sum_pos eventually_subset_box)

/-- One pair whose mixed difference is large regardless of exterior spins. -/
def Active (X : SpinConfiguration → ℝ) (d : ℝ) (p : Site) : Prop :=
  ∃ q, close p q ∧ ∀ σ, 3 * d ≤ |mixed X p q σ|

/-- The increment upon changing one block is unaffected by a change
in any block at coordinate distance at least five. -/
def LocalIncrement (X : SpinConfiguration → ℝ) : Prop :=
  ∀ ⦃p q : Site⦄ ⦃S U : Finset Site⦄, apart p q → inside p S → inside q U →
    ∀ σ, X (toggle U σ) - X (toggle S (toggle U σ)) = X σ - X (toggle S σ)

variable {X : SpinConfiguration → ℝ} {s : Finset Site} {d : ℝ}

theorem eventual_blocks (β : ℝ) (hX : LocalIncrement X)
    (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → apart x y) (h : ∀ x ∈ s, Active X d x) :
    ∀ᶠ r : ℕ in atTop, ∃ T : ↥s → Fin 3 → BoxConfig r → BoxConfig r,
      Blocks (freeBoxMass (r := r) β) (fun σ => X (extendBoxConfig σ)) T (ratioBound β) d := by
  have hp (x : ↥s) : ∃ q, close x.val q ∧ ∀ σ, 3 * d ≤ |mixed X x.val q σ| :=
    h x.val x.property
  choose y hy hg using hp
  let A (i : ↥s) (k : Fin 3) := moves i.val (y i) k
  have hA (i : ↥s) (k : Fin 3) : inside i.val (A i k) := (hy i).moves k
  have hsep {i j : ↥s} (hij : i ≠ j) : apart i.val j.val :=
    hs i.val i.property j.val j.property (fun h' => hij (Subtype.ext h'))
  have he : ∀ᶠ r : ℕ in atTop, ∀ i k, A i k ⊆ box r :=
    eventually_all.mpr fun i => eventually_all.mpr fun k => eventually_subset_box (A i k)
  filter_upwards [he] with r hr
  refine ⟨fun i k => boxToggle (A i k), mass_pos β, sum_mass β r,
    fun i k => boxToggle_invol _, fun i k => ratio_le β (hA i k),
    fun i j hij k l => ratio_fixed β (hsep hij) (hA i k) (hA j l), ?_, ?_⟩
  · intro i j hij k l σ
    erw [extend_boxToggle (hr i k), extend_boxToggle (hr j l), extend_boxToggle (hr i k)]
    exact hX (hsep hij) (hA i k) (hA j l) _
  · intro i σ
    obtain ⟨k, hk⟩ := gap_of_mixed (hg i (extendBoxConfig σ))
    exact ⟨k, by erw [extend_boxToggle (hr i k)]; exact hk⟩

/-- A single temperature-dependent bound for both inequalities. -/
def blockConstant : ℝ := 3 * (1 + ratioBound criticalBeta)

theorem blockConstant_pos : 0 < blockConstant := by
  unfold blockConstant ratioBound
  positivity

theorem pair_bounds (ν : CriticalState) (hc : Continuous X) (hX : LocalIncrement X)
    (hn : 0 < s.card) (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → apart x y)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (h : ∀ x ∈ s, Active X d x) :
    (s.card : ℝ) * d ^ 2 ≤ blockConstant ^ 2 * (∫ σ, X σ ^ 2 ∂ν.val.toMeasure) ∧
    ∀ b L : ℝ, 0 ≤ L →
      (s.card : ℝ) * d ^ 2 * (ν.val.toMeasure.real {σ | |X σ - b| ≤ L}) ^ 2 ≤
        blockConstant ^ 2 * (2 + L) ^ 2 :=
  infinite_bounds ν X hc s hn hd hd' (eventual_blocks criticalBeta hX hs h)

end StressTensor.IsingIII.Fluctuation
end

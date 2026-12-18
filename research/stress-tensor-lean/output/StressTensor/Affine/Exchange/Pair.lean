module

public import StressTensor.Affine.Exchange.Input

/-! Pairing the two finite linear identities with an arbitrary signed
cylinder of the same infinite-volume critical state. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open QFTModel.Ising3D MeasureTheory
open UniqueCFT.Mixing (SpinLocal)
open StressTensor.Local (doubleIncrement)

variable {D T : Finset Site} {F H G : Reading} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ν : CriticalState)

theorem pairing_add (hf : SpinLocal D F) (hh : SpinLocal D H) (hg : SpinLocal T G) :
    pairing ν (F+H) G = pairing ν F G + pairing ν H G := by
  simp only [pairing, Pi.add_apply, add_mul]
  exact integral_add ((hf.product hg).integrable ν.val) ((hh.product hg).integrable ν.val)

theorem pairing_smul (c : ℝ) (F G : Reading) :
    pairing ν (c • F) G = c * pairing ν F G := by
  simp only [pairing, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

theorem sum_local {F : ι → Reading} (hf : ∀ i, SpinLocal D (F i)) : SpinLocal D (∑ i, F i) := by
  intro σ τ e
  simp only [Finset.sum_apply, fun i => hf i σ τ e]

theorem pairing_sum {F : ι → Reading} (hf : ∀ i, SpinLocal D (F i)) (hg : SpinLocal T G) :
    pairing ν (∑ i, F i) G = ∑ i, pairing ν (F i) G := by
  simp only [pairing, Finset.sum_apply, Finset.sum_mul]
  exact integral_finsetSum _ (fun i _ => ((hf i).product hg).integrable ν.val)

variable [DecidableEq ι] [DecidableEq κ] (D : Finset Site)
    (p : ↥D → ι) (q : ↥D → κ) (X : ι → Speed) (Y : κ → Speed)

theorem grid_pair (b : Site → ℝ) (hg : SpinLocal T G) :
    (∑ i, pairing ν (cell ν D b (X i) 0 p i) G) -
      (∑ j, pairing ν (cell ν D b (Y j) 0 q j) G) =
      ∑ j, ∑ i, pairing ν (doubleIncrement (grid ν D b p q) i j (X i - Y j)) G := by
  have hp (i) := cell_local ν D b (X i) 0 p i
  have hq (j) := cell_local ν D b (Y j) 0 q j
  have hl (j i) := double_local D (grid_local ν D b p q) i j (X i - Y j)
  rw [← pairing_sum ν hp hg, ← pairing_sum ν hq hg,
    ← pairing_sub ν (sum_local hp) (sum_local hq) hg, grid_identity,
    pairing_sum ν (fun j => sum_local (hl j)) hg]
  exact Finset.sum_congr rfl (fun j _ => pairing_sum ν (hl j) hg)

theorem precision_pair (c : Finset κ → Site → ℝ) (hg : SpinLocal T G) :
    (∑ i, pairing ν (cell ν D (c Finset.univ) (X i) 0 p i) G) -
      (∑ i, pairing ν (cell ν D (c ∅) (X i) 0 p i) G) =
      (∑ j, ∑ i, pairing ν (doubleIncrement (precision ν D p c) i j (X i - Y j)) G) +
        ∑ j, pairing ν (column ν D c j (Y j)) G := by
  have hp (i) := cell_local ν D (c Finset.univ) (X i) 0 p i
  have hq (i) := cell_local ν D (c ∅) (X i) 0 p i
  have hl (j i) := double_local D (precision_local ν D p c) i j (X i - Y j)
  have hc (j) := column_local ν D c j (Y j)
  have hs j := sum_local (hl j)
  rw [← pairing_sum ν hp hg, ← pairing_sum ν hq hg,
    ← pairing_sub ν (sum_local hp) (sum_local hq) hg, precision_identity,
    pairing_add ν (sum_local hs) (sum_local hc) hg,
    pairing_sum ν hs hg, pairing_sum ν hc hg]
  exact congrArg (· + _) (Finset.sum_congr rfl (fun j _ => pairing_sum ν (hl j) hg))

end StressTensor.Affine.Exchange
end

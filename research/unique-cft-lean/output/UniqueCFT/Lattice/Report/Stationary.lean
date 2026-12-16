module

public import UniqueCFT.Lattice.Report.ConditionalTail

/-! Translation and spin reversal of the everywhere single-site
conditional probabilities. The proof takes limits of exactly covariant
finite exterior formulas. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Allowed

open MeasureTheory Filter QFTModel.Ising3D Mixing
open Instrument (conditioned likelihood)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s : ℕ} (W : Allowed P s)

theorem conditional_exterior (i : Site) {x y : Site → P.menu.A}
    (hxy : ∀ j, j ≠ i → x j = y j) : W.conditional i x = W.conditional i y := by
  ext b
  let E := ExteriorBox.cube i
  refine tendsto_nhds_unique ((W.limit i E x b).congr ?_) (W.limit i E y b)
  intro k
  exact reads_conditioned _ _ _ _ _ x y fun j hj =>
    hxy j (by rintro rfl; exact E.avoids _ hj)

theorem conditional_update (i : Site) (x : Site → P.menu.A) (b : P.menu.A) :
    W.conditional i (Function.update x i b) = W.conditional i x :=
  W.conditional_exterior i (fun _ hj => Function.update_of_ne hj _ _)

theorem shift_copies (j i : Site) (σ : SpinConfiguration) :
    (W.copies (j+i)).kernel σ =
      (W.copies j).kernel (fun x => σ (x+s • i)) := by
  simp only [copies, Instrument.copies, Instrument.move, smul_add, add_assoc]

private theorem around_shift (i : Site) (n : ℕ) :
    (around i n).erase i = ((around 0 n).erase 0).image (· + i) := by
  ext j
  rw [Finset.mem_erase, mem_around, Finset.mem_image]
  constructor
  · intro h
    exact ⟨j-i, Finset.mem_erase.mpr ⟨sub_ne_zero.mpr h.1,mem_around.mpr
      (by rw [sub_zero]; exact h.2)⟩, sub_add_cancel _ _⟩
  · rintro ⟨k, hk, rfl⟩
    simpa only [Finset.mem_erase, mem_around, sub_zero, add_sub_cancel_right,
      ne_eq, add_eq_right] using hk

theorem likelihood_shift (i : Site) (n : ℕ) (x : Site → P.menu.A) :
    likelihood W.copies ((around i n).erase i) x =
      shiftReading (s • i) (likelihood W.copies ((around 0 n).erase 0) (fun j => x (j+i))) := by
  funext σ
  rw [likelihood, around_shift, Finset.prod_image (fun j _ k _ he => add_right_cancel he)]
  exact Finset.prod_congr rfl fun j _ => congrArg (fun q => Law.mass q (x (j+i)))
    (W.shift_copies j i σ)

theorem conditional_shift (i : Site) (x : Site → P.menu.A) :
    W.conditional i x = W.conditional 0 (fun j => x (j+i)) := by
  ext b
  let y := fun j => x (j+i)
  refine tendsto_nhds_unique ((W.limit i (ExteriorBox.cube i) x b).congr ?_)
    (W.limit 0 (ExteriorBox.cube 0) y b)
  intro k
  have hm := shift_weightedMean ν (s • i) ((W.copies 0).locality b)
    (Instrument.likelihood_local W.copies ((around 0 k).erase 0) y)
  have he : (fun σ => ((W.copies i).kernel σ).mass b) =
      shiftReading (s • i) (fun σ => ((W.copies 0).kernel σ).mass b) := by
    funext σ
    exact congrArg (fun q => Law.mass q b) (by simpa using W.shift_copies 0 i σ)
  change weightedMean ν (likelihood W.copies ((around i k).erase i) x)
      (fun σ => ((W.copies i).kernel σ).mass b) = _
  rw [W.likelihood_shift, he]
  exact hm

theorem conditional_flip (i : Site) (x : Site → P.menu.A) (b : P.menu.A) :
    (W.conditional i (P.menu.flip ∘ x)).mass (P.menu.flip b) = (W.conditional i x).mass b := by
  let E := ExteriorBox.cube i
  refine tendsto_nhds_unique ((W.limit i E (P.menu.flip ∘ x) (P.menu.flip b)).congr ?_)
    (W.limit i E x b)
  intro k
  have hl := Instrument.likelihood_local W.copies (E.cells k) (P.menu.flip ∘ x)
  have hn := (hl.product ((W.copies i).locality (P.menu.flip b))).integral_reversal ν
  have hd := hl.integral_reversal ν
  simp only [likelihood, Function.comp_apply, W.copies_flip] at hn hd
  exact congrArg₂ (· / ·) hn.symm hd.symm

end UniqueCFT.Report.Allowed
end

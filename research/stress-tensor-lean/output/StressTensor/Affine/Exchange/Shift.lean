module

public import StressTensor.Affine.Exchange.Input

/-! Translation of the full two-mask table. Both priorities and the
precision profile are translated together. The old computation domain
need not be centered at either of the distinguished cells. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open MeasureTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal shiftReading)
open UniqueCFT.Report.Response (size)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)

variable (ν : CriticalState) (D : Finset Site) (s t : ℕ) (x y : Site)

theorem centers_add :
    ∀ i, i ∈ centers D s x ↔ i ∈ centers (translate y D) s (x+y) := by
  intro i
  simp only [centers, Finset.mem_insert, Finset.mem_image, mem_translate]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z+y, by simpa using hz, by rw [add_sub_add_right_eq_sub]⟩
  rintro ⟨z,hz,rfl⟩
  exact ⟨z-y,hz,by rw [sub_sub, add_comm y x]⟩

def addedLabel : Label D s x ≃ Label (translate y D) s (x+y) :=
  Equiv.subtypeEquiv (Equiv.refl _) (centers_add D s x y)

theorem added_label (i : ↥D) :
    label (translate y D) s (x+y) (shiftIndex D y i) = addedLabel D s x y (label D s x i) := by
  apply Subtype.ext
  change UniqueCFT.Report.Response.Block.owner s (i.val + y - (x+y)) =
    UniqueCFT.Report.Response.Block.owner s (i.val-x)
  rw [add_sub_add_right_eq_sub]

theorem centered_shift (b : Site → ℝ) (A : Tensor) (S : Finset ↥D) (σ : SpinConfiguration) :
    centered ν D b S (velocity A 0) (fun z => σ (z+y)) =
      centered ν (translate y D) (fun z => b (z-y))
        (S.map (shiftIndex D y).toEmbedding) (velocity A y) σ := by
  have hv : (fun z => velocity A 0 (z-y)) = velocity A y := by
    funext z
    simp only [velocity, sub_zero]
  rw [centered_apply, centered_apply, ← (shift_covariance ν b (velocity A 0) 0 D y).spin
    (meanScore_local ν D b (velocity A 0) 0 S)]
  have he (τ) := meanScore_shift ν b (velocity A 0) 0 S y τ
  rw [hv] at he
  exact congrArg₂ (· - ·) (he σ) (integral_congr_ae (Filter.Eventually.of_forall he))

theorem entry_shift (m : Mode) (A : Tensor) :
    shiftReading y (entry ν m D s t A x) =
      mixed ν m (translate y D) s t (x+y) y (velocity A y) := by
  funext σ
  let w := m.width s t
  let p := label D w x
  let q := label D t 0
  let p' := label (translate y D) w (x+y)
  let q' := label (translate y D) t y
  let e := addedLabel D w x y
  let f := shiftLabel D t y
  have he (i) : p' (shiftIndex D y i) = e (p i) := added_label _ _ _ _ i
  have hf (i) : q' (shiftIndex D y i) = f (q i) := (label_shift _ _ _ i).symm
  refine double_relabel (table ν m D s t p q) (table ν m (translate y D) s t p' q') e f
    (u := velocity A 0) (v := velocity A y) (σ := fun z => σ (z+y)) (τ := σ)
    ?_ (origin D w x) (origin D t 0)
  intro P Q
  have hp := visible_map p p' _ e he P
  have hq := visible_map q q' _ f hf Q
  have hb := level_map q q' (low ν s t) (high ν s t) (shiftIndex D y) f hf
    (fun z => z-y) (fun _ => mem_translate) (fun i => add_sub_cancel_right i.val y) Q
  clear he hf
  cases m
  · simp only [table, grid, centered_shift ν D y, Finset.map_inter, hp, hq]
    rfl
  simp only [table, precision, centered_shift ν D y, hp, hb]

theorem translate_cancel : translate y (translate (-y) D) = D := by
  ext z
  simp only [mem_translate, sub_neg_eq_add, sub_add_cancel]

theorem mixed_recenter (m : Mode) (A : Tensor) :
    mixed ν m D s t x y (velocity A y) =
      shiftReading y (entry ν m (translate (-y) D) s t A (x-y)) := by
  rw [entry_shift, translate_cancel, sub_add_cancel]

theorem size_shift_difference {F G : Reading} {D' : Finset Site}
    (hf : SpinLocal D F) (hg : SpinLocal D' G) (y : Site) :
    size ν (shiftReading y F - shiftReading y G) = size ν (F - G) := by
  have hl : SpinLocal (D ∪ D') (F-G) := by
    intro σ τ e
    exact congrArg₂ (· - ·) ((hf.mono Finset.subset_union_left) σ τ e)
      ((hg.mono Finset.subset_union_right) σ τ e)
  exact hl.abs.integral_translate ν y

end StressTensor.Affine.Exchange
end

module

public import UniqueCFT.Observation.TelescopeGrid
public import UniqueCFT.Observation.MaskReflection
public import UniqueCFT.Observation.CellMixing

/-! Locality, parity and size of the corrected observable on the physical
grid. The finite family of masks allows all almost-sure equalities to be
used simultaneously. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Tiling.MaskedContrast

open MeasureTheory Finset

variable {N M K : ℕ} {Ω : Type*} (D : MaskedContrast N M K Ω)

/-- If two inputs agree for all masked local evaluations, the priority
average uses only their common local data. In particular this applies to
a simultaneous spin and noise flip for even likelihoods. -/
theorem correctedIncrement_congr (p : ↥(grid N K)) {x y : Ω}
    (h : ∀ E : Set Space, MeasurableSet E → D.corrected p E y = D.corrected p E x) :
    D.correctedIncrement p y = D.correctedIncrement p x := by
  apply averageIncrement_congr
  intro S _
  simp only [cellIncrement, Pi.sub_apply, Function.comp_apply,
    h _ (measurableSet_gridMask_region _ _)]

/-- The corrected signed contrast reverses under reflection on an
ordinary local window. The two likelihoods in any one increment use
the same two masked observations. -/
theorem correctedIncrement_reflect (hN : 0 < N) (a : Fin 3) (p : ↥(grid N K))
    (ho : p.val.2 ∈ ordinary N M p.val.1) {x y : Ω}
    (h : ∀ E G : Set Space, MeasurableSet E → MeasurableSet G →
      (∀ᵐ u ∂volume.restrict (Window (width N p.val.1) M p.val.2),
        reflect a (width N p.val.1) p.val.2 u ∈ G ↔ u ∈ E) →
      D.corrected p G y = -D.corrected p E x) :
    D.correctedIncrement p y = -D.correctedIncrement p x := by
  apply averageIncrement_reflect _ p (gridMirror a p ho) (gridMirror_self a p ho)
  intro S _
  have he : insert p (S.map (gridMirror a p ho).toEmbedding) =
      (insert p S).map (gridMirror a p ho).toEmbedding := by
    rw [map_insert, Equiv.coe_toEmbedding, gridMirror_self]
  have hm (T : Finset ↥(grid N K)) :=
    h _ _ (measurableSet_gridMask_region _ _) (measurableSet_gridMask_region _ _)
      (gridMask_mirror_ae hN a p ho T)
  simp only [cellIncrement, he, Pi.sub_apply, Function.comp_apply, hm, neg_sub_neg, neg_sub]

variable [MeasurableSpace Ω] {μ : Measure Ω} {A d : ℝ}

/-- Evenness under a simultaneous change of sign of the three inputs,
allowing exceptional sets that depend on the deterministic mask. -/
theorem correctedIncrement_even_ae (p : ↥(grid N K)) (flip : Ω → Ω)
    (h : ∀ E : Set Space, MeasurableSet E →
      ∀ᵐ x ∂μ, D.corrected p E (flip x) = D.corrected p E x) :
    ∀ᵐ x ∂μ, D.correctedIncrement p (flip x) = D.correctedIncrement p x := by
  have ht := ae_all_iff.mpr fun S => h _ (measurableSet_gridMask_region M (N := N) (K := K) S)
  filter_upwards [ht] with x hx
  apply averageIncrement_congr
  intro S _
  simp only [cellIncrement, Pi.sub_apply, Function.comp_apply, hx]

/-- The true three-input observable is reflection odd almost surely
whenever the local likelihood exchange holds for each deterministic mask. -/
theorem correctedIncrement_reflect_ae (hN : 0 < N) (a : Fin 3) (p : ↥(grid N K))
    (ho : p.val.2 ∈ ordinary N M p.val.1) (R : Ω → Ω)
    (h : ∀ E G : Set Space, MeasurableSet E → MeasurableSet G →
      (∀ᵐ u ∂volume.restrict (Window (width N p.val.1) M p.val.2),
        reflect a (width N p.val.1) p.val.2 u ∈ G ↔ u ∈ E) →
      ∀ᵐ x ∂μ, D.corrected p G (R x) = -D.corrected p E x) :
    ∀ᵐ x ∂μ, D.correctedIncrement p (R x) = -D.correctedIncrement p x := by
  have ht := ae_all_iff.mpr fun S =>
    h _ _ (measurableSet_gridMask_region _ _) (measurableSet_gridMask_region _ _)
      (gridMask_mirror_ae hN a p ho S)
  filter_upwards [ht] with x hx
  apply averageIncrement_reflect _ p (gridMirror a p ho) (gridMirror_self a p ho)
  intro S _
  have he : insert p (S.map (gridMirror a p ho).toEmbedding) =
      (insert p S).map (gridMirror a p ho).toEmbedding := by
    rw [map_insert, Equiv.coe_toEmbedding, gridMirror_self]
  simp only [cellIncrement, he, Pi.sub_apply, Function.comp_apply, hx, neg_sub_neg, neg_sub]

theorem memLp_correctedIncrement (p : ↥(grid N K))
    (hL : ∀ S, MemLp (D.corrected p ((gridMask N M K).region S)) 2 μ) :
    MemLp (D.correctedIncrement p) 2 μ :=
  memLp_averageIncrement (L := D.corrected p ∘ (gridMask N M K).region) hL p

/-- The local deformation estimate for a single masked observation gives
the required bound on the averaged increment in the original units. -/
theorem integral_sq_correctedIncrement_le (s : Scale) (p : ↥(grid N K))
    (hL : ∀ S, MemLp (D.corrected p ((gridMask N M K).region S)) 2 μ)
    (hd : 0 < d)
    (h : ∀ S, (∫ x, D.corrected p ((gridMask N M K).region S) x ^ 2 ∂μ) ≤
      (A * (s.M ^ 5 * (d / s.N * s.h) ^ (1 - s.δ))) ^ 2) :
    (∫ x, D.correctedIncrement p x ^ 2 ∂μ) ≤ (2 * s.h * (A * s.strength d)) ^ 2 := by
  refine (integral_sq_averageIncrement_of_masks_le
    (L := D.corrected p ∘ (gridMask N M K).region) hL p h).trans_eq ?_
  rw [← s.strength_scale hd]
  ring

end UniqueCFT.Observation.Tiling.MaskedContrast
end

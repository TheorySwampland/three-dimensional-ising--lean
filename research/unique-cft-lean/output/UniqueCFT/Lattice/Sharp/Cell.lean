module

public import UniqueCFT.Lattice.Sharp.Projection

/-!
# Cell projection of orthogonal observations

The observation sites need not exhaust the model. A cell label specifies
a partition of the observed sites. Its sufficient scalar statistic is the
sum of the reported coordinates divided by the square root of cell size.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sharp

open scoped RealInnerProductSpace
open UniqueCFT.Observation

variable {ι κ Ω E : Type*} [Fintype ι] [DecidableEq κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Physical sites assigned to a given cell. -/
def cell (π : ι → κ) (k : κ) := Finset.univ.filter fun i => π i = k

/-- Average at the label of a specified site. -/
def cellMean (π : ι → κ) (f : ι → ℝ) (i : ι) : ℝ :=
  (∑ j ∈ cell π (π i), f j) / (cell π (π i)).card

/-- Site variables after removing within-cell fluctuations. -/
def smooth (π : ι → κ) (X : ι → Ω → ℝ) (i : ι) (σ : Ω) : ℝ :=
  cellMean π (fun j => X j σ) i

/-- The finite report in coordinates indexed by the cells. -/
def readout (π : ι → κ) (a : ℝ) (X : ι → Ω → ℝ) (σ : Ω) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 (fun k => a * (∑ i ∈ cell π k, X i σ) / Real.sqrt (cell π k).card)

variable (π : ι → κ)

@[simp] theorem mem_cell {k : κ} {i : ι} : i ∈ cell π k ↔ π i = k := by simp [cell]

theorem cell_card_pos (i : ι) : 0 < ((cell π (π i)).card : ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, (mem_cell π).mpr rfl⟩)

theorem cellMean_eq (f : ι → ℝ) {i j : ι} (h : π i = π j) :
    cellMean π f i = cellMean π f j := by rw [cellMean, cellMean, h]

theorem cellMean_const (c : ℝ) (i : ι) : cellMean π (fun _ => c) i = c := by
  rw [cellMean, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ (cell_card_pos π i).ne']

theorem cellMean_sub (f g : ι → ℝ) (i : ι) :
    cellMean π (fun j => f j - g j) i = cellMean π f i - cellMean π g i := by
  rw [cellMean, cellMean, cellMean, Finset.sum_sub_distrib, sub_div]

theorem cellMean_idem (f : ι → ℝ) (i : ι) :
    cellMean π (cellMean π f) i = cellMean π f i := by
  refine Eq.trans ?_ (cellMean_const π (cellMean π f i) i)
  unfold cellMean
  congr 1
  exact Finset.sum_congr rfl fun j hj => cellMean_eq π f ((mem_cell π).mp hj)

/-- The averaging matrix is self-adjoint for counting measure. -/
theorem cellMean_adjoint (f g : ι → ℝ) :
    (∑ i, cellMean π f i * g i) = ∑ i, f i * cellMean π g i := by
  simp only [cellMean, Finset.sum_div, Finset.sum_mul, Finset.mul_sum, cell, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : π i = π j
  · simp [h, div_mul_eq_mul_div, mul_div_assoc]
  · simp [h, Ne.symm h]

variable {π} {v : ι → E} {a : ℝ} (X : ι → Ω → ℝ)

theorem smooth_projects (hv : Signal.Orthogonal v) (ha : ∀ i, ‖v i‖ = a) (π : ι → κ) :
    Projects (Signal.linear v X) (Signal.linear v (smooth π X)) := by
  intro σ τ
  rw [hv.inner_linear_linear, hv.inner_linear_linear]
  simp only [ha, mul_assoc, ← Finset.mul_sum]
  congr 1
  have h := cellMean_adjoint π (fun i => X i σ) (cellMean π (fun i => X i τ))
  simp only [cellMean_idem] at h
  exact h.symm

variable [Fintype κ]

/-- Map normalized cell totals back to orthogonal site directions. -/
def spread (π : ι → κ) (v : ι → E) (a : ℝ) : EuclideanSpace ℝ κ →ₗ[ℝ] E where
  toFun y := ∑ i, (y (π i) / (a * Real.sqrt (cell π (π i)).card)) • v i
  map_add' y z := by simp only [PiLp.add_apply, add_div, add_smul, Finset.sum_add_distrib]
  map_smul' t y := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul,
      mul_div_assoc]

theorem spread_norm (hπ : Function.Surjective π) (hv : Signal.Orthogonal v)
    (ha : ∀ i, ‖v i‖ = a) (ha' : 0 < a) (y : EuclideanSpace ℝ κ) :
    ‖spread π v a y‖ = ‖y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖∑ i, (y (π i) / (a * Real.sqrt (cell π (π i)).card)) • v i‖ ^ 2 = _
  rw [hv.norm_sum_sq, EuclideanSpace.norm_sq_eq]
  rw [← Finset.sum_fiberwise Finset.univ π]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : 0 < ((cell π k).card : ℝ) := by
    obtain ⟨i, rfl⟩ := hπ k
    exact cell_card_pos π i
  calc
    _ = ∑ _i ∈ cell π k, a^2 * (y k / (a * Real.sqrt (cell π k).card))^2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ha, (mem_cell π).mp hi]
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, div_pow, mul_pow, Real.sq_sqrt hk.le,
        Real.norm_eq_abs, sq_abs]
      field_simp

/-- A surjective partition yields an isometric embedding of all cell
coordinates, even if the ambient observation space has extra directions. -/
def cellEmbedding (hπ : Function.Surjective π) (hv : Signal.Orthogonal v)
    (ha : ∀ i, ‖v i‖ = a) (ha' : 0 < a) : EuclideanSpace ℝ κ →ₗᵢ[ℝ] E :=
  ⟨spread π v a, spread_norm hπ hv ha ha'⟩

theorem cellEmbedding_readout (hπ : Function.Surjective π) (hv : Signal.Orthogonal v)
    (ha : ∀ i, ‖v i‖ = a) (ha' : 0 < a) :
    cellEmbedding hπ hv ha ha' ∘ readout π a X = Signal.linear v (smooth π X) := by
  funext σ
  change (∑ i, (readout π a X σ (π i) / (a * Real.sqrt (cell π (π i)).card)) • v i) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := cell_card_pos π i
  have hs := Real.sqrt_pos.mpr h
  simp only [readout, WithLp.ofLp_toLp, smooth, cellMean]
  congr 1
  field_simp
  rw [Real.sq_sqrt h.le]

end UniqueCFT.Sharp

end

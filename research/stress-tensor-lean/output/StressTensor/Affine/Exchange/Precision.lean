module

public import StressTensor.Affine.Exchange.Rows

/-! Interpolation between the two detector strengths on the second grid.
Empty and full masks recover exactly the two original deterministic
strengths, even at the boundary of the finite computation domain. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Local (doubleIncrement)
open UniqueCFT.Report.Response.Block (owner)

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
  {κ' : Type*} [Fintype κ'] [DecidableEq κ']
  {D D' : Finset Site} {s t : ℕ}

/-- On D the mask is precisely the set of selected cells. The convention
outside D makes the empty and full cases literal as functions on sites. -/
def level (q : ↥D → κ) (lo hi : ℝ) (Q : Finset κ) (x : Site) : ℝ :=
  if hx : x ∈ D then (if q ⟨x,hx⟩ ∈ Q then hi else lo)
  else (if Q = Finset.univ then hi else lo)

theorem level_apply (q : ↥D → κ) (lo hi : ℝ) (Q : Finset κ) (x : ↥D) :
    level q lo hi Q x.val = if q x ∈ Q then hi else lo := by
  rw [level, dite_eq_left x.property]

@[simp] theorem level_full (q : ↥D → κ) (lo hi : ℝ) :
    level q lo hi Finset.univ = fun _ => hi := by
  funext x
  by_cases h : x ∈ D <;> simp [level,h]

@[simp] theorem level_empty [Nonempty κ] (q : ↥D → κ) (lo hi : ℝ) :
    level q lo hi ∅ = fun _ => lo := by
  funext x
  by_cases h : x ∈ D <;> simp [level,h]

/-- Transporting an observation permutes the mask and its intensity
at once. The input sites can belong to different finite boxes. -/
theorem level_map (q : ↥D → κ) (q' : ↥D' → κ') (lo hi : ℝ)
    (a : ↥D ≃ ↥D') (e : κ ≃ κ') (he : ∀ i, q' (a i) = e (q i))
    (f : Site → Site) (hf : ∀ x, x ∈ D' ↔ f x ∈ D) (ha : ∀ i, f (a i).val = i.val)
    (Q : Finset κ) :
    level q' lo hi (Q.map e.toEmbedding) = fun x => level q lo hi Q (f x) := by
  funext x
  by_cases hx : x ∈ D'
  · obtain ⟨i, heq⟩ := a.surjective ⟨x,hx⟩
    rw [← show (a i).val = x from congrArg Subtype.val heq, ha, level_apply, level_apply]
    simp [he]
  · have hfx := mt (hf x).mpr hx
    have hu : Q.map e.toEmbedding = Finset.univ ↔ Q = Finset.univ := by
      rw [Finset.eq_univ_iff_forall, Finset.eq_univ_iff_forall]
      exact ⟨fun h y => by simpa using h (e y), fun h y => by simpa using h (e.symm y)⟩
    simp only [level, dite_eq_right hx, dite_eq_right hfx, hu]

def precisionEntry (ν : CriticalState) (r s : ℕ) (lo hi : ℝ) (A : Tensor) (x : Site) :
    Reading :=
  doubleIncrement
    (precision ν (box r) (label (box r) s x) (level (label (box r) s 0) lo hi))
    (origin (box r) s x) (origin (box r) s 0) (velocity A 0)

theorem precisionEntry_reflect (ν : CriticalState) (r : ℕ) (hs : Odd s) (lo hi : ℝ)
    (A : Tensor) (x : Site) (σ : SpinConfiguration) :
    precisionEntry ν r s lo hi A x (σ ∘ Neg.neg) = precisionEntry ν r s lo hi A (-x) σ := by
  have hy : (0 : Site) = -0 := neg_zero.symm
  let c := level (label (box r) s 0) lo hi
  have hc (Q : Finset (Label (box r) s 0)) :
      c (Q.map (reflectedLabel r hs hy).toEmbedding) = fun i => c Q (-i) :=
    level_map _ _ lo hi (reflectedSite r) _ (reflected_label r hs hy) Neg.neg
      (symmetric_box r) (fun i => neg_neg i.val) Q
  have he := precision_inversion ν (symmetric_box r) A
    (label (box r) s x) (label (box r) s (-x)) c c (reflectedLabel r hs rfl)
    (reflectedLabel r hs hy) (reflected_label r hs rfl) hc
    (origin (box r) s x) (origin (box r) s 0) σ
  rw [reflected_origin, reflected_origin] at he
  exact he

/-- The precision change shares its row and column grid. In coordinates
relative to the column, only centers s • i occur. -/
theorem precision_column (ν : CriticalState) (r : ℕ) (hs : Odd s)
    (lo hi : ℝ) (A : Tensor) (L : ℕ) :
    LocalColumn ν r 0 (fun i : ↥(box L) => s • i.val)
      (fun i => precisionEntry ν r s lo hi A (s • i.val)) := by
  constructor
  · intro i
    rw [ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid.translate_zero]
    exact double_local _ (precision_local _ _ _ _) _ _ _
  · intro i
    exact precision_even _ _ _ _ _ _
  · intro i
    exact double_zero (precision_local _ _ _ _) (fun _ _ v => centered_mean _ _ _ _ v) _ _ _
  · refine ⟨reflectedSite L, fun i => ?_, fun i σ => ?_⟩
    · change s • -i.val = _
      rw [zero_sub, zero_add, smul_neg]
    simp only [zero_sub, zero_add]
    change _ = precisionEntry ν r s lo hi A (s • -i.val) σ
    rw [smul_neg]
    exact precisionEntry_reflect ν r hs lo hi A (s • i.val) σ

end StressTensor.Affine.Exchange
end

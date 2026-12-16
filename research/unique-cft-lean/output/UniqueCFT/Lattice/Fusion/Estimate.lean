module

public import UniqueCFT.Lattice.Fusion.Control
public import UniqueCFT.Analysis.Fusion.Average

/-!
# Comparing occupations in two sectors

A finite list of one- and two-visit bounds and comparison of the Laplace
transforms at one positive argument suffice. The argument and list
length depend only on the requested error and the diagonal bound.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

variable {Ω : Type*} {m : ℕ} {C δ : ℝ}

structure VisitBound (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (X : Fin m → Ω → ℝ) (C δ : ℝ) : Prop where
  mono : Monotone L
  diag : ∀ i, L (X i ^ 2) ≤ C
  pair : ∀ i j, i < j → L (X i * X j) ≤ L (X i) + δ

structure Concentrated (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (X : Fin m → Ω → ℝ) (C δ : ℝ) : Prop
    extends VisitBound L X C δ where
  mass : L 1 ≤ C
  first : ∀ i, L 1 - δ ≤ L (X i)

theorem estimate_visit {ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ (m : ℕ) (δ t : ℝ), 0 < m ∧ 0 < δ ∧ 0 < t ∧
      ∀ {Ω : Type*} (L N : (Ω → ℝ) →ₗ[ℝ] ℝ) (X : Fin m → Ω → ℝ),
      VisitBound L X C δ → Concentrated N X C δ → 0 ≤ paired X →
      L (fun ω => Real.exp (-(t * paired X ω))) ≤ N (fun ω => Real.exp (-(t * paired X ω))) →
      |L 1 - L (paired X)| ≤ ε := by
  obtain ⟨m, δ, t, hm, hd, ht, hu, hl⟩ := choose_precision hC hε
  refine ⟨m, δ, t, hm, hd, ht, ?_⟩
  intro Ω L N X hL hN hX h
  apply abs_le.mpr
  constructor
  · have he := paired_upper L hL.mono X hm hC.le hd.le hL.diag hL.pair
    linarith only [he, hu]
  · have hvar := paired_variance N hN.mono X hm hC.le hd.le hN.diag hN.pair hN.first
    have hb : N ((paired X - 1) ^ 2) ≤ 2 * δ + 2 * (C + C) / m :=
      hvar.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hN.mass) (by norm_num))
        (Nat.cast_nonneg _)))
    apply le_of_mul_le_mul_left _ ht
    exact (laplace_controls L N hL.mono hN.mono _ hX ht h).trans
      ((add_le_add (mul_le_mul_of_nonneg_left hN.mass (Real.exp_pos 1).le)
        (mul_le_mul_of_nonneg_left hb (by positivity))).trans hl)

def blend {ι : Type*} (I : Finset ι) (w : ι → ℝ)
    (N : ι → (Ω → ℝ) →ₗ[ℝ] ℝ) := ∑ i ∈ I, w i • N i

theorem blend_apply {ι : Type*} (I : Finset ι) (w : ι → ℝ)
    (N : ι → (Ω → ℝ) →ₗ[ℝ] ℝ) (X : Ω → ℝ) :
    blend I w N X = ∑ i ∈ I, w i * N i X := by
  simp [blend]

theorem blend_concentrated {ι : Type*} {I : Finset ι} {w : ι → ℝ}
    {N : ι → (Ω → ℝ) →ₗ[ℝ] ℝ} {X : Fin m → Ω → ℝ}
    {K : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ δ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hK : ∑ i ∈ I, w i ≤ K) (h : ∀ i ∈ I, Concentrated (N i) X C δ) :
    Concentrated (blend I w N) X (K * C) (K * δ) := by
  have htotal (u : ι → ℝ) (r : ℝ) (hr : 0 ≤ r) (hu : ∀ i ∈ I, u i ≤ r) :
      ∑ i ∈ I, w i * u i ≤ K * r := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hK hr)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hu i hi) (hw i hi)
  constructor
  · constructor
    · intro a b hab
      simp only [blend_apply]
      exact Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left ((h i hi).mono hab) (hw i hi)
    · intro j
      rw [blend_apply]
      exact htotal _ _ hc fun i hi => (h i hi).diag _
    · intro j k hj
      rw [← sub_le_iff_le_add', blend_apply, blend_apply, ← Finset.sum_sub_distrib]
      simp_rw [← mul_sub]
      exact htotal _ _ hd fun i hi => sub_le_iff_le_add'.mpr ((h i hi).pair j k hj)
  · rw [blend_apply]
    exact htotal _ _ hc fun i hi => (h i hi).mass
  · intro j
    rw [sub_le_comm, blend_apply, blend_apply, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    exact htotal _ _ hd fun i hi => sub_le_comm.mp ((h i hi).first _)

end UniqueCFT.Fusion

end

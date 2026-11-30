module

public import NonzeroQFT.ContactKernel
public import NonzeroQFT.ContactWickRadius
public import NonzeroQFT.SelectionSusceptibility
public import NonzeroQFT.SelectionTranslateSupport

/-! Uniform pointwise two-site bounds away from the diagonal on compact boxes. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- On each fixed physical box, the normalized two-site contribution has an
inverse-cube bound in the separation, uniformly over reciprocal integer meshes. -/
theorem CriticalState.exists_contactKernel_inverseCube_bound (ν : CriticalState) (R : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ), 0 < δ → ∀ N : ℕ, 0 < N →
      ∀ x ∈ box (R*N), ∀ y ∈ box (R*N),
        δ ≤ dist (latticePoint (N : ℝ)⁻¹ x) (latticePoint (N : ℝ)⁻¹ y) →
        contactKernel ν N x y ≤ (C / δ^3) * ((N : ℝ)⁻¹)^6 := by
  classical
  obtain ⟨K, hK, havg⟩ := ν.boxAverageBound
  obtain ⟨B, hB, hvar⟩ := ν.exists_susceptibility_le_normalization_sq (2*R)
  refine ⟨K * B, by positivity, ?_⟩
  intro δ hδ N hN x hx y hy hsep
  let n : ℝ := N
  let a := n⁻¹
  let Z := normalization ν selectionProbe a
  let r := latticeRadius (y - x)
  let L := (2*R)*N
  have hn : 0 < n := Nat.cast_pos.mpr hN
  have hZ : 0 < Z := (ν.selectionProbe_variance N hN
    (isMagnetizationAtMesh (inv_pos.mpr hn))).1
  have hsep' : δ * n ≤ (r : ℝ) := by
    apply (le_div_iff₀ hn).mp
    rw [latticeRadius_div_eq_norm_sub, ← dist_eq_norm, dist_comm]
    exact hsep
  have hr : 0 < (r : ℝ) := (mul_pos hδ hn).trans_le hsep'
  have hrL : r ≤ L := by
    apply Finset.sup_le
    intro i _
    have hxi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
    have hyi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hy i)
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, abs_le]
    simp only [L, Pi.sub_apply, Nat.cast_mul, Nat.cast_ofNat] at hxi hyi ⊢
    constructor <;> linarith
  have hχ : boxSusceptibility ν r ≤ boxSusceptibility ν L := by
    have hrL' : (r : ℤ) ≤ L := Nat.cast_le.mpr hrL
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun z _ _ => ν.spinCorrelation_nonneg z)
    intro z hz
    apply Fintype.mem_piFinset.mpr
    intro i
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hz i)
    exact Finset.mem_Icc.mpr ⟨(neg_le_neg hrL').trans hl, hu.trans hrL'⟩
  have hχ0 : 0 ≤ boxSusceptibility ν L :=
    Finset.sum_nonneg fun z _ => ν.spinCorrelation_nonneg z
  have hpoint : spinCorrelation ν (y - x) ≤ (K * B / δ^3) * Z^2 := by
    calc
      _ ≤ K * boxSusceptibility ν r / (r : ℝ)^3 := havg _ (Nat.cast_pos.mp hr)
      _ ≤ K * boxSusceptibility ν L / (r : ℝ)^3 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hχ hK.le) (by positivity)
      _ ≤ K * boxSusceptibility ν L / (δ*n)^3 :=
        div_le_div_of_nonneg_left (mul_nonneg hK.le hχ0) (by positivity)
          (pow_le_pow_left₀ (mul_nonneg hδ.le hn.le) hsep' _)
      _ = (K / δ^3) * (a^3 * boxSusceptibility ν L) := by
        dsimp only [a]
        field_simp [hδ.ne', hn.ne']
      _ ≤ (K / δ^3) * (B * Z^2) := mul_le_mul_of_nonneg_left (hvar N hN) (by positivity)
      _ = _ := by ring
  change (Z⁻¹ * a^3)^2 * spinCorrelation ν (y - x) ≤ (K*B/δ^3) * a^6
  calc
    _ ≤ (Z⁻¹ * a^3)^2 * ((K * B / δ^3) * Z^2) :=
      mul_le_mul_of_nonneg_left hpoint (sq_nonneg _)
    _ = _ := by field_simp [hZ.ne', hδ.ne']

/-- For a fixed compact box and positive physical separation, the normalized
two-site contribution is bounded uniformly by the product of the cell volumes. -/
theorem CriticalState.exists_contactKernel_separated_bound (ν : CriticalState) (R : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
      ∀ x ∈ box (R*N), ∀ y ∈ box (R*N),
        δ ≤ dist (latticePoint (N : ℝ)⁻¹ x) (latticePoint (N : ℝ)⁻¹ y) →
        contactKernel ν N x y ≤ C * ((N : ℝ)⁻¹)^6 := by
  obtain ⟨C, hC, H⟩ := ν.exists_contactKernel_inverseCube_bound R
  exact ⟨C / δ^3, by positivity, H δ hδ⟩

/-- The two-site insertion coefficient is uniformly bounded on each compact region
away from collisions, after removing the volume of the two cells. -/
theorem CriticalState.exists_contactKernel_separated_bound_of_norm (ν : CriticalState)
    (R δ : ℝ) (_hR : 0 < R) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ x y : Site,
      ‖latticePoint (N : ℝ)⁻¹ x‖ ≤ R → ‖latticePoint (N : ℝ)⁻¹ y‖ ≤ R →
      δ ≤ dist (latticePoint (N : ℝ)⁻¹ x) (latticePoint (N : ℝ)⁻¹ y) →
      contactKernel ν N x y ≤ C * ((N : ℝ)⁻¹)^6 := by
  obtain ⟨T, hT⟩ := exists_nat_ge R
  obtain ⟨C, hC, H⟩ := ν.exists_contactKernel_separated_bound T hδ
  exact ⟨C, hC, fun N hN x y hx hy => H N hN x
    (mem_box_mul_of_latticePoint_norm_le hN (hx.trans hT)) y
    (mem_box_mul_of_latticePoint_norm_le hN (hy.trans hT))⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit

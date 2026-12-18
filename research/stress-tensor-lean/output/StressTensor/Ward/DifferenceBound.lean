module

public import StressTensor.Ward.Envelope

/-! Deleting at least one magnetic leg in a ball of radius n costs
a power 9/4 of its physical radius. This bound is uniform in the center,
the detector width up to n and arbitrary overlaps of all other legs. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Observation (L2Bound)
open StressTensor.Contact (coarseSide coarseSide_pos coarseSide_bounds physicalBox)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ R a P C : ℝ} {s m n : ℕ} {D : Finset Site}
    {v : Fin m → Site → ℝ} {f : Fin m → RealTest}

theorem outside_zero (o : Site) (v : Fin m → Site → ℝ) : outside o 0 v = v := by
  funext i x
  simp [outside,farWeight]

theorem outside_le (hv : ∀ i x, x ∈ D → |v i x| ≤ P) (o : Site) (r : ℕ)
    (i : Fin m) (x : Site) (hx : x ∈ D) : |outside o r v i x| ≤ P := by
  unfold outside farWeight
  split
  · exact hv i x hx
  rw [abs_zero]
  exact (abs_nonneg _).trans (hv i x hx)

theorem outside_legs (h : Envelope ν D s (m+1) a P C)
    (hv : ∀ i x, x ∈ D → |v i x| ≤ P) (o : Site) (r : ℕ) (i : Fin m) :
    Leg ν D s (m+1) (outside o r v i) C :=
  h.full _ (outside_le hv o r i)

theorem outside_error (h : Envelope ν D s (m+1) a P C)
    (hv : ∀ i x, x ∈ D → |v i x| ≤ P) (o : Site) (hsn : s ≤ n)
    (hu : a*n ≤ 1) {r l : ℕ} (hr : r ≤ 2*n) (hl : l ≤ 2*n) (i : Fin m) :
    Leg ν D s (m+1) (outside o r v i - outside o l v i) (C * (a*n)^(9/4:ℝ)) := by
  rw [← mul_one C]
  refine h.near o n hsn hu _ 1 zero_lt_one ?_ ?_
  · intro x hx
    have hi := hv i x hx
    have hp := (abs_nonneg _).trans hi
    simp only [Pi.sub_apply, outside,farWeight,one_mul]
    split <;> split <;> simp [hi,hp]
  intro x _ hx
  simp [outside,farWeight,hr.trans hx.le,hl.trans hx.le]

def removalCost (m : ℕ) (C : ℝ) :=
  max 1 (max (Real.sqrt (readoutCost m) * C^m) (replacementCost m C * C))

theorem removalCost_pos (m : ℕ) (C : ℝ) : 0 < removalCost m C := lt_max_of_lt_left zero_lt_one

theorem outside_bound (hs : 0 < s) (h : Envelope ν D s (m+1) a P C)
    (hv : ∀ i x, x ∈ D → |v i x| ≤ P) (o : Site) (r : ℕ) :
    L2Bound (ν.val.toMeasure.prod (noise D))
      (probes D (Affine.strength ν s) (outside o r v)) (removalCost m C) := by
  have hh := probes_bound hs (outside_legs h hv o r)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hh
  exact hh.mono (le_trans (le_max_left ..) (le_max_right ..))

theorem outside_difference (ha : 0 < a) (hs : 0 < s) (h : Envelope ν D s (m+1) a P C)
    (hv : ∀ i x, x ∈ D → |v i x| ≤ P) (o : Site) (hsn : s ≤ n)
    (hu : a*n ≤ 1) {r l : ℕ} (hr : r ≤ 2*n) (hl : l ≤ 2*n) :
    L2Bound (ν.val.toMeasure.prod (noise D)) (fun x =>
      probes D (Affine.strength ν s) (outside o r v) x -
      probes D (Affine.strength ν s) (outside o l v) x) (removalCost m C * (a*n)^(9/4:ℝ)) := by
  have he := replacement_bound hs (outside_legs h hv o r) (outside_legs h hv o l)
    (outside_error h hv o hsn hu hr hl)
  rw [← mul_assoc] at he
  exact he.mono (mul_le_mul_of_nonneg_right
    (le_trans (le_max_right ..) (le_max_right ..)) (by positivity))

theorem Envelope.removal (ha : 0 < a) (hs : 0 < s)
    (h : Envelope ν D s (m+1) a P C) (hv : ∀ i x, x ∈ D → |v i x| ≤ P) :
    Removal ν D s v a (removalCost m C) := by
  have hb (x : Site) (_ : x ∈ D) := (Affine.strength_pos ν s hs x).ne'
  refine ⟨?_,?_,fun o r => spin_size (magnetic_bound hb (outside_bound hs h hv o r)),?_⟩
  · simpa only [outside_zero] using outside_bound hs h hv 0 0
  · intro o n hsn hu
    simpa only [outside_zero] using outside_difference ha hs h hv o hsn hu
      (Nat.zero_le _) (show n ≤ 2*n by omega)
  intro o n hsn hu
  exact spin_size (magnetic_difference_bound hb (outside_difference ha hs h hv o hsn hu
    (show n ≤ 2*n by omega) le_rfl))

theorem mesh_bound {M : ℝ} (ha : 0 < a) (z : ℝ → NormalizationFactor)
    (hf : ∀ i x, |f i x| ≤ M) (i : Fin m) (x : Site) :
    |weights z a f i x| ≤ ceiling a (z a) M := by
  have hz := (z a).property
  simp only [weights,meshWeight,ceiling,abs_mul,abs_of_pos hz,abs_of_pos (pow_pos ha 3)]
  exact mul_le_mul_of_nonneg_left (hf i _) (by positivity)

theorem removal (h : IsMagneticCFTLimit ν z μ W Δ) (hf : IsCompactFamily f) (hR : 1 ≤ R) :
    ∃ C > 0, ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ᶠ a in 𝓝[>] (0:ℝ),
      Removal ν (physicalBox R a) (coarseSide u a⁻¹) (weights z a f) a C := by
  have hz : IsCompactFamily (0 : Fin 3 → RealTest) := fun _ => HasCompactSupport.zero
  obtain ⟨_,M,hh⟩ := Contact.test_bound (strain_test hz) hf
  obtain ⟨C,_,hc⟩ := envelope h (Nat.succ_pos m) hR (zero_lt_one.trans_le hh.constant)
  refine ⟨_,removalCost_pos m C,?_⟩
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  filter_upwards [self_mem_nhdsWithin, ht.eventually_lt_const
    (show (0:ℝ) < 1/2 by norm_num)] with u hu hu'
  change 0 < u at hu
  change u < 1/2 at hu'
  filter_upwards [self_mem_nhdsWithin,hc,
    (tendsto_inv_nhdsGT_zero.const_mul_atTop hu).eventually (eventually_ge_atTop 2)]
    with a ha he hu''
  change 0 < a at ha
  have hsn : coarseSide u a⁻¹ ≤ ⌊R/a⌋₊ := by
    apply Nat.le_floor
    refine (coarseSide_bounds hu'').2.trans ?_
    rw [← mul_assoc,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hs := coarseSide_pos u a⁻¹
  exact Envelope.removal ha hs (he _ hs hsn) (fun i x _ => mesh_bound ha z hh.magnetic i x)

end StressTensor.Ward
end

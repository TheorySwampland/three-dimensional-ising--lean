module

public import NonGaussianQFT.Deletion.Surface
public import NonGaussianQFT.Scale.SurfaceBand
import NonzeroQFT.AtlasUpperCubeGeometry
import NonzeroQFT.SelectionGibbs

/-!
# A surface estimate for the axial correlation

The source tent has radius ⌊R/2⌋, so every relevant displacement at
the separating surface belongs to the box of radius R. Truncating the
convolution to those displacements gives the correct boundary values
and controls both its size and its variation by the susceptibility at R.
-/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

private def surfacePotential (ν : CriticalState) (R : ℕ) (x : Site) : ℝ :=
  ∑ z ∈ box R, tent (R / 2) (x - z) * spinCorrelation ν z

private theorem surfacePotential_bound (ν : CriticalState) (R : ℕ) (x : Site) :
    |surfacePotential ν R x| ≤ boxSusceptibility ν R := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [abs_mul, abs_of_nonneg (tent_nonneg _ _), abs_of_nonneg (ν.spinCorrelation_nonneg _)]
  exact mul_le_of_le_one_left (ν.spinCorrelation_nonneg _) (tent_le_one _ _)

private theorem surfacePotential_step (ν : CriticalState) {R t : ℕ} (hR : 32 ≤ R)
    (ht : 0 < t) (htr : t ≤ R) (i : Fin 3) (x : Site) :
    |surfacePotential ν R (x - Pi.single i 1) - surfacePotential ν R x| ≤
      3 / (t : ℝ) * boxSusceptibility ν R := by
  have hk : 0 < R / 2 := by omega
  have hk' : (1 : ℝ) / ((R / 2 : ℕ) : ℝ) ≤ 3 / (t : ℝ) := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr ht), one_mul]
    exact_mod_cast (show t ≤ 3 * (R / 2) by omega)
  rw [surfacePotential, surfacePotential, ← Finset.sum_sub_distrib, boxSusceptibility,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [← sub_mul, abs_mul, abs_of_nonneg (ν.spinCorrelation_nonneg _), sub_right_comm x]
  exact mul_le_mul_of_nonneg_right ((abs_tent_step_le hk i (x - z)).trans hk')
    (ν.spinCorrelation_nonneg _)

/-- In the inner half-box no contribution of the tent is lost when
truncating the displacement sum. -/
private theorem surfacePotential_eq (ν : CriticalState) {R : ℕ} {x : Site}
    (hx : latticeRadius x ≤ R / 2) :
    surfacePotential ν R x =
      ∑ y ∈ (tent (R / 2)).support, tent (R / 2) y * spinCorrelation ν (x - y) := by
  let e := (Equiv.subLeft x).toEmbedding
  have hsub : (tent (R / 2)).support.map e ⊆ box R := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
    change x - y ∈ box R
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
    have hxi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp
      (mem_box_iff_latticeRadius_le.mpr hx) i)
    have hyi := natAbs_lt_of_tent_ne_zero (Finsupp.mem_support_iff.mp hy) i
    rw [Pi.sub_apply]
    omega
  have hzero (z : Site) (_ : z ∈ box R) (hz : z ∉ (tent (R / 2)).support.map e) :
      tent (R / 2) (x - z) * spinCorrelation ν z = 0 := by
    have hn : x - z ∉ (tent (R / 2)).support :=
      fun h => hz (Finset.mem_map.mpr ⟨x - z, h, sub_sub_cancel x z⟩)
    rw [Finsupp.notMem_support_iff.mp hn, zero_mul]
  rw [surfacePotential, ← Finset.sum_subset hsub hzero, Finset.sum_map]
  refine Finset.sum_congr rfl fun y _ => ?_
  change tent (R / 2) (x - (x - y)) * spinCorrelation ν (x - y) = _
  rw [sub_sub_cancel]

private theorem surface_sizes {R s : ℕ} (hR : 32 ≤ R) (hs : s = R / 16) :
    (R : ℝ) ^ 6 ≤ 32 ^ 6 * ((box (s - 1)).card : ℝ) * ((box (2 * s) \ box s).card : ℝ) := by
  have hA : (s : ℝ) ^ 3 ≤ ((box (s - 1)).card : ℝ) := by
    rw [box_card_cast]
    gcongr
    exact_mod_cast (show s ≤ 2 * (s - 1) + 1 by omega)
  have hB : (s : ℝ) ^ 3 ≤ ((box (2 * s) \ box s).card : ℝ) := by
    have hsub : box s ⊆ box (2 * s) := fun _ hx =>
      mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hx).trans (by omega))
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub),
      box_card_cast, box_card_cast]
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) s, sq_nonneg (s : ℝ),
      show 0 ≤ (s : ℝ) ^ 3 by positivity]
  calc
    _ ≤ (32 * (s : ℝ)) ^ 6 := by
      gcongr
      exact_mod_cast (show R ≤ 32 * s by omega)
    _ = 32 ^ 6 * (s : ℝ) ^ 3 * (s : ℝ) ^ 3 := by ring
    _ ≤ _ := by gcongr

/-- Both regions lie well inside the source tent. For any two sites
on opposite sides, their ℓ¹ distance is at most R. -/
private theorem surface_sum_lower {ν : CriticalState} (m : SelectionMMS ν)
    {R s : ℕ} (hR : 32 ≤ R) (hs : s = R / 16) :
    (R : ℝ) ^ 6 * axialCorrelation ν R ≤
      (32 ^ 6 * 64 : ℝ) * (∑ x ∈ box (s - 1), ∑ y ∈ box (2 * s) \ box s,
        tent (R / 2) x * tent (R / 2) y * spinCorrelation ν (y - x)) := by
  have hg : 0 ≤ axialCorrelation ν R := ν.spinCorrelation_nonneg _
  have ht (z : Site) (hz : latticeRadius z ≤ 2 * s) : (1 : ℝ) / 8 ≤ tent (R / 2) z :=
    tent_ge_on_box_half (by omega) (mem_box_iff_latticeRadius_le.mpr (by omega))
  calc
    _ ≤ 32 ^ 6 * ((box (s - 1)).card : ℝ) * ((box (2 * s) \ box s).card : ℝ) *
        axialCorrelation ν R := mul_le_mul_of_nonneg_right (surface_sizes hR hs) hg
    _ = (32 ^ 6 * 64 : ℝ) * (∑ _x ∈ box (s - 1), ∑ _y ∈ box (2 * s) \ box s,
        (1 / 8) * (1 / 8) * axialCorrelation ν R) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx =>
        Finset.sum_le_sum fun y hy => ?_) (by norm_num)
      have hx' := mem_box_iff_latticeRadius_le.mp hx
      have hy' := mem_box_iff_latticeRadius_le.mp (Finset.mem_sdiff.mp hy).1
      have hdist : (∑ i, ((y - x) i).natAbs) ≤ R := by
        calc
          _ ≤ ∑ _i : Fin 3, 3 * s := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hxi : (x i).natAbs ≤ latticeRadius x := Finset.le_sup (f := fun j => (x j).natAbs) hi
            have hyi : (y i).natAbs ≤ latticeRadius y := Finset.le_sup (f := fun j => (y j).natAbs) hi
            exact (Int.natAbs_sub_le (y i) (x i)).trans (by omega)
          _ ≤ R := by simp; omega
      exact mul_le_mul
        (mul_le_mul (ht x (by omega)) (ht y hy') (by norm_num) (tent_nonneg _ _))
        ((m.antitone hdist).trans (m.lower _)) hg
        (mul_nonneg (tent_nonneg _ _) (tent_nonneg _ _))

/-- The separating-surface estimate at every thickness up to the
ambient radius. The source tent and its truncated potential use only
the susceptibility at the ambient radius. -/
theorem HasEnergyBound.exists_surface_bound {ν : CriticalState} (h : HasEnergyBound ν)
    (m : SelectionMMS ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ R t : ℕ, 32 ≤ R → 0 < t → t ≤ R →
      (R : ℝ) ^ 6 * axialCorrelation ν R ≤
        C * (R : ℝ) ^ 2 * boxSusceptibility ν R ^ 2 * (t : ℝ) / boxSusceptibility ν t := by
  obtain ⟨C, hC, hu⟩ := h.upper
  refine ⟨32 ^ 6 * 64 * C * (97 * 301), by positivity, ?_⟩
  intro R t hR ht htr
  let s := R / 16
  let v := surfaceExtension s t (surfacePotential ν R)
  have hsep := h.surface_le_energy s (box (s - 1)) (box (2 * s) \ box s) (tent (R / 2)) v
    (tent_nonneg _) (fun x hx => by
      have := mem_box_iff_latticeRadius_le.mp hx
      unfold s at *
      omega)
    (fun _ hy => lt_of_not_ge (mt mem_box_iff_latticeRadius_le.mpr (Finset.mem_sdiff.mp hy).2))
    (fun x hx => by
      unfold v
      rw [surfaceExtension_trace ht _ hx]
      exact surfacePotential_eq ν (by rw [hx]; unfold s; omega))
  have hcost := cost_surfaceExtension_le (show s ≤ R by unfold s; omega) ht htr
    (surfacePotential_bound ν R) (surfacePotential_step ν hR ht htr)
  have hχ : 0 ≤ boxSusceptibility ν t := Finset.sum_nonneg fun z _ => ν.spinCorrelation_nonneg z
  refine (surface_sum_lower m hR (show s = R / 16 from rfl)).trans ?_
  have hv := hu t ht v
  have hc := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcost hC.le) hχ
  exact (mul_le_mul_of_nonneg_left (hsep.trans (hv.trans hc))
    (by norm_num : (0 : ℝ) ≤ 32 ^ 6 * 64)).trans_eq (by ring)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice
end

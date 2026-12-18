module

public import StressTensor.Ward.Occupied

/-! Grid averaging including every boundary cell. The center of a
nonempty cell is within one lattice width of the observed region. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open StressTensor.Affine (Label Offset label center origin centers visible rowSite Row)
open UniqueCFT.Report.Response.Block (owner owner_mem cell_card cell_subset)
open StressTensor.Contact (physicalBox mem_physicalBox norm_physicalBox physical_norm)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open scoped BigOperators

variable {ν : CriticalState} {D T : Finset Site} {s : ℕ} {o : Site} {m : ℕ}
    {R a : ℝ} {z : ℝ → NormalizationFactor} {f : Fin m → RealTest} {U : Site → Variation}

theorem averaged_cover (hs : 0 < s) (hD : ∀ e : Offset s, e.val ∈ D)
    (hT : Finset.univ.image (rowSite D s) ⊆ T) :
    averaged ν D s z a f U = centeredSum ν D T s U (weights z a f) := by
  let F (x : Site) := anchored ν (Finset.Subset.refl D) s x (U x) (weights z a f)
  have hcard : Fintype.card (Offset s) = s^3 := (Fintype.card_coe _).trans (cell_card s)
  have hsum : (∑ x ∈ T, F x) = ∑ e : Offset s, ∑ j : Label D s e.val,
      F (center D s e.val j) := by
    rw [← Finset.sum_subset hT (fun x _ hx => unoccupied_zero ν hs hx _ _),
      Finset.sum_image (Affine.rowSite_injective D hs).injOn,Fintype.sum_sigma]
    rfl
  change _ = (s:ℝ)^(-3:ℝ) * ∑ x ∈ T, F x
  rw [averaged,Fintype.expect_eq_sum_div_card,hcard,Nat.cast_pow,div_eq_inv_mul,hsum,
    Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_ofNat]
  simp only [Experiment.based, Experiment.total, Function.comp_apply]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => ?_)
  let x := center D s e.val j
  refine (grid_pairing ν D s e.val z a f j (U x)).trans ?_
  apply integral_congr_ae
  refine .of_forall fun σ => integral_congr_ae (.of_forall fun w => ?_)
  exact congrArg (· * _) (move_fluctuation ν hs (hD e) j _ (U x) σ w)

theorem offsets_inside (hR : 1 ≤ R) (ha : 0 < a) (hsa : a*s ≤ 1)
    (e : Offset s) : e.val ∈ physicalBox R a := by
  apply mem_physicalBox ha
  rw [physical_norm ha]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (mem_box_iff_latticeRadius_le.mp (cell_subset s e.property))) ha.le).trans (hsa.trans hR)

theorem sites_inside (hR : 1 ≤ R) (ha : 0 < a) (hs : 0 < s) (hsa : a*s ≤ 1) :
    Finset.univ.image (rowSite (physicalBox R a) s) ⊆ physicalBox (2*R) a := by
  intro x hx
  obtain ⟨⟨e,j⟩,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨i,hi,he⟩ := occupied hs (offsets_inside hR ha hsa e) j
  have hh := owner_mem hs (i-center (physicalBox R a) s e.val j)
  rw [he] at hh
  have hu : latticeRadius (i - rowSite (physicalBox R a) s ⟨e,j⟩) ≤ s :=
    mem_box_iff_latticeRadius_le.mp (cell_subset _ hh)
  apply mem_physicalBox ha
  have hd := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu : (_:ℝ) ≤ s) ha.le
  rw [← UniqueCFT.Observation.site_distance ha] at hd
  rw [← dist_zero_left]
  refine (dist_triangle _ (latticePoint a i) _).trans ?_
  rw [dist_zero_left]
  exact
    ((add_le_add (norm_physicalBox ha (zero_le_one.trans hR) hi) (hd.trans (hsa.trans hR))).trans_eq
      (two_mul R).symm)

theorem averaged_all (hR : 1 ≤ R) (ha : 0 < a) (hs : 0 < s) (hsa : a*s ≤ 1) :
    averaged ν (physicalBox R a) s z a f U =
      centeredSum ν (physicalBox R a) (physicalBox (2*R) a) s U (weights z a f) :=
  averaged_cover hs (offsets_inside hR ha hsa) (sites_inside hR ha hs hsa)

end StressTensor.Ward
end

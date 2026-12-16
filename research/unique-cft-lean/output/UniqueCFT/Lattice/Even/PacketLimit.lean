module

public import UniqueCFT.Lattice.Even.Packet
public import UniqueCFT.Lattice.Even.Wick

/-! The initial reflection norms of separated spin packets are bounded
uniformly as the lattice spacing tends to zero. This does not assume a
power normalization or uniqueness of the field law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sampling

open Filter QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (reflectSite reflectSite_apply)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem indexedDensity_bound (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hK : RepresentsSeparatedMoments μ K) {z : ℕ → ι → Site} {x : ι → Point 2}
    (hx : Function.Injective x)
    (hz : ∀ i, Tendsto (fun n => latticePoint (mesh n) (z n i)) atTop (𝓝 (x i))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, |indexedDensity ν p (mesh n) (z n)| ≤ C := by
  have hb (i j : ι) : ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, i ≠ j →
      D⁻¹ ≤ ‖latticePoint (mesh n) (z n j) - latticePoint (mesh n) (z n i)‖ ∧
      ‖latticePoint (mesh n) (z n j) - latticePoint (mesh n) (z n i)‖ ≤ D := by
    by_cases hij : i = j
    · exact ⟨1, one_pos, Eventually.of_forall fun _ h => False.elim (h hij)⟩
    have hd := norm_sub_pos_iff.mpr (hx.ne (Ne.symm hij))
    have ht := ((hz j).sub (hz i)).norm
    let r := ‖x j - x i‖
    have hr : 0 < r / 2 := by unfold r; positivity
    refine ⟨max (r/2)⁻¹ (r+1), lt_max_of_lt_left (inv_pos.mpr hr), ?_⟩
    filter_upwards [ht.eventually_const_le (show r / 2 < r by linarith),
      ht.eventually_le_const (show r < r + 1 by linarith)] with n h₁ h₂
    exact fun _ => ⟨((inv_le_iff_one_le_mul₀ (lt_max_of_lt_left (inv_pos.mpr hr))).mpr
      ((inv_le_iff_one_le_mul₀' hr).mp (le_max_left _ _))).trans h₁, h₂.trans (le_max_right _ _)⟩
  choose D hpos hD using hb
  obtain ⟨B, hB⟩ := (Set.finite_range (fun w : ι × ι => D w.1 w.2)).bddAbove
  let L := max 1 B
  have hl : 0 < L := lt_max_of_lt_left zero_lt_one
  have hd (i j) : D i j ≤ L := (hB (Set.mem_range_self (i, j))).trans (le_max_right _ _)
  obtain ⟨C, hc, hbound⟩ := spinMomentDensity_bound (ν := ν) hμ hK (Fintype.card ι)
    (inv_pos.mpr hl) hl
  let e := (Fintype.equivFin ι).symm
  refine ⟨C, hc, ?_⟩
  filter_upwards [hbound, eventually_all.mpr fun i => eventually_all.mpr (hD i)]
    with n hn h
  rw [← indexedDensity_equiv ν p (mesh n) (z n) e, indexedDensity_fin]
  refine hn _ (fun i j hij => ?_) (fun i j hij => ?_)
  · have hlow := (h (e i) (e j) (e.injective.ne hij)).1
    exact (inv_anti₀ (hpos (e i) (e j)) (hd _ _)).trans hlow
  · exact (h _ _ (e.injective.ne hij)).2.trans (hd _ _)

/-- The continuum image of the coordinate reflection. -/
def reflectPoint (d : Fin 3) (x : Point 2) : Point 2 := Function.update x d (-x d)

theorem reflectPoint_invol (d : Fin 3) (x : Point 2) :
    reflectPoint d (reflectPoint d x) = x := by
  funext i
  by_cases hi : i = d <;> simp [reflectPoint, hi]

theorem tendsto_reflectSite {z : ℕ → Site} {x : Point 2}
    (hz : Tendsto (fun n => latticePoint (mesh n) (z n)) atTop (𝓝 x)) (d : Fin 3) :
    Tendsto (fun n => latticePoint (mesh n) (reflectSite d (z n))) atTop
      (𝓝 (reflectPoint d x)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  have hi := tendsto_pi_nhds.mp hz i
  by_cases hid : i = d
  · subst i
    simpa only [latticePoint, reflectSite_apply, Function.update_self, Int.cast_neg, mul_neg,
      reflectPoint] using hi.neg
  · simpa only [latticePoint, reflectSite_apply, Function.update_of_ne hid, reflectPoint] using hi

omit [Fintype ι] in
private theorem reflected_injective {x : ι → Point 2} {d : Fin 3}
    (hx : Function.Injective x) (hp : ∀ i, 0 < x i d) :
    Function.Injective (Sum.elim (reflectPoint d ∘ x) x) := by
  have hne (i j : ι) : reflectPoint d (x i) ≠ x j := by
    intro he
    have h := congrFun he d
    simp only [reflectPoint, Function.update_self] at h
    linarith only [h, hp i, hp j]
  rintro (i | i) (j | j) he
  · exact congrArg Sum.inl (hx ((show Function.Involutive (reflectPoint d) from
      reflectPoint_invol d).injective he))
  · exact False.elim (hne i j he)
  · exact False.elim (hne j i he.symm)
  · exact congrArg Sum.inr (hx he)

theorem reflectedDensity_bound (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hK : RepresentsSeparatedMoments μ K) {z : ℕ → ι → Site} {x : ι → Point 2}
    {d : Fin 3} (hx : Function.Injective x) (hp : ∀ i, 0 < x i d)
    (hz : ∀ i, Tendsto (fun n => latticePoint (mesh n) (z n i)) atTop (𝓝 (x i))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |indexedDensity ν p (mesh n) (packetPair d (z n) (z n) 0 0)| ≤ C := by
  refine indexedDensity_bound (ν := ν) hμ hK (reflected_injective hx hp) ?_
  rintro (i | i)
  · simpa only [packetPair, Nat.cast_zero, Pi.single_zero, add_zero, Sum.elim_inl,
      Function.comp_apply] using tendsto_reflectSite (hz i) d
  · simpa only [packetPair, Nat.cast_zero, Pi.single_zero, add_zero, Sum.elim_inr] using hz i

end UniqueCFT.Sampling
end

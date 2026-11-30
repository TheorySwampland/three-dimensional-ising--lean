module

public import NonzeroQFT.PlusBoxLimitRestrictionBonds
public import NonzeroQFT.PlusBoxLimitRestrictionConfig
public import NonzeroQFT.TorusBoundaryComparison
public import NonzeroQFT.TorusBoxConditionalSum

/-! The plus-boundary origin magnetization decreases when the box grows. The bonds
touching the inner box give its conditional Gibbs weight, with the outer spins fixed.
The remaining bonds depend only on the annulus configuration. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open scoped BigOperators

theorem plusBoxBonds_subset {r R : ℕ} (h : r ≤ R) : plusBoxBonds r ⊆ plusBoxBonds R := by
  intro e he
  exact mem_plusBoxBonds.mpr ((mem_plusBoxBonds.mp he).imp
    (fun hx => box_subset_of_radius_le h hx) (fun hx => box_subset_of_radius_le h hx))

/-- The part of the outer weight contributed by bonds disjoint from the inner box. -/
def plusBoxAnnulusFactor (r R : ℕ) (β : ℝ) (b : Site → ℝ) : ℝ :=
  Real.exp (β * ∑ e ∈ plusBoxBonds R \ plusBoxBonds r, b e.1 * b (boxBondTarget e))

theorem plus_weight_eq_annulus_mul {r R : ℕ} (hrR : r ≤ R) (β : ℝ) (b : Site → ℝ)
    (τ : BoxConfig R) (σ : BoxConfig r)
    (hspin : ∀ x, localSpin .plus τ x = boxExteriorSpin r b σ x) :
    weight β .plus τ = plusBoxAnnulusFactor r R β b * boxExteriorWeight r β b σ := by
  classical
  rw [plus_weight_eq_bonds, boxExteriorWeight_eq_bonds, plusBoxAnnulusFactor, ← Real.exp_add, ← mul_add]
  apply congrArg (fun z : ℝ => Real.exp (β * z))
  let F (e : BoxBond) := localSpin .plus τ e.1 * localSpin .plus τ (boxBondTarget e)
  change ∑ e ∈ plusBoxBonds R, F e = _
  rw [← Finset.sum_sdiff (f := F) (plusBoxBonds_subset hrR)]
  congr 1
  · apply Finset.sum_congr rfl
    intro e he
    have h := Finset.mem_sdiff.mp he
    have ho : e.1 ∉ box r ∧ boxBondTarget e ∉ box r := not_or.mp (mt mem_plusBoxBonds.mpr h.2)
    simp only [F, hspin, boxExteriorSpin_of_notMem ho.1, boxExteriorSpin_of_notMem ho.2]
  · exact Finset.sum_congr rfl fun e _ => by simp only [F, hspin]

/-- With the annulus spins fixed, the large-box plus weight is a positive multiple
of the small-box weight with those prescribed exterior spins. -/
theorem plus_weight_boxAnnulusEquiv {r R : ℕ} (hrR : r ≤ R) (β : ℝ)
    (b : BoxAnnulusConfig r R) (σ : BoxConfig r) :
    weight β .plus ((boxAnnulusEquiv hrR).symm (b, σ)) =
      plusBoxAnnulusFactor r R β (boxAnnulusSpin r R b) *
        boxExteriorWeight r β (boxAnnulusSpin r R b) σ :=
  plus_weight_eq_annulus_mul hrR β _ _ _ (localSpin_boxAnnulusEquiv_symm_eq_boxExteriorSpin hrR b σ)

/-- The expectation of any inner-box observable in the larger plus box is the
mixture of its signed-boundary expectations over the spins in the annulus.
The coefficients are the annular factors times the corresponding inner partition sums. -/
theorem boxExpectation_plus_eq_annulus_average {r R : ℕ} (hrR : r ≤ R) (β : ℝ)
    (f : BoxConfig r → ℝ) :
    boxExpectation R β .plus (fun τ => f ((boxAnnulusEquiv hrR τ).2)) =
      (∑ b : BoxAnnulusConfig r R, (plusBoxAnnulusFactor r R β (boxAnnulusSpin r R b) *
        ∑ σ, boxExteriorWeight r β (boxAnnulusSpin r R b) σ) *
        boxExteriorExpectation r β (boxAnnulusSpin r R b) f) /
        (∑ τ : BoxConfig R, weight β .plus τ) := by
  unfold boxExpectation
  apply congrArg (fun n : ℝ => n / ∑ τ : BoxConfig R, weight β .plus τ)
  simpa only [Equiv.apply_symm_apply, boxExteriorExpectation] using
    weighted_sum_eq_conditional_means (boxAnnulusEquiv hrR) (weight β .plus)
      (fun b => plusBoxAnnulusFactor r R β (boxAnnulusSpin r R b))
      (fun b σ => boxExteriorWeight r β (boxAnnulusSpin r R b) σ)
      (fun τ => f ((boxAnnulusEquiv hrR τ).2)) (fun _ => boxExteriorPartition_pos _ _ _)
      (plus_weight_boxAnnulusEquiv hrR β)

/-- Conditioning on the annulus and comparing its boundary spins to the all-plus
boundary makes the magnetization at the origin antitone in the radius. -/
theorem boxExpectation_plus_origin_antitone {β : ℝ} (hβ : 0 ≤ β) :
    Antitone (fun r => boxExpectation r β .plus (fun σ => localSpin .plus σ 0)) := by
  intro r R hrR
  have hzero : (0 : Site) ∈ box r := by
    simp [box, Fintype.mem_piFinset]
  refine weighted_average_le_of_conditionals (boxAnnulusEquiv hrR) (weight β .plus)
    (fun b => plusBoxAnnulusFactor r R β (boxAnnulusSpin r R b))
    (fun b σ => boxExteriorWeight r β (boxAnnulusSpin r R b) σ)
    (fun τ => localSpin .plus τ 0) _
    (Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty)
    (fun _ => (Real.exp_pos _).le) (fun b => boxExteriorPartition_pos r β _)
    (plus_weight_boxAnnulusEquiv hrR β) ?_
  intro b
  simp_rw [localSpin_boxAnnulusEquiv_symm_of_mem hrR b _ hzero]
  apply (le_abs_self (boxExteriorExpectation r β (boxAnnulusSpin r R b)
    (fun σ => localSpin .plus σ 0))).trans
  exact abs_boxExteriorExpectation_origin_le_plus r hβ _ (fun x _ => abs_boxAnnulusSpin_le_one b x)

end ConstructiveQFT.Model.Ising3D.ScalingLimit

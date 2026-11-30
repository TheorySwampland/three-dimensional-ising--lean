module

public import NonzeroQFT.BalancedLower

/-! Comparison of the finite-volume Simon boundary mass with the mass of a
single shell of the infinite-volume critical state. -/

@[expose] public section

noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter
open scoped Topology

/-- Signed unit coordinate displacement. The Boolean chooses the sign. -/
def signedCoordinateStep (d : Fin 3 × Bool) : Site :=
  Pi.single d.1 (if d.2 then 1 else -1)

theorem signedCoordinateStep_injective : Function.Injective signedCoordinateStep := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have hij : i = j := by
    by_contra hne
    have he := congrFun h i
    cases b <;> norm_num [signedCoordinateStep, Pi.single_eq_of_ne hne] at he
  subst j
  have he := congrFun h i
  cases b <;> cases c <;> simp_all [signedCoordinateStep]

/-- Directed edges crossing from inside a finite set to its complement. -/
def signedBoundaryEdges (S : Finset Site) : Finset (Site × Site) :=
  (((S ×ˢ (Finset.univ : Finset (Fin 3 × Bool))).filter fun p =>
    p.1 + signedCoordinateStep p.2 ∉ S).image fun p => (p.1, p.1 + signedCoordinateStep p.2))

/-- The number of directed nearest-neighbor steps from `x` that leave the box. -/
def boxBoundaryDegree (n : ℕ) (x : Site) : ℕ :=
  (Finset.univ.filter fun d : Fin 3 × Bool => x + signedCoordinateStep d ∉ box n).card

/-- The finite-volume boundary mass, with a separate argument for the edge
factor. The Simon criteria use `weight = tanh β` or `weight = β`. -/
def simonBoxMass (edgeFactor β : ℝ) (n : ℕ) : ℝ :=
  edgeFactor * ∑ x ∈ box n, (boxBoundaryDegree n x : ℝ) *
    boxExpectation n β .free (fun σ => localSpin .free σ 0 * localSpin .free σ x)

/-- The same boundary mass written as a sum over individual crossing edges. -/
theorem simonBoxMass_eq_sum_crossings (edgeFactor β : ℝ) (n : ℕ) :
    simonBoxMass edgeFactor β n = edgeFactor * ∑ x ∈ box n,
      ∑ _d ∈ Finset.univ.filter (fun d : Fin 3 × Bool => x + signedCoordinateStep d ∉ box n),
        boxExpectation n β .free (fun σ => localSpin .free σ 0 * localSpin .free σ x) := by
  unfold simonBoxMass
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  simp [boxBoundaryDegree, nsmul_eq_mul]

theorem simonBoxMass_eq_sum_boundaryEdges (edgeFactor β : ℝ) (n : ℕ) :
    simonBoxMass edgeFactor β n = edgeFactor * ∑ e ∈ signedBoundaryEdges (box n),
      boxExpectation n β .free (fun σ => localSpin .free σ 0 * localSpin .free σ e.1) := by
  rw [simonBoxMass_eq_sum_crossings, signedBoundaryEdges, Finset.sum_image]
  · congr 1
    rw [Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_filter]
  · rintro ⟨x, d⟩ _ ⟨y, e⟩ _ h
    have hxy : x = y := congrArg Prod.fst h
    subst y
    exact Prod.ext rfl (signedCoordinateStep_injective (add_left_cancel (congrArg Prod.snd h)))

theorem boxBoundaryDegree_le_six (n : ℕ) (x : Site) : boxBoundaryDegree n x ≤ 6 := by
  classical
  unfold boxBoundaryDegree
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem boxBoundaryDegree_succ_eq_zero_of_mem {n : ℕ} {x : Site} (hx : x ∈ box n) :
    boxBoundaryDegree (n + 1) x = 0 := by
  classical
  rw [boxBoundaryDegree, Finset.card_eq_zero]
  apply Finset.filter_eq_empty_iff.mpr
  intro d _
  simp only [not_not]
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
  intro i
  obtain ⟨hl, hu⟩ := hx i
  change -(↑(n + 1) : ℤ) ≤ x i + signedCoordinateStep d i ∧
    x i + signedCoordinateStep d i ≤ (↑(n + 1) : ℤ)
  unfold signedCoordinateStep Pi.single
  by_cases hi : d.1 = i
  · cases d.2 <;> simp [hi] <;> omega
  · simp [Ne.symm hi]; omega

/-- The two-point function of a finite free box is dominated by its
infinite-volume critical counterpart. -/
theorem CriticalState.boxExpectation_pair_le (ν : CriticalState) {n : ℕ} {x : Site}
    (hx : x ∈ box n) :
    boxExpectation n criticalBeta .free (fun σ => localSpin .free σ 0 * localSpin .free σ x)
      ≤ spinCorrelation ν x := by
  apply ge_of_tendsto (ν.property.tendsto_pair 0 x)
  filter_upwards [eventually_ge_atTop n] with N hN
  have hMap (y : Site) (hy : y ∈ box n) : y + (0 : Site) ∈ box N := by
    rw [add_zero]
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hy ⊢
    intro i
    obtain ⟨hl, hu⟩ := hy i
    constructor <;> omega
  have hzero : (0 : Site) ∈ box n := by
    simp [box, Int.neg_nonpos_of_nonneg (Int.natCast_nonneg n)]
  have hpoints (i : Fin 2) : (![0, x] : Fin 2 → Site) i ∈ box n := by
    fin_cases i
    · exact hzero
    · exact hx
  simpa only [Fin.prod_univ_two, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] using
    boxTupleMoment_shift_le criticalBeta_nonneg (0 : Site) hMap ![0, x] hpoints

/-- Every outgoing edge is attached to the outer shell, and at most six
edges share any inside endpoint. -/
theorem simonBoxMass_le_susceptibilityShell (ν : CriticalState) {edgeFactor : ℝ}
    (he : 0 ≤ edgeFactor) (n : ℕ) :
    simonBoxMass edgeFactor criticalBeta (n + 1) ≤
      6 * edgeFactor * ∑ x ∈ susceptibilityShell (n + 1), spinCorrelation ν x := by
  let f (x : Site) : ℝ := (boxBoundaryDegree (n + 1) x : ℝ) *
    boxExpectation (n + 1) criticalBeta .free
      (fun σ => localSpin .free σ 0 * localSpin .free σ x)
  have hstep (x : Site) (hx : x ∈ susceptibilityShell (n + 1)) :
      f x ≤ 6 * spinCorrelation ν x := by
    have hx' : x ∈ box (n + 1) :=
      (Finset.mem_sdiff.mp hx).1
    have hdegree : (boxBoundaryDegree (n + 1) x : ℝ) ≤ 6 := by
      exact_mod_cast boxBoundaryDegree_le_six (n + 1) x
    calc
      f x ≤ (boxBoundaryDegree (n + 1) x : ℝ) * spinCorrelation ν x :=
        mul_le_mul_of_nonneg_left (ν.boxExpectation_pair_le hx') (by positivity)
      _ ≤ 6 * spinCorrelation ν x :=
        mul_le_mul_of_nonneg_right hdegree (ν.spinCorrelation_nonneg x)
  have hbulk : ∑ x ∈ box n, f x = 0 :=
    Finset.sum_eq_zero fun x hx => by simp [f, boxBoundaryDegree_succ_eq_zero_of_mem hx]
  have hsub : box n ⊆ box (n + 1) := by
    intro x hx
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
    intro i
    obtain ⟨hl, hu⟩ := hx i
    constructor <;> omega
  have hsum := Finset.sum_sdiff (f := f) hsub
  rw [hbulk, add_zero] at hsum
  change edgeFactor * (∑ x ∈ box (n + 1), f x) ≤ _
  rw [← hsum]
  calc
    _ ≤ edgeFactor * ∑ x ∈ susceptibilityShell (n + 1), 6 * spinCorrelation ν x :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep) he
    _ = _ := by rw [← Finset.mul_sum, ← mul_assoc, mul_comm edgeFactor]

/-- A positive uniform critical Simon mass implies absolute linear growth of
the susceptibility. This applies to either convention for the edge factor. -/
theorem boxSusceptibility_linear_lower_of_simonBoxMass (ν : CriticalState) {edgeFactor : ℝ}
    (he : 0 < edgeFactor) (hmass : ∀ n : ℕ, 0 < n → 1 ≤ simonBoxMass edgeFactor criticalBeta n)
    (n : ℕ) :
    (6 * edgeFactor)⁻¹ * n ≤ boxSusceptibility ν n := by
  apply boxSusceptibility_linear_lower_of_shell ν _ n
  intro r hr
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [inv_eq_one_div, div_le_iff₀ (by positivity : 0 < 6 * edgeFactor), mul_comm]
  exact (hmass _ (Nat.succ_pos s)).trans (simonBoxMass_le_susceptibilityShell ν he.le s)

/-- In the `tanh β` normalization of the Simon mass, the resulting lower
bound has an absolute constant independent of the coupling. -/
theorem boxSusceptibility_linear_lower_of_critical_simonMass (ν : CriticalState)
    (hmass : ∀ n : ℕ, 0 < n → 1 ≤ simonBoxMass (Real.tanh criticalBeta) criticalBeta n)
    (n : ℕ) : (n : ℝ) / 6 ≤ boxSusceptibility ν n := by
  have hβ : 0 < criticalBeta := by
    by_contra! hn
    have hz : criticalBeta = 0 := le_antisymm hn criticalBeta_nonneg
    have h := hmass 1 Nat.zero_lt_one
    norm_num [hz, simonBoxMass] at h
  have he : 0 < Real.tanh criticalBeta := by
    rw [Real.tanh_eq]
    exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by positivity)
  have hconst : (1 : ℝ) / 6 ≤ (6 * Real.tanh criticalBeta)⁻¹ := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith [Real.tanh_lt_one criticalBeta]
  calc
    (n : ℝ) / 6 = (1 / 6 : ℝ) * n := by ring
    _ ≤ (6 * Real.tanh criticalBeta)⁻¹ * n :=
      mul_le_mul_of_nonneg_right hconst (Nat.cast_nonneg n)
    _ ≤ boxSusceptibility ν n := boxSusceptibility_linear_lower_of_simonBoxMass ν he hmass n

end ConstructiveQFT.Model.Ising3D.ScalingLimit

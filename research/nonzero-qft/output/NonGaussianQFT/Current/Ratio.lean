module

public import NonGaussianQFT.Current.Expansion
import NonGaussianQFT.Current.Split

/-! The vacuum partition function is log-supermodular in the induced vertex
set. The gain from adding a fixed ferromagnetic interaction is increasing
in the other interactions by Griffiths monotonicity. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

namespace FiniteSpin

variable {V E : Type*} [Fintype V] [DecidableEq V]

/-- Multiplicative gain in the partition function from one new interaction. -/
private def insertionFactor (S : Finset E) (term : E → V → ℕ) (k : E → ℝ) (e : E) : ℝ :=
  Real.cosh (k e) + Real.sinh (k e) * expectation S term k (term e)

private theorem partition_insert [DecidableEq E] {S : Finset E} {e : E}
    (he : e ∉ S) (term : E → V → ℕ) (k : E → ℝ) :
    numerator (insert e S) term k 0 =
      insertionFactor S term k e * numerator S term k 0 := by
  rw [insertionFactor, add_mul, mul_assoc (Real.sinh _), expectation,
    div_mul_cancel₀ _ (partition_pos S term k).ne']
  unfold numerator
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [boltzmann, Finset.sum_insert he, Real.exp_add, exp_mul_monomial, monomial_zero]
  ring

private theorem one_le_insertionFactor (S : Finset E) (term : E → V → ℕ)
    (k : E → ℝ) (hk : ∀ e, 0 ≤ k e) (e : E) :
    1 ≤ insertionFactor S term k e :=
  (Real.one_le_cosh _).trans (le_add_of_nonneg_right
    (mul_nonneg (Real.sinh_nonneg_iff.mpr (hk e))
      (div_nonneg (numerator_nonneg S term k (fun i _ => hk i) _) (partition_pos S term k).le)))

variable [DecidableEq E]

/-- Adding ferromagnetic interactions increases the partition function. -/
theorem partition_mono {S T : Finset E} (hst : S ⊆ T) (term : E → V → ℕ)
    (k : E → ℝ) (hk : ∀ e, 0 ≤ k e) :
    numerator S term k 0 ≤ numerator T term k 0 := by
  have add (R : Finset E) : numerator S term k 0 ≤ numerator (S ∪ R) term k 0 := by
    induction R using Finset.induction_on with
    | empty => simp
    | insert e R _ ih =>
      rw [Finset.union_insert]
      by_cases he : e ∈ S ∪ R
      · rwa [Finset.insert_eq_of_mem he]
      rw [partition_insert he]
      exact ih.trans (le_mul_of_one_le_left (partition_pos _ _ _).le
        (one_le_insertionFactor _ _ _ hk _))
  simpa only [Finset.union_sdiff_of_subset hst] using add (T \ S)

/-- The ratio for restoring a common set of absent edges is increasing in
the ambient edge set. The statement is written without denominators. -/
private theorem partition_gain_mono {S T R : Finset E} (hst : S ⊆ T) (hd : Disjoint T R)
    (term : E → V → ℕ) (k : E → ℝ) (hk : ∀ e, 0 ≤ k e) :
    numerator (S ∪ R) term k 0 * numerator T term k 0 ≤
      numerator S term k 0 * numerator (T ∪ R) term k 0 := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert e R he ih =>
    obtain ⟨het, hd⟩ := Finset.disjoint_insert_right.mp hd
    have h₀ : e ∉ T ∪ R := fun h => (Finset.mem_union.mp h).elim het he
    have hsub := Finset.union_subset_union hst (Finset.Subset.refl R)
    have h₁ : e ∉ S ∪ R := fun h => h₀ (hsub h)
    have hfac : insertionFactor (S ∪ R) term k e ≤ insertionFactor (T ∪ R) term k e :=
      add_le_add_right (mul_le_mul_of_nonneg_left
        (expectation_mono hsub term k (fun i _ => hk i) (term e))
        (Real.sinh_nonneg_iff.mpr (hk e))) _
    rw [Finset.union_insert, Finset.union_insert, partition_insert h₁, partition_insert h₀,
      mul_assoc, mul_left_comm (numerator S term k 0)]
    exact mul_le_mul hfac (ih hd)
      (mul_nonneg (partition_pos _ _ _).le (partition_pos _ _ _).le)
      (zero_le_one.trans (one_le_insertionFactor _ _ _ hk _))

/-- Log-supermodularity in the retained interaction set. -/
theorem partition_logSupermodular (A B : Finset E) (term : E → V → ℕ)
    (k : E → ℝ) (hk : ∀ e, 0 ≤ k e) :
    numerator A term k 0 * numerator B term k 0 ≤
      numerator (A ∩ B) term k 0 * numerator (A ∪ B) term k 0 := by
  have h := partition_gain_mono (S := A ∩ B) (T := B) (R := A \ B)
    Finset.inter_subset_right Finset.disjoint_sdiff term k hk
  have hA : A ∩ B ∪ A \ B = A := by ext; simp
  rwa [hA, Finset.union_sdiff_self_eq_union, Finset.union_comm B A] at h

end FiniteSpin

namespace RandomCurrent.Graph

open FiniteSpin

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)

private theorem partition_edges (A : Finset V) :
    numerator (g.edges A) (edgeExponents g.left g.right) g.coupling 0 =
      (2 : ℝ)^Fintype.card V * g.Z A 0 := by
  simpa only [Pi.zero_apply, Nat.cast_zero, ← Pi.zero_def] using g.numerator_eq_Z A 0

/-- Monotonicity of the vacuum partition sum on induced subgraphs. -/
theorem Z_mono {A B : Finset V} (hab : A ⊆ B) :
    g.Z A 0 ≤ g.Z B 0 := by
  have h := partition_mono (g.edges_mono hab) (edgeExponents g.left g.right) g.coupling g.nonneg
  rw [g.partition_edges, g.partition_edges] at h
  exact (mul_le_mul_iff_right₀ (by positivity)).mp h

/-- The induced graph of the union can also contain edges between the two
exclusive parts. The partition function only increases on adding them. -/
theorem Z_logSupermodular (A B : Finset V) :
    g.Z A 0 * g.Z B 0 ≤ g.Z (A ∩ B) 0 * g.Z (A ∪ B) 0 := by
  have hi : g.edges A ∩ g.edges B = g.edges (A ∩ B) := by ext; simp; tauto
  have hu : g.edges A ∪ g.edges B ⊆ g.edges (A ∪ B) :=
    Finset.union_subset (g.edges_mono Finset.subset_union_left)
      (g.edges_mono Finset.subset_union_right)
  have h := (partition_logSupermodular (g.edges A) (g.edges B)
    (edgeExponents g.left g.right) g.coupling g.nonneg).trans
      (mul_le_mul_of_nonneg_left (partition_mono hu _ _ g.nonneg) (partition_pos _ _ _).le)
  rw [hi, g.partition_edges, g.partition_edges, g.partition_edges, g.partition_edges,
    mul_mul_mul_comm, mul_mul_mul_comm _ (g.Z (A ∩ B) 0)] at h
  exact (mul_le_mul_iff_right₀ (by positivity)).mp h

/-- The vacuum probability that all currents avoid `S` decreases as the
ambient domain grows. -/
theorem Z_sdiff_ratio_antitone {S D D' : Finset V} (hs : S ⊆ D) (hd : D ⊆ D') :
    g.Z (D' \ S) 0 / g.Z D' 0 ≤ g.Z (D \ S) 0 / g.Z D 0 := by
  have hi : (D' \ S) ∩ D = D \ S := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hd h.1, h.2⟩, h.1⟩⟩
  have hu : D' \ S ∪ D = D' := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun h => h.elim And.left (fun hx => hd hx), fun h => (em (x ∈ S)).elim
      (fun hx => Or.inr (hs hx)) (fun hx => Or.inl ⟨h, hx⟩)⟩
  apply (div_le_div_iff₀ (g.Z_pos D') (g.Z_pos D)).mpr
  simpa only [hi, hu] using g.Z_logSupermodular (D' \ S) D

end RandomCurrent.Graph
end ConstructiveQFT.Model.Ising3D.ScalingLimit
end

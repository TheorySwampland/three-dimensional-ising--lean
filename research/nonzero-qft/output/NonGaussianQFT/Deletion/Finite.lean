module

public import NonGaussianQFT.Deletion.FiniteEdge
public import NonGaussianQFT.Current.VisitDeletion

/-! Variational deletion for finite ferromagnetic graphs. Before restoring
each edge, project the current linear statistic away from one deleted
endpoint. This preserves every coefficient on the surviving graph. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Change the coefficient at a single site. -/
private def adjust (a : V → ℝ) (i : V) (t : ℝ) (x : V) : ℝ :=
  a x - if x = i then t else 0

private theorem sum_adjust_mul (a : V → ℝ) (i : V) (t : ℝ) (f : V → ℝ) :
    (∑ x, adjust a i t x * f x) = (∑ x, a x * f x) - t * f i := by
  simp [adjust, sub_mul, ite_mul, Finset.sum_sub_distrib]

private theorem adjust_variance (K : V → V → ℝ) (a : V → ℝ) (i : V)
    (hK : ∀ x, K x i = K i x) (hii : K i i = 1) (t : ℝ) :
    (∑ x, ∑ y, adjust a i t x * adjust a i t y * K x y) =
      (∑ x, ∑ y, a x * a y * K x y) - 2 * t * (∑ x, a x * K i x) + t ^ 2 := by
  have h (b : V → ℝ) :
      (∑ x, ∑ y, b x * b y * K x y) = ∑ x, b x * (∑ y, b y * K x y) := by
    simp only [Finset.mul_sum, mul_assoc]
  rw [h, h, sum_adjust_mul]
  simp_rw [sum_adjust_mul]
  simp only [mul_sub, Finset.sum_sub_distrib, hii, mul_one]
  have he : (∑ x, a x * (t * K x i)) = t * ∑ x, a x * K i x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [hK x, mul_left_comm]
  rw [he]
  ring

variable (g : Graph V E)

/-- The single-site regression coefficient cancels the correlation with the
chosen endpoint and reduces the variance by exactly its square. -/
private theorem exists_adjust
    {A : Finset E} {e : E} (he : e ∉ A) {i : V} (hi : i = g.left e ∨ i = g.right e)
    (a : V → ℝ) :
    ∃ b : V → ℝ, (∀ x, x ≠ i → b x = a x) ∧
      (∑ x, ∑ y, b x * b y * g.partialCorr (insert e A) x y) ≤
        ∑ x, ∑ y, a x * a y * g.partialCorr A x y := by
  let t := ∑ x, a x * g.partialCorr A i x
  let b := adjust a i t
  have hb : (∑ x, b x * g.partialCorr A i x) = 0 := by
    rw [sum_adjust_mul, g.partialCorr_self, mul_one, sub_self]
  refine ⟨b, fun x hx => by simp [b, adjust, hx], ?_⟩
  refine (g.variance_insert_le he b ?_).trans ?_
  · rcases hi with rfl | rfl
    · exact Or.inl hb
    · exact Or.inr hb
  · rw [adjust_variance (g.partialCorr A) a i (fun x => g.partialCorr_comm A x i)
      (g.partialCorr_self A i) t]
    change _ - 2 * t * t + t ^ 2 ≤ _
    nlinarith [sq_nonneg t]

private theorem exists_partial_extension
    {T D : Finset V} (hTD : T ⊆ D) (u : V → ℝ)
    (A : Finset E) (hA : A ⊆ g.edges D \ g.edges T) :
    ∃ w : V → ℝ, (∀ x ∈ T, w x = u x) ∧ (∀ x ∉ D, w x = 0) ∧
      (∑ x, ∑ y, w x * w y * g.partialCorr (g.edges T ∪ A) x y) ≤
        ∑ x, ∑ y, u x * u y * g.corrIn T x y := by
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨fun x => if x ∈ T then u x else 0, fun x hx => ite_eq_left hx,
      fun x hx => ite_eq_right (fun ht => hx (hTD ht)), le_of_eq ?_⟩
    rw [Finset.union_empty, g.partialCorr_edges]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hx : x ∈ T <;> by_cases hy : y ∈ T <;> simp [corrIn, hx, hy]
  | @insert e A he ih =>
    obtain ⟨heD, heT⟩ := Finset.mem_sdiff.mp (hA (Finset.mem_insert_self e A))
    obtain ⟨hlD, hrD⟩ := g.mem_edges.mp heD
    obtain ⟨i, hiD, hiT, hi⟩ : ∃ i, i ∈ D ∧ i ∉ T ∧ (i = g.left e ∨ i = g.right e) := by
      by_cases hl : g.left e ∈ T
      · exact ⟨g.right e, hrD, fun hr => heT (g.mem_edges.mpr ⟨hl, hr⟩), Or.inr rfl⟩
      · exact ⟨g.left e, hlD, hl, Or.inl rfl⟩
    obtain ⟨a, haT, haD, ha⟩ := ih (fun _ h => hA (Finset.mem_insert_of_mem h))
    have hf : e ∉ g.edges T ∪ A := fun h => (Finset.mem_union.mp h).elim heT he
    obtain ⟨b, hb, hvar⟩ := g.exists_adjust hf hi a
    rw [Finset.union_insert]
    refine ⟨b, ?_, ?_, hvar.trans ha⟩
    · intro x hx
      exact (hb x (fun h => hiT (h ▸ hx))).trans (haT x hx)
    · intro x hx
      exact (hb x (fun h => hx (h ▸ hiD))).trans (haD x hx)

/-- Every statistic on the surviving graph extends to the full domain without
increasing its variance. The extension is zero outside the full domain. -/
theorem exists_variance_extension
    {T D : Finset V} (hTD : T ⊆ D) (u : V → ℝ) :
    ∃ w : V → ℝ, (∀ x ∈ T, w x = u x) ∧ (∀ x ∉ D, w x = 0) ∧
      (∑ x, ∑ y, w x * w y * g.corr D x y) ≤ ∑ x, ∑ y, u x * u y * g.corrIn T x y := by
  have h := g.exists_partial_extension hTD u (g.edges D \ g.edges T) (Finset.Subset.refl _)
  rw [Finset.union_sdiff_of_subset (g.edges_mono hTD), g.partialCorr_edges] at h
  exact h

/-- For potentials zero on the deleted set, each variational test on the
surviving graph has a test of at least the same value on the original graph. -/
theorem exists_deletion_comparison
    (S : Finset V) (u v : V → ℝ) (hv : ∀ x ∈ S, v x = 0) :
    ∃ w : V → ℝ,
      2 * (∑ x, u x * v x) - (∑ x, ∑ y, u x * u y * g.corrIn (Finset.univ \ S) x y) ≤
        2 * (∑ x, w x * v x) - (∑ x, ∑ y, w x * w y * g.corr Finset.univ x y) := by
  obtain ⟨w, hw, _, hvar⟩ := g.exists_variance_extension
    (Finset.subset_univ (Finset.univ \ S)) u
  have he : (∑ x, u x * v x) = ∑ x, w x * v x := by
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hs : x ∈ S
    · simp [hv x hs]
    · rw [hw x (Finset.mem_sdiff.mpr ⟨hx, hs⟩)]
  exact ⟨w, he ▸ sub_le_sub_left hvar _⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end

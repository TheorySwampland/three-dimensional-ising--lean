module

public import NonzeroQFT.OrderedProductRealReference
public import NonzeroQFT.InsertionActual

/-! The actual real point vectors extend holomorphically to the full ordered tube. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open NonzeroQFT NonzeroQFT.OrderedProductSuffix OsterwalderSchraderAxiom Set

private theorem exists_ordered_reference_radius (q : ℕ → ℝ → ℝ) (n : ℕ)
    {B : ℝ} (hB : 0 < B) (δ : ℝ) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ Real.sqrt B ≤ R₀ ∧
      ∀ k ≤ n + 1, ∀ R : ℝ, R₀ ≤ R → q k δ ≤ R ^ 2 / B := by
  let L := ∑ j : Fin (n + 2), max 0 (q j δ)
  let R₀ := max 1 (max (Real.sqrt B) (B * L))
  refine ⟨R₀, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), ?_⟩
  intro k hk R hR
  let j : Fin (n + 2) := ⟨k, by omega⟩
  have hq : q k δ ≤ L := (le_max_right 0 (q k δ)).trans
    (Finset.single_le_sum (f := fun j : Fin (n + 2) => max 0 (q j δ))
      (fun j _ => le_max_left _ _) (Finset.mem_univ j))
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  apply (le_div_iff₀ hB).mpr
  calc
    q k δ * B ≤ L * B := mul_le_mul_of_nonneg_right hq hB.le
    _ = B * L := mul_comm _ _
    _ ≤ R₀ := (le_max_right _ _).trans (le_max_right _ _)
    _ ≤ R := hR
    _ ≤ R ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hR1) (zero_le_one.trans hR1)]

private theorem width_of_real_cast_ball {n : ℕ} {x y : Fin n → Fin 3 → ℝ} {δ : ℝ}
    (hy : (fun a b => (y a b : ℂ)) ∈ Metric.ball (fun a b => (x a b : ℂ)) δ)
    (a : Fin n) (b : Fin 3) : |y a b - x a b| < δ := by
  let yc : Fin n → Fin 3 → ℂ := fun a b => y a b
  let xc : Fin n → Fin 3 → ℂ := fun a b => x a b
  have hdist : dist (yc a b) (xc a b) < δ :=
    ((dist_le_pi_dist (yc a) (xc a) b).trans (dist_le_pi_dist yc xc a)).trans_lt
      (Metric.mem_ball.mp hy)
  simpa only [xc, yc, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hdist

variable (ν : CriticalState) (p : NormalizationProbe) {a : ℕ → ℝ} {μ : FieldLaw}
    (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a) (hm : ProbeMomentsConverge ν p a μ)
    (i : Fin 3)

local notation "D" => datum_of_tangent ν p ha hw hm (coordinateFieldMirror i)
local notation "Q" => tangentTranslationOperator ν p ha hw hm i

variable {M : MomentDistribution} {K : CorrelationKernel}
    (hM : RepresentsFieldMoments μ M) (hK : HasMeasurableSeparatedDensity M K)
    (hc : ∀ n, ContinuousOn (K n) {z | Function.Injective z})

/-- A38 on the full tube, constructed from the self-adjoint point insertions,
with the actual separated point vectors as its real trace. -/
theorem exists_tangent_holomorphicOrderedPoint
    (hcut : PointInsertionCutoffEstimate hM hK hc) (n : ℕ) :
    ∃ V : (Fin (n + 1) → Fin 3 → ℂ) → Hilbert D,
      DifferentiableOn ℂ V (orderedPointTube n 0) ∧
      ∀ x : Fin (n + 1) → Fin 3 → ℝ, (fun a b => (x a b : ℂ)) ∈ orderedPointTube n 0 →
        IsPointWord D (fun j => orderedPhysicalPoint i (x j)) (V (fun a b => (x a b : ℂ))) := by
  let v (x : Fin (n + 1) → Fin 3 → ℝ) :=
    canonicalOrderedPointWord D hM hK hc (fun j => orderedPhysicalPoint i (x j))
  obtain ⟨C, q, _, _, hcut⟩ := hcut
  have hbranch (t : ℝ) (ht : 0 < t) :
      ∃ V : (Fin (n + 1) → Fin 3 → ℂ) → Hilbert D,
        DifferentiableOn ℂ V (orderedPointTube n t) ∧
        ∀ x : Fin (n + 1) → Fin 3 → ℝ, (fun a b => (x a b : ℂ)) ∈ orderedPointTube n t →
          V (fun a b => (x a b : ℂ)) = v x := by
    obtain ⟨B, hB, _, hA⟩ := hcut t ht
    obtain ⟨A, hA⟩ := hA i D
    have hBp : 0 < B := zero_lt_one.trans_le hB
    have hget (δ : ℝ) :
        ∃ R₀ : ℝ, 1 ≤ R₀ ∧ Real.sqrt B ≤ R₀ ∧
          ∀ x : Fin (n + 1) → Fin 3 → ℝ, HasClearance x t δ →
            Nonempty (OrderedCutoffReference A.selfAdjoint
              (orderedPointFactors Q (ContinuousLinearMap.id ℂ (Hilbert D)) t
                (fun a b => (x a b : ℂ))) (vacuum D) (v x) B R₀) := by
      obtain ⟨R₀, hR₀, hBR, hthreshold⟩ := exists_ordered_reference_radius q n hBp δ
      exact ⟨R₀, hR₀, hBR, fun _ hclear =>
        nonempty_orderedCutoffReference_of_clearance ν p ha hw hm i hM hK hc ht A
          (zero_le_one.trans hR₀) q hthreshold hA hclear⟩
    have htrace (x : Fin (n + 1) → Fin 3 → ℝ)
        (hx : (fun a b => (x a b : ℂ)) ∈ orderedPointTube n t) :
        ∃ R₀ : ℝ, Nonempty (OrderedCutoffReference A.selfAdjoint
          (orderedPointFactors Q (ContinuousLinearMap.id ℂ (Hilbert D)) t
            (fun a b => (x a b : ℂ))) (vacuum D) (v x) B R₀) := by
      obtain ⟨δ, hδ, hclose⟩ := exists_uniformClearance ht
        (mem_orderedPointTube_real.mp hx).1 (mem_orderedPointTube_real.mp hx).2
      obtain ⟨R₀, _, _, href⟩ := hget δ
      exact ⟨R₀, href x (hclose x (fun j k => by simpa only [sub_self, abs_zero] using hδ))⟩
    obtain ⟨c, r, hr, hball⟩ := exists_orderedPointTube_real_ball n t
    have hc' : (fun a b => (c a b : ℂ)) ∈ orderedPointTube n t :=
      hball (Metric.mem_ball_self hr)
    obtain ⟨δ, hδ, hclose⟩ := exists_uniformClearance ht
      (mem_orderedPointTube_real.mp hc').1 (mem_orderedPointTube_real.mp hc').2
    obtain ⟨R₀, hR₀, hBR, href⟩ := hget δ
    let s := min r δ
    have hs : 0 < s := lt_min hr hδ
    have hball' : Metric.ball (fun a b => (c a b : ℂ)) s ⊆ orderedPointTube n t :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans hball
    have hlocal (x : Fin (n + 1) → Fin 3 → ℝ)
        (hx : (fun a b => (x a b : ℂ)) ∈ Metric.ball (fun a b => (c a b : ℂ)) s) :
        Nonempty (OrderedCutoffReference A.selfAdjoint
          (orderedPointFactors Q (ContinuousLinearMap.id ℂ (Hilbert D)) t
            (fun a b => (x a b : ℂ))) (vacuum D) (v x) B R₀) :=
      href x (hclose x (width_of_real_cast_ball (Metric.ball_subset_ball (min_le_right _ _) hx)))
    obtain ⟨V, hV, _, hVtrace⟩ := exists_holomorphic_orderedPointCutoff hBp hR₀ hBR
      A.selfAdjoint Q (fun z hz => norm_tangentTranslationOperator_le_one ν p ha hw hm i z)
      (differentiableOn_tangentTranslationOperator ν p ha hw hm i) (vacuum D) v hs hball' hlocal htrace
    exact ⟨V, hV, hVtrace⟩
  obtain ⟨V, hV, hreal⟩ := NonzeroQFT.exists_holomorphic_orderedPoint v hbranch
  refine ⟨V, hV, fun x hx => ?_⟩
  rw [hreal x hx]
  have hx' := mem_orderedPointTube_real.mp hx
  have hmono : StrictMono (fun j => x j 0) :=
    Fin.strictMono_iff_lt_succ.mpr fun j => sub_pos.mp (hx'.2 j)
  have htime : 0 < x 0 0 := by simpa using hx'.1
  have hpos (j : Fin (n + 1)) : 0 < orderedPhysicalPoint i (x j) i := by
    rw [orderedPhysicalPoint_time]
    exact htime.trans_le (hmono.monotone (Fin.zero_le j))
  have hinj : Function.Injective (fun j => orderedPhysicalPoint i (x j)) := fun _ _ he =>
    hmono.injective (by simpa only [orderedPhysicalPoint_time] using congrFun he i)
  exact isPointWord_canonicalOrderedPointWord D hM hK hc _ hpos hinj

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

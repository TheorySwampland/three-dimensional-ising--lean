module

public import UniqueCFT.Lattice.Transfer.Paired
public import UniqueCFT.Lattice.Transfer.Bounded

/-!
# Strong convergence of the two kernels without another extraction

Once a magnetic realization has been chosen, every pair of regions
with a fixed cubic gap uses its whole sequence. No additional
subsequence depends on the pair.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory Filter Entropy Entropy.Transfer Entropy.Kosaki Mixing
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : CriticalState} {σ : ℕ → Ω → SpinConfiguration} {A B : ℕ → Finset Site}

/-- The full density pair, in the independent and joint laws. -/
def kernelPair (hσ : ∀ n, MeasurePreserving (σ n) P ν.val.toMeasure)
    (A B : ℕ → Finset Site) (n : ℕ) : Lp ℝ 2 (P.prod P) × Lp ℝ 2 P :=
  (((Copies.product hσ).draw ν A B n).lift (density (pair ν.val (A n) (B n))),
    (sameSample hσ A B n).lift (density (pair ν.val (A n) (B n))))

theorem full_of_paired_tests (hσ : ∀ n, MeasurePreserving (σ n) P ν.val.toMeasure)
    (g : CubicSeparation A B)
    (ht : ∀ r : ℕ → ℕ, ∀ hr : Tendsto r atTop atTop, ∃ (s : ℕ → ℕ) (hs : StrictMono s),
      TestsVanish ((g.comp hr).comp (paired_cofinal hs))
        (Copies.product fun n => hσ (r (paired s n)))) :
    ∃ (C : ℝ) (K : Lp ℝ 2 (P.prod P)) (v : Lp ℝ 2 P),
      1 ≤ C ∧ DensityLimit ((Copies.product hσ).draw ν A B) C K ∧
      Tendsto (fun n => (sameSample hσ A B n).lift
        (density (pair ν.val (A n) (B n)))) atTop (𝓝 v) ∧
      TendstoInMeasure P (fun n ω => density (pair ν.val (A n) (B n))
        (readPattern (A n) (σ n ω)) (readPattern (B n) (σ n ω))) atTop v := by
  have hc : CauchySeq (kernelPair hσ A B) := by
    refine cauchy_of_paired fun r hr => ?_
    obtain ⟨s, hs, h⟩ := ht r hr
    obtain ⟨_, K, _, hK⟩ := h.density_limit
    obtain ⟨v, hv, _⟩ := h.same_limit (fun n => hσ (r (paired s n)))
    exact ⟨s, hs, (hK.strong.prodMk_nhds hv).cauchySeq⟩
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨d, C, _, hC, h⟩ := exists_joint_bound.{0,0} ν g.ratio g.ratio_pos
  have hcr : ∀ᶠ n in atTop, CrossRatioBound (pair ν.val (A n) (B n)) C := by
    filter_upwards [g.diverges.eventually (eventually_ge_atTop d), g.geometry] with n hn he
    exact (h (g.center n) (g.radius n) (g.gap n) hn he.1 (A n) (B n) he.2.1 he.2.2).1
  have hleft := (continuous_fst.tendsto w).comp hw
  have hright := (continuous_snd.tendsto w).comp hw
  refine ⟨C, w.1, w.2, hC, Draw.limit_of_strong _ (fun _ => pair_nonneg ν.val)
    (fun _ => sum_pair ν.val _ _) (zero_le_one.trans hC) hcr hleft, hright, ?_⟩
  exact (tendstoInMeasure_of_tendsto_Lp hright).congr_left
    (fun n => (sameSample hσ A B n).lift_ae _)

variable {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw} {U V : Set ℂ}

theorem Realization.kernels (r : Realization ν p a μ) (g : RadialGap a A B)
    (hA : GermLimit (bulkMap μ) (germSpace μ U) (fun n => spinSpace (r.measure n) (A n)))
    (hB : GermLimit (bulkMap μ) (germSpace μ V) (fun n => spinSpace (r.measure n) (B n))) :
    ∃ (C : ℝ) (K : Lp ℝ 2 ((Coupling.law μ).prod (Coupling.law μ)))
      (v : Lp ℝ 2 (Coupling.law μ)),
      1 ≤ C ∧ DensityLimit ((Copies.product r.measure).draw ν A B) C K ∧
      Tendsto (fun n => (sameSample r.measure A B n).lift
        (density (pair ν.val (A n) (B n)))) atTop (𝓝 v) ∧
      TendstoInMeasure (Coupling.law μ) (fun n ω => density (pair ν.val (A n) (B n))
        (readPattern (A n) (r.spin n ω)) (readPattern (B n) (r.spin n ω))) atTop v := by
  have := field_separable μ
  have hu : (lpMeas ℝ ℝ (Coupling.localGerm U) 2 μ.toMeasure).HasOrthogonalProjection :=
    inferInstanceAs (germSpace μ U).HasOrthogonalProjection
  have hv : (lpMeas ℝ ℝ (Coupling.localGerm V) 2 μ.toMeasure).HasOrthogonalProjection :=
    inferInstanceAs (germSpace μ V).HasOrthogonalProjection
  obtain ⟨c, ha, hb⟩ := r.sensors g
  refine full_of_paired_tests r.measure c fun i hi => ?_
  exact paired_tests_of_germs (A := A ∘ i) (B := B ∘ i)
    (Coupling.localGerm_le U) (Coupling.localGerm_le V) (Coupling.limit_law μ)
    (fun n => r.measure (i n)) (c.comp hi) (hA.comp hi) (hB.comp hi)
    (fun ε he => (ha ε he).map fun s => s.comp hi)
    (fun ε he => (hb ε he).map fun s => s.comp hi)

end UniqueCFT.Transfer
end

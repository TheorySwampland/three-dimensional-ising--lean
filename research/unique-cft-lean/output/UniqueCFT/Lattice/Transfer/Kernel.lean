module

public import UniqueCFT.Lattice.Transfer.Version

/-!
# One local function represents both positive-distance kernel limits
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory Filter Entropy Entropy.Transfer Entropy.Kosaki
open Coupling (localGerm law limit_law)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {U V : Set ℂ} {A B : ℕ → Finset Site}

theorem Realization.common_version (r : Realization ν p a μ) (g : RadialGap a A B)
    (hA : GermLimit (bulkMap μ) (germSpace μ U) (fun n => spinSpace (r.measure n) (A n)))
    (hB : GermLimit (bulkMap μ) (germSpace μ V) (fun n => spinSpace (r.measure n) (B n)))
    {K : Lp ℝ 2 ((law μ).prod (law μ))} {v : Lp ℝ 2 (law μ)}
    (hK : Tendsto (fun n => ((Copies.product r.measure).draw ν A B n).lift
      (density (pair ν.val (A n) (B n)))) atTop (𝓝 K))
    (hv : Tendsto (fun n => (sameSample r.measure A B n).lift
      (density (pair ν.val (A n) (B n)))) atTop (𝓝 v)) :
    CommonVersion ((localGerm U).prod (localGerm V))
      (fun ω => (ω.1, ω.1)) (fun z => (z.1.1, z.2.1)) v K := by
  have := field_separable μ
  have hu : (lpMeas ℝ ℝ (localGerm U) 2 μ.toMeasure).HasOrthogonalProjection :=
    inferInstanceAs (germSpace μ U).HasOrthogonalProjection
  have hw : (lpMeas ℝ ℝ (localGerm V) 2 μ.toMeasure).HasOrthogonalProjection :=
    inferInstanceAs (germSpace μ V).HasOrthogonalProjection
  obtain ⟨c, ha, hb⟩ := r.sensors g
  obtain ⟨i, t, hi, ht⟩ := exists_endpoint (A := A) (Coupling.localGerm_le U)
    (limit_law μ) r.measure hA
  obtain ⟨j, s, hj, hs⟩ := exists_endpoint (A := B ∘ i) (Coupling.localGerm_le V)
    (limit_law μ) (fun n => r.measure (i n)) (hB.comp hi.tendsto_atTop)
  have hk := (hi.comp hj).tendsto_atTop
  exact Endpoint.common_version (t.comp hj.tendsto_atTop) s ht hs
    (fun n => r.measure (i (j n))) (g := c.comp hk)
    (fun ε he => (ha ε he).map fun t => t.comp hk)
    (fun ε he => (hb ε he).map fun t => t.comp hk)
    (hv.comp hk) (hK.comp hk)

/-- The choice of a common representative is part of the conclusion.
It is made jointly on the diagonal sample and the independent sample. -/
theorem Realization.local_kernels (r : Realization ν p a μ) (g : RadialGap a A B)
    (hA : GermLimit (bulkMap μ) (germSpace μ U) (fun n => spinSpace (r.measure n) (A n)))
    (hB : GermLimit (bulkMap μ) (germSpace μ V) (fun n => spinSpace (r.measure n) (B n))) :
    ∃ (C : ℝ) (K : Lp ℝ 2 ((law μ).prod (law μ))) (v : Lp ℝ 2 (law μ))
      (L : TemperedField × TemperedField → ℝ),
      1 ≤ C ∧ DensityLimit ((Copies.product r.measure).draw ν A B) C K ∧
      Tendsto (fun n => (sameSample r.measure A B n).lift
        (density (pair ν.val (A n) (B n)))) atTop (𝓝 v) ∧
      Measurable[(localGerm U).prod (localGerm V)] L ∧
      (K =ᵐ[(law μ).prod (law μ)] fun z => L (z.1.1, z.2.1)) ∧
      (v =ᵐ[law μ] fun ω => L (ω.1, ω.1)) ∧
      TendstoInMeasure (law μ) (fun n ω => density (pair ν.val (A n) (B n))
        (readPattern (A n) (r.spin n ω)) (readPattern (B n) (r.spin n ω))) atTop
        (fun ω => L (ω.1, ω.1)) := by
  obtain ⟨C, K, v, hC, hK, hv, ht⟩ := r.kernels g hA hB
  obtain ⟨L, hm, he, he'⟩ := r.common_version g hA hB hK.strong hv
  exact ⟨C, K, v, L, hC, hK, hv, hm, he', he, ht.congr_right he⟩

end UniqueCFT.Transfer
end

module

public import UniqueCFT.Lattice.Strip.Window.Density.IndependentIndicator
public import UniqueCFT.Lattice.Strip.Window.Density.Likelihood
import UniqueCFT.Lattice.Strip.Window.OddsGerm

/-!
# Transferring the conditional mean to independent plane records

No subsequence or auxiliary realization is chosen. On the whole
sequence, a bounded record table converging in measure on the original
sample has a strong limit on the product of the two plane germs.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Density

open Entropy MeasureTheory Filter Coupling Likelihood QFTModel.Ising3D
open UniqueCFT.Transfer (germSpace bulkMap)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ)
    {A B : ℕ → Finset PlaneSite} {U V : Set ℂ}

theorem independent_strong
    (ha : Germ.Limit r.measure (limit_law μ) (germSpace μ U) A)
    (hb : Germ.Limit r.measure (limit_law μ) (germSpace μ V) B)
    (hu : Narrow.CurveCover (frontier U)) (hv : Narrow.CurveCover (frontier V))
    (hd : ∀ᶠ n in atTop, Disjoint (A n) (B n))
    {C : ℝ} (hC : 0 < C) (hq : Bounded (planeLaw ν) A B C)
    (f : ∀ n, Pattern (A n) × Pattern (B n) → ℝ)
    (hf : ∃ K : ℝ, ∀ n w, |f n w| ≤ K)
    {g : Lp ℝ 2 μ.toMeasure} (hg : g ∈ germSpace μ (U ∪ V))
    (ht : TendstoInMeasure (law μ) (fun n ω =>
      f n (readPattern (A n) (sample r n ω),readPattern (B n) (sample r n ω))) atTop
        (g ∘ Prod.fst)) :
    ∃ G : Germ.Plane μ, Tendsto (fun n => splitMap (sample_law r n) (A n) (B n) (f n))
      atTop (𝓝 (Germ.embed (limit_law μ) (germSpace μ Set.univ) G)) := by
  have hx := germ_le_simultaneous r ha hb hu hv hg
  refine transfer (bulkMap μ) (Germ.embed (limit_law μ) (germSpace μ Set.univ))
    (fun n => jointMap (sample_law r n) (A n) (B n))
    (fun n => splitMap (sample_law r n) (A n) (B n))
    (Real.sqrt_pos.mpr hC) ?_ hx ?_
  · filter_upwards [hd,hq] with n hn h
    apply dist_splitMap _ _ _ hn hC.le
    intro x
    simpa only [ratio_empty] using (h ∅ x).1
  obtain ⟨K,hK⟩ := hf
  have hk : 0 ≤ K := (abs_nonneg _).trans (hK 0 (fun _ => false,fun _ => false))
  exact strong_of_bound hk
    (fun n => (jointRead (sample_law r n) (A n) (B n)).measurable (Function.curry (f n)))
    (fun n _ => hK n _) (fun n => jointMap_ae (sample_law r n) _ _ (f n))
    (Lp.coeFn_compMeasurePreserving g (limit_law μ)) ht

theorem independent (u v : Planar.Patch) (hd : Disjoint (closure u.window) (closure v.window))
    (f : ∀ n, Pattern (u.ringSites r.limit.1 n) × Pattern (v.ringSites r.limit.1 n) → ℝ)
    (hf : ∃ K : ℝ, ∀ n w, |f n w| ≤ K)
    {g : Lp ℝ 2 μ.toMeasure} (hg : g ∈ germSpace μ (u.ring ∪ v.ring))
    (ht : TendstoInMeasure (law μ) (fun n ω =>
      f n (readPattern (u.ringSites r.limit.1 n) (sample r n ω),
        readPattern (v.ringSites r.limit.1 n) (sample r n ω))) atTop (g ∘ Prod.fst)) :
    ∃ G : Germ.Plane μ, TendstoInMeasure ((law μ).prod (law μ)) (fun n z =>
      f n (readPattern (u.ringSites r.limit.1 n) (sample r n z.1),
        readPattern (v.ringSites r.limit.1 n) (sample r n z.2))) atTop
      (Germ.embed (limit_law μ) (germSpace μ Set.univ) G) := by
  obtain ⟨q⟩ := ring_ratio r u v hd
  have hd' (n : ℕ) : Disjoint (u.ringSites r.limit.1 n) (v.ringSites r.limit.1 n) :=
    (Buffer.disjoint_windows r.limit.1 u v hd n).mono Finset.sdiff_subset Finset.sdiff_subset
  obtain ⟨G,hG⟩ := independent_strong r (Germ.limit_of_spin r (u.ring_germ r))
    (Germ.limit_of_spin r (v.ring_germ r)) u.ring_cover v.ring_cover (.of_forall hd')
    (zero_lt_one.trans_le q.one) q.bound f hf hg ht
  exact ⟨G,(tendstoInMeasure_of_tendsto_Lp hG).congr_left
    (fun n => splitMap_ae (sample_law r n) _ _ (f n))⟩

end UniqueCFT.StripWindow.Density
end

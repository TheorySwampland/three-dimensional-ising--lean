module

public import UniqueCFT.Lattice.Signed.Factorization
import UniqueCFT.Lattice.Signed.RankOne

/-!
# Removing the two-ghost denominator

The marginal cosh expectations can be placed on the corresponding
row and column coefficients. Their uniform bounds are chosen before
the target precision, even though the coefficients may vary with it.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open Filter QFTModel.Ising3D
open scoped Topology

private theorem restored_entry (ν : CriticalState) (p : NormalizationTest)
    {n m : ℕ} {f h : RealTest} (hn : 0 < n) (hm : 0 < m)
    (hf : HasCompactSupport ⇑f) (hh : HasCompactSupport ⇑h)
    {C M ε δ A B d : ℝ} (hδ : δ ≤ 1) (he : δ * (C^2 + M^2 + 1) ≤ ε)
    (ha : |A| ≤ C) (hb : |B| ≤ C)
    (hu : |coshMean ν p n f| ≤ M) (hv : |coshMean ν p m h| ≤ M)
    (hx : |sinhQuotient ν p n m f h / d - A*B| ≤ δ)
    (hy : |jointCosh ν p n m f h - coshMean ν p n f * coshMean ν p m h| ≤ δ) :
    |spinCov ν (sinhReading ν p n f) (sinhReading ν p m h) / d -
      A * coshMean ν p n f * (B * coshMean ν p m h)| ≤ ε := by
  rw [← sinhQuotient_mul_jointCosh ν p hn hm hf hh,← div_mul_eq_mul_div,
    mul_mul_mul_comm A]
  exact (product_error hδ (abs_product_le_square ha hb) (abs_product_le_square hu hv)
    hx hy).trans he

private theorem eventual_gap (ν : CriticalState) (p : NormalizationTest)
    {f h : RealTest} (hf : WindowTest 2 3 f) (hh : WindowTest (1/2) 1 h)
    {n m : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hm : Tendsto (fun j => (m j:ℝ) / n j) atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop,
      |jointCosh ν p (n i) (m i) f h - coshMean ν p (n i) f * coshMean ν p (m i) h| ≤ δ := by
  filter_upwards [Metric.tendsto_nhds.mp (tendsto_jointCosh_gap ν p hf hh hn hm) δ hδ]
    with i hi
  rw [Real.dist_eq,sub_zero] at hi
  exact hi.le

private theorem coefficient_bound {A B C M : ℝ} (ha : |A| ≤ C) (hb : |B| ≤ M) :
    |A * B| ≤ C * M := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem SinhQuotientApproximation.approximation {ν : CriticalState}
    (hs : SinhQuotientApproximation ν) : SinhApproximation ν := by
  intro p f g h k hf hg hh hk n m hn hm
  obtain ⟨C,hC,hq⟩ := hs p f g h k hf hg hh hk n m hn hm
  obtain ⟨F,_,bf⟩ := coshMean_bound ν p hf
  obtain ⟨G,_,bg⟩ := coshMean_bound ν p hg
  obtain ⟨H,_,bh⟩ := coshMean_bound ν p hh
  obtain ⟨K,_,bk⟩ := coshMean_bound ν p hk
  let M := max 1 (max (max F G) (max H K))
  have hM : 1 ≤ M := le_max_left _ _
  have hFG : max F G ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hHK : max H K ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C * M,one_le_mul_of_one_le_of_one_le hC hM,?_⟩
  intro ε hε
  let δ := min 1 (ε/(C^2 + M^2 + 1))
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : δ ≤ 1 := min_le_left _ _
  have he : δ * (C^2 + M^2 + 1) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  filter_upwards [hn.eventually (eventually_gt_atTop 0),
    (SignedPivot.far_tendsto hn hm).eventually (eventually_gt_atTop 0),hq δ hd,
    eventual_gap ν p hf hh hn hm hd,eventual_gap ν p hf hk hn hm hd,
    eventual_gap ν p hg hh hn hm hd,eventual_gap ν p hg hk hn hm hd]
    with i hi hj hij efh efk egh egk
  obtain ⟨A,A',B,B',ha,ha',hb,hb',xfh,xfk,xgh,xgk⟩ := hij
  have uf := (bf _ hi).trans ((le_max_left _ _).trans hFG)
  have ug := (bg _ hi).trans ((le_max_right _ _).trans hFG)
  have vh := (bh _ hj).trans ((le_max_left _ _).trans hHK)
  have vk := (bk _ hj).trans ((le_max_right _ _).trans hHK)
  exact ⟨_,_,_,_,coefficient_bound ha uf,coefficient_bound ha' ug,
    coefficient_bound hb vh,coefficient_bound hb' vk,
    restored_entry ν p hi hj hf.1 hh.1 hδ he ha hb uf vh xfh efh,
    restored_entry ν p hi hj hf.1 hk.1 hδ he ha hb' uf vk xfk efk,
    restored_entry ν p hi hj hg.1 hh.1 hδ he ha' hb ug vh xgh egh,
    restored_entry ν p hi hj hg.1 hk.1 hδ he ha' hb' ug vk xgk egk⟩

end UniqueCFT.Mixing
end
